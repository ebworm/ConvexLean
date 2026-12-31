import ConvexLean.PolygonBoundaryOrder
import ConvexLean.PolygonFunnelTrace

/-! Normalized rank arcs and their directed trace edges. -/

namespace ConvexLean.PolygonVisibility.PolygonWinding

open ParentJournal (BoundaryOrder advance)

noncomputable section

variable {n : ℕ}

theorem rotate_val (i : Fin n) : (finRotate n i).val = (i.val+1)%n := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [coe_finRotate]
    by_cases h : i = Fin.last n
    · subst i
      simp
    · rw [ite_eq_right h,Nat.mod_eq_of_lt]
      exact Nat.succ_lt_succ (Fin.val_lt_last h)

structure VertexCycle (n : ℕ) where
  labels : List (Fin n)
  simple : labels.Nodup
  length : 3 ≤ labels.length

def VertexCycle.trace (V : VertexCycle n) : Trace n :=
  ParentJournal.Trace.ofCycle V.labels V.simple ((by decide : 2 ≤ 3).trans V.length)

def VertexCycle.parent (C : BoundaryOrder n) (a : Fin n) (hn : 3 ≤ n) : VertexCycle n where
  labels := List.ofFn (C.fromRoot a)
  simple := List.nodup_ofFn.mpr (C.fromRoot a).injective
  length := by simpa using hn

theorem VertexCycle.parent_edge (C : BoundaryOrder n) (a : Fin n) (hn : 3 ≤ n)
    {e : Fin n × Fin n} : e ∈ (parent C a hn).trace.edges ↔ e = (e.1,C.next e.1) := by
  rw [VertexCycle.trace,ParentJournal.Trace.mem_ofCycle_edges]
  have hLen : (parent C a hn).labels.length = n := by simp [parent]
  have hLabel (i : Fin (parent C a hn).labels.length) :
      (parent C a hn).labels[i.val] = C.fromRoot a (Fin.cast hLen i) := by
    simp only [parent,List.getElem_ofFn]
    exact congrArg (C.fromRoot a) (Fin.ext rfl)
  have hNext (i : Fin (parent C a hn).labels.length) :
      Fin.cast hLen (finRotate _ i) = advance (Fin.cast hLen i) := by
    apply Fin.ext
    change (finRotate _ i).val = (i.val+1)%n
    rw [rotate_val]
    exact congrArg (fun k => (i.val+1)%k) hLen
  constructor
  · rintro ⟨i,hi⟩
    rw [hLabel,hLabel,hNext,← C.advances] at hi
    rw [hi]
  · intro h
    let i := Fin.cast hLen.symm ((C.fromRoot a).symm e.1)
    refine ⟨i,?_⟩
    rw [hLabel,hLabel,hNext,← C.advances]
    simpa [i] using h

def arcRank {n : ℕ} (a : Fin n) (s i : ℕ) : Fin n :=
  ⟨(s+i)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩

theorem neat_arc_rank (a : Fin n) {s i : ℕ} (hi : s+i < n) :
    (arcRank a s i).val = s+i := Nat.mod_eq_of_lt hi

private theorem arcRank_injective (a : Fin n) {s q : ℕ} (hEnd : s+q ≤ n) (hq : q < n) :
    Function.Injective (fun i : Fin (q+1) => arcRank a s i.val) := by
  intro i j h
  have hi : s+i.val ≤ n := by have := i.isLt; omega
  have hj : s+j.val ≤ n := by have := j.isLt; omega
  have hv := congrArg Fin.val h
  change (s+i.val)%n = (s+j.val)%n at hv
  rcases hi.eq_or_lt with hi | hi <;> rcases hj.eq_or_lt with hj | hj
  · exact Fin.ext (by omega)
  · rw [hi,Nat.mod_self,Nat.mod_eq_of_lt hj] at hv
    exact Fin.ext (by have := i.isLt; omega)
  · rw [hj,Nat.mod_self,Nat.mod_eq_of_lt hi] at hv
    exact Fin.ext (by have := j.isLt; omega)
  · rw [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at hv
    exact Fin.ext (by omega)

def VertexCycle.arc (C : BoundaryOrder n) (a : Fin n) (s q : ℕ)
    (hEnd : s+q ≤ n) (hq : q < n) (hSteps : 2 ≤ q) : VertexCycle n where
  labels := List.ofFn (fun i : Fin (q+1) => C.fromRoot a (arcRank a s i.val))
  simple := List.nodup_ofFn.mpr ((C.fromRoot a).injective.comp (arcRank_injective a hEnd hq))
  length := by simp; omega

theorem VertexCycle.arc_edge (C : BoundaryOrder n) (a : Fin n) (s q : ℕ)
    (hEnd : s+q ≤ n) (hq : q < n) (hSteps : 2 ≤ q) {e : Fin n × Fin n} :
    e ∈ (arc C a s q hEnd hq hSteps).trace.edges ↔
      e = (C.fromRoot a (arcRank a s q), C.fromRoot a (arcRank a s 0)) ∨
      ∃ i : Fin n, s ≤ i.val ∧ i.val < s+q ∧ e = (C.fromRoot a i,C.next (C.fromRoot a i)) := by
  rw [VertexCycle.trace,ParentJournal.Trace.mem_ofCycle_edges]
  let V := arc C a s q hEnd hq hSteps
  have hLen : V.labels.length = q+1 := by simp [V,arc]
  have hLabel (i : Fin V.labels.length) :
      V.labels[i.val] = C.fromRoot a (arcRank a s i.val) := by
    simp only [V,arc,List.getElem_ofFn]
  have hRotate (i : Fin V.labels.length) : (finRotate _ i).val = (i.val+1)%(q+1) := by
    rw [rotate_val]
    exact congrArg (fun k => (i.val+1)%k) hLen
  have hStep (i : Fin V.labels.length) (hi : i.val < q) :
      arcRank a s (finRotate _ i).val = advance (arcRank a s i.val) := by
    apply Fin.ext
    rw [hRotate,Nat.mod_eq_of_lt (show i.val+1 < q+1 by omega)]
    change (s+(i.val+1))%n = ((arcRank a s i.val).val+1)%n
    rw [neat_arc_rank a (show s+i.val < n by omega)]
    congr 1
  change (∃ i : Fin V.labels.length, e = (V.labels[i.val],V.labels[(finRotate _ i).val])) ↔ _
  constructor
  · rintro ⟨i,hi⟩
    rw [hLabel,hLabel] at hi
    have hMax : i.val ≤ q := by have hSize := i.isLt.trans_eq hLen; omega
    rcases hMax.eq_or_lt with hLast | hBefore
    · left
      rw [hRotate,hLast,Nat.mod_self] at hi
      exact hi
    · right
      refine ⟨arcRank a s i.val,?_,?_,?_⟩
      · rw [neat_arc_rank a (show s+i.val < n by omega)]
        omega
      · rw [neat_arc_rank a (show s+i.val < n by omega)]
        omega
      · rwa [hStep i hBefore,← C.advances] at hi
  · rintro (he | ⟨j,hStart,hStop,he⟩)
    · let i : Fin V.labels.length := ⟨q,by rw [hLen]; omega⟩
      refine ⟨i,?_⟩
      rw [hLabel,hLabel,hRotate]
      change e = (C.fromRoot a (arcRank a s q),C.fromRoot a (arcRank a s ((q+1)%(q+1))))
      rwa [Nat.mod_self]
    · let i : Fin V.labels.length := ⟨j.val-s,by rw [hLen]; omega⟩
      have hBefore : i.val < q := by dsimp [i]; omega
      have hRank : arcRank a s i.val = j := by
        apply Fin.ext
        rw [neat_arc_rank a (show s+i.val < n by dsimp [i]; have := j.isLt; omega)]
        dsimp [i]
        omega
      refine ⟨i,?_⟩
      rwa [hLabel,hLabel,hStep i hBefore,hRank,← C.advances]

end

end ConvexLean.PolygonVisibility.PolygonWinding
