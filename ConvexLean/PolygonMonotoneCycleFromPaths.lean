import ConvexLean.PolygonMonotoneBandPaths
import ConvexLean.PolygonMonotoneCycleWeight

/-! The two paths closing the first strip enumerate the actual simple
boundary cycle, in its original orientation. -/

namespace ConvexLean.PolygonVisibility.MonotoneStatus

open MonotoneTriangulation (counterclockwiseLoop endPoint)
open PolygonWinding (rotate_val)
noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {S : PolygonSides P R}

private theorem chain_splice {r : Fin n → Fin n → Prop} (a b : Fin n) (xs ys : List (Fin n))
    (h₁ : ((a :: xs) ++ [b]).IsChain r) (h₂ : (b :: ys).IsChain r) :
    ((a :: xs) ++ b :: ys).IsChain r := by
  induction xs generalizing a with
  | nil => exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp h₁).1,h₂⟩
  | cons c xs ih =>
    obtain ⟨hFirst,hRest⟩ := List.isChain_cons_cons.mp h₁
    exact List.isChain_cons_cons.mpr ⟨hFirst,ih c hRest⟩

theorem path_abscissae_increase {p : Equiv.Perm (Fin n)} {xs : List (Fin n)}
    (h : xs.IsChain (RowArc P p)) : xs.Pairwise (fun a b => (P.pt a).1 < (P.pt b).1) :=
  List.isChain_iff_pairwise.mp (h.imp fun _ _ h => h.2)

private theorem path_middle_successor {p : Equiv.Perm (Fin n)} {a b : Fin n} {xs : List (Fin n)}
    (h : ((a :: xs) ++ [b]).IsChain (RowArc P p)) {u : Fin n} (hu : u ∈ xs) :
    (P.pt u).1 < (P.pt (p u)).1 := by
  obtain ⟨before,after,hSplit⟩ := List.mem_iff_append.mp hu
  rw [hSplit] at h
  have hSeq : (((a :: before) ++ [u]) ++ (after ++ [b])).IsChain (RowArc P p) := by
    simpa only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using h
  obtain ⟨w,tail,hRest⟩ := List.exists_cons_of_ne_nil (show after ++ [b] ≠ [] by simp)
  have hStep := (List.isChain_append.mp hSeq).2.2 u (by rw [List.getLast?_append]; simp)
    w (by simp [hRest])
  rw [hStep.1]
  exact hStep.2

private theorem path_middle_predecessor {p : Equiv.Perm (Fin n)} {a b : Fin n} {xs : List (Fin n)}
    (h : ((a :: xs) ++ [b]).IsChain (RowArc P p.symm)) {u : Fin n} (hu : u ∈ xs) :
    (P.pt (p u)).1 < (P.pt u).1 := by
  obtain ⟨before,after,hSplit⟩ := List.mem_iff_append.mp hu
  rw [hSplit] at h
  have hSeq : ((a :: before) ++ u :: (after ++ [b])).IsChain (RowArc P p.symm) := by
    simpa only [List.append_assoc,List.singleton_append,List.cons_append] using h
  obtain ⟨pre,hPre⟩ := MonotoneTriangulation.endPoint_split a before
  have hStep := (List.isChain_append.mp hSeq).2.2 (endPoint a before) (by rw [hPre]; simp) u (by simp)
  simpa only [← hStep.1,Equiv.apply_symm_apply] using hStep.2

theorem counterclockwiseLoop_nodup_of_paths {p : Equiv.Perm (Fin n)} {left right : Fin n}
    {lower upper : List (Fin n)}
    (hl : ((left :: lower) ++ [right]).IsChain (RowArc P p))
    (hu : ((left :: upper) ++ [right]).IsChain (RowArc P p.symm)) :
    (counterclockwiseLoop left right lower upper).Nodup := by
  have hl' : ((left :: lower) ++ [right]).Nodup :=
    (path_abscissae_increase hl).imp (fun h hEq => h.ne (congrArg (fun a => (P.pt a).1) hEq))
  have hu' : ((left :: upper) ++ [right]).Nodup :=
    (path_abscissae_increase hu).imp (fun h hEq => h.ne (congrArg (fun a => (P.pt a).1) hEq))
  change (((left :: lower) ++ [right]) ++ upper.reverse).Nodup
  refine List.nodup_append.mpr ⟨hl',List.nodup_reverse.mpr (List.nodup_append.mp (List.nodup_cons.mp hu').2).1,?_⟩
  intro v hv w hw he
  subst w
  have hUpper : v ∈ upper := List.mem_reverse.mp hw
  rcases List.mem_append.mp hv with hLower | hRight
  · rcases List.mem_cons.mp hLower with rfl | hLower
    · exact (List.nodup_cons.mp hu').1 (List.mem_append_left _ hUpper)
    · exact (path_middle_successor hl hLower).not_gt (path_middle_predecessor hu hUpper)
  · have hLast : v = right := List.mem_singleton.mp hRight
    subst v
    exact (List.nodup_append.mp hu').2.2 right (List.mem_cons_of_mem _ hUpper) right List.mem_cons_self rfl

private theorem directed_loop_of_paths {p : Equiv.Perm (Fin n)} {left right : Fin n} {lower upper : List (Fin n)}
    (hl : ((left :: lower) ++ [right]).IsChain (RowArc P p))
    (hu : ((left :: upper) ++ [right]).IsChain (RowArc P p.symm)) :
    (counterclockwiseLoop left right lower upper ++ [left]).IsChain (fun a b => p a = b) := by
  have hForward := hl.imp (fun _ _ h => h.1)
  have hBack : (right :: (upper.reverse ++ [left])).IsChain (fun a b => p a = b) := by
    have hu' := List.isChain_reverse.mpr hu
    have hDir := hu'.imp (fun a b h => (congrArg p h.1).symm.trans (p.apply_symm_apply b))
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_singleton,List.reverse_nil,List.nil_append,
      List.singleton_append] using hDir
  simpa only [counterclockwiseLoop,List.cons_append,List.append_assoc,List.singleton_append,List.nil_append] using
    chain_splice left right lower (upper.reverse ++ [left]) hForward hBack

private theorem closed_cycle_next {p : Equiv.Perm (Fin n)} {left : Fin n} {tail : List (Fin n)}
    (h : (((left :: tail) ++ [left])).IsChain (fun a b => p a = b))
    (i : Fin (left :: tail).length) : p (left :: tail)[i.val] = (left :: tail)[(finRotate _ i).val] := by
  have hi : i.val + 1 < ((left :: tail) ++ [left]).length := by
    simp only [List.length_append,List.length_singleton]
    exact Nat.add_lt_add_right i.isLt _
  have hStep := List.isChain_iff_getElem.mp h i.val hi
  rw [List.getElem_append_left i.isLt] at hStep
  by_cases hIn : i.val+1 < (left :: tail).length
  · have hrot : (finRotate _ i).val = i.val+1 := by rw [rotate_val,Nat.mod_eq_of_lt hIn]
    simpa only [hrot,List.getElem_append_left hIn] using hStep
  · have hLen : i.val+1 = (left :: tail).length := by have h := i.isLt; omega
    have hrot : (finRotate _ i).val = 0 := by rw [rotate_val,hLen,Nat.mod_self]
    rw [List.getElem_append_right (by omega)] at hStep
    simpa only [hLen,Nat.sub_self,List.getElem_cons_zero,hrot] using hStep

theorem counterclockwiseLoop_sides_of_paths (B : S.CyclicBoundary) (hCycle : Equiv.Perm.IsCycle B.next)
    {left right : Fin n} {lower upper : List (Fin n)}
    (hl : ((left :: lower) ++ [right]).IsChain (RowArc P B.next))
    (hu : ((left :: upper) ++ [right]).IsChain (RowArc P B.next.symm))
    (hSimple : (counterclockwiseLoop left right lower upper).Nodup)
    (hLength : 2 ≤ (counterclockwiseLoop left right lower upper).length) :
    (ParentJournal.Trace.ofCycle (counterclockwiseLoop left right lower upper) hSimple hLength).edges = S.sides := by
  let loop := counterclockwiseLoop left right lower upper
  have hDir := directed_loop_of_paths hl hu
  have hNext (i : Fin loop.length) : B.next loop[i.val] = loop[(finRotate _ i).val] :=
    closed_cycle_next hDir i
  have hStep (v : Fin n) (hv : v ∈ loop) : B.next v ∈ loop := by
    obtain ⟨i,hi,hAt⟩ := List.mem_iff_getElem.mp hv
    rw [← hAt,hNext ⟨i,hi⟩]
    exact List.getElem_mem (finRotate loop.length ⟨i,hi⟩).isLt
  have hLeft : left ∈ loop := List.mem_cons_self
  have hRun (i : ℕ) : (B.next^i) left ∈ loop := by
    induction i with
    | zero => simpa only [pow_zero,Equiv.Perm.one_apply] using hLeft
    | succ i ih => rw [pow_succ',Equiv.Perm.mul_apply]; exact hStep _ ih
  have hMove (v : Fin n) : B.next v ≠ v := (S.distinctEndpoints _ (B.outgoing v)).symm
  have hMember (v : Fin n) : v ∈ loop := by
    obtain ⟨k,hk⟩ := hCycle.exists_pow_eq (hMove left) (hMove v)
    exact hk ▸ hRun k
  ext e
  rw [ParentJournal.Trace.mem_ofCycle_edges]
  constructor
  · rintro ⟨i,rfl⟩
    rw [← hNext i]
    exact B.outgoing _
  · intro h
    have hE : e = (e.1,B.next e.1) := by
      rcases B.incident e.1 e h (Or.inl rfl) with h | h
      · exact (S.distinctEndpoints _ (B.incoming e.1) (congrArg Prod.fst h).symm).elim
      · exact h
    obtain ⟨i,hi,hLabel⟩ := List.mem_iff_getElem.mp (hMember e.1)
    refine ⟨⟨i,hi⟩,?_⟩
    rw [← hNext ⟨i,hi⟩,hLabel]
    exact hE

end

end ConvexLean.PolygonVisibility.MonotoneStatus
