import ConvexLean.ConvexCoverCharges
import ConvexLean.FastOrdinaryRuntime

/-! Compact remaining inputs and the two ordinary-branch instantiations of the greedy cover. -/

noncomputable section

namespace ConvexLean.ConvexCover

open Cost StartWindows

variable {n : ℕ}

structure Compact (P : Input n) (xs : Polygon n) where
  origin : Fin xs.length ↪ Fin n
  input : Input xs.length
  reads : ∀ i, input.pt i = P.pt (origin i)
  mem : ∀ i, origin i ∈ xs
  finds : ∀ x ∈ xs, ∃ i, origin i = x

/-- Materialize the remaining indices once, then use constant-address point reads. -/
def compact (P : Input n) (xs : Polygon n) (hx : xs.Nodup) : Compact P xs := by
  let table := xs.toArray
  let read (i : Fin xs.length) := table[i.val]'(by simpa [table] using i.isLt)
  have hRead (i : Fin xs.length) : read i = xs[i.val] := by simp [read,table]
  have hInj : Function.Injective read := by
    intro i j hij
    apply Fin.ext
    exact hx.eq_of_getElem_eq i.isLt j.isLt ((hRead i).symm.trans (hij.trans (hRead j)))
  refine ⟨⟨read,hInj⟩,⟨P.pt ∘ read,P.distinct.comp hInj⟩,fun _ => rfl,?_,?_⟩
  · intro i
    change read i ∈ xs
    rw [hRead]
    exact List.getElem_mem _
  · intro x hX
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hX
    exact ⟨⟨i,hi⟩,(hRead ⟨i,hi⟩).trans he⟩

variable {P : Input n} {xs : Polygon n}

theorem Compact.pts_map (B : Compact P xs) (s : Finset (Fin xs.length)) :
    pts B.input s = pts P (s.map B.origin) := by
  ext x
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨B.origin i,Finset.mem_map.mpr ⟨i,hi,rfl⟩,(B.reads i).symm⟩
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
    exact ⟨i,hi,B.reads i⟩

private theorem list_finset_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ↪ β) (l : List α) : (l.map e).toFinset = l.toFinset.map e := by
  ext x
  simp only [List.mem_toFinset,List.mem_map,Finset.mem_map]

theorem Compact.lift_optimal (B : Compact P xs) {vs : List (Fin xs.length)}
    (h : Optimal B.input vs) : BestOn P xs.toFinset (vs.map B.origin) := by
  refine ⟨h.nodup.map B.origin.injective,?_,?_,?_⟩
  · intro x hX
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hX)
    exact List.mem_toFinset.mpr (B.mem i)
  · rw [list_finset_map,← B.pts_map]
    exact h.valid
  · intro t ht htPos
    let p := Finset.univ.filter fun i => B.origin i ∈ t
    have hImage : p.map B.origin = t := by
      ext x
      constructor
      · intro hx
        obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
        exact (Finset.mem_filter.mp hi).2
      · intro hx
        obtain ⟨i,rfl⟩ := B.finds x (List.mem_toFinset.mp (ht hx))
        exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩
    have hPos : InConvexPosition (pts B.input p) := by rwa [B.pts_map,hImage]
    have hCard := h.best p hPos
    rw [← List.length_map B.origin] at hCard
    rw [← hImage,Finset.card_map]
    exact hCard

def fastOracle (P : Input n) (method : TestMethod) : Oracle P where
  choose xs hx :=
    let B := compact P xs hx
    let a := FastOrdinary.run B.input method
    ⟨a.out.map B.origin,a.steps+16*xs.length+8⟩
  correct xs hx := (compact P xs hx).lift_optimal (FastOrdinary.run_optimal _ _)

def fastSolve (P : Input n) (method : TestMethod) : Counted (List (Polygon n)) :=
  solve (fastOracle P method)

theorem fastSolve_covers (P : Input n) (method : TestMethod) :
    Covers P Finset.univ ((fastSolve P method).out.map List.toFinset) :=
  solve_covers (fastOracle P method)

theorem fastSolve_harmonic (P : Input n) (method : TestMethod) :
    ((fastSolve P method).out.length : ℚ) ≤
      (minimum P : ℚ)*harmonic (maximum (fastOracle P method)) :=
  solve_harmonic (fastOracle P method)

end ConvexLean.ConvexCover
