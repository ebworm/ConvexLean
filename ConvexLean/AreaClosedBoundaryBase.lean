import ConvexLean.AreaClosedBoundaryRebase
import ConvexLean.AreaUpperHullBase

/-! Singleton and pair subproblems have closed, unbounded boundary rows. -/
namespace ConvexLean.AreaEnvelope

open Cost (Counted)

noncomputable section

private def unboundedRows {n : ℕ} (piece : Fin n → BoundaryPiece (Fin n)) : Array (BoundaryCursorData (Fin n)) :=
  Array.ofFn (fun i => ⟨none, [piece i]⟩)

private theorem unboundedRows_read {n : ℕ} (piece : Fin n → BoundaryPiece (Fin n)) (i : Fin n) :
    (unboundedRows piece).getD i.val (emptyBoundaryCursor _) = ⟨none, [piece i]⟩ := by
  have hi : i.val < (unboundedRows piece).size := by simp [unboundedRows]
  rw [Array.getD, dite_eq_left hi]
  change (unboundedRows piece)[i.val] = _
  simp [unboundedRows]

private theorem unboundedRows_closed {n : ℕ} (lift : Fin n → Lift) (piece : Fin n → BoundaryPiece (Fin n))
    (hEnd : ∀ i, (piece i).endsAt = none) (hSlice : ∀ i y, BoundarySlice lift (Set.range lift) i (piece i) y)
    (hEdge : ∀ i j, j ∈ pieceLabels (some (piece i)) → UpperHullEdge (Set.range lift) (lift i) (lift j)) :
    ClosedUpperBoundaryDirectory lift Finset.univ (unboundedRows piece) := by
  have hRange : lift '' ((Finset.univ : Finset (Fin n)) : Set (Fin n)) = Set.range lift := by simp
  constructor
  · constructor
    · intro i _
      rw [unboundedRows_read]
      simp
    · intro i _ y x _
      refine ⟨piece i, ?_, hRange.symm ▸ hSlice i y⟩
      rw [unboundedRows_read]
      simp [advanceBoundary, BoundaryPiece.passed, hEnd]
    · intro i _ p hp j hj
      rw [unboundedRows_read] at hp
      have he : p = piece i := by simpa using hp
      subst p
      exact hRange.symm ▸ hEdge i j hj
  · intro i _ start p hp y _ _
    rw [boundaryCursorAt, unboundedRows_read] at hp
    have he : p = piece i := by
      simpa [advanceBoundaryWithPrevious, BoundaryPiece.passed, hEnd] using hp.symm
    exact he.symm ▸ (hRange.symm ▸ hSlice i y)

def prepareSingletonBoundary : Counted (Array (BoundaryCursorData (Fin 1))) :=
  ⟨unboundedRows fun _ => ⟨none, none, none⟩, 12⟩

theorem prepareSingletonBoundary_verified (lift : Fin 1 → Lift) :
    prepareSingletonBoundary.out.size = 1 ∧ ClosedUpperBoundaryDirectory lift Finset.univ prepareSingletonBoundary.out := by
  refine ⟨by simp [prepareSingletonBoundary, unboundedRows], ?_⟩
  change ClosedUpperBoundaryDirectory lift Finset.univ (unboundedRows fun _ => ⟨none, none, none⟩)
  apply unboundedRows_closed lift (fun _ => ⟨none, none, none⟩) (fun _ => rfl)
  · intro i y
    refine ⟨?_, by simp, by simp⟩
    intro x
    simp only [BoundaryPiece.allows, WithinEnd, BoundaryPiece.westAllows, BoundaryPiece.eastAllows, and_self, true_iff]
    rintro _ ⟨j, rfl⟩
    have he : j = i := Subsingleton.elim _ _
    simp [he]
  · intro i j hj
    simp [pieceLabels] at hj

private def pairBoundaryIndex : Bool ↪ Fin 2 where
  toFun side := if side then 1 else 0
  inj' := by intro u v h; cases u <;> cases v <;> simp_all

@[simp] private theorem pairBoundaryIndex_false : pairBoundaryIndex false = 0 := rfl
@[simp] private theorem pairBoundaryIndex_true : pairBoundaryIndex true = 1 := rfl

private def twoSiteBoundary (lift : Fin 2 → Lift) (i : Fin 2) : BoundaryPiece (Fin 2) :=
  let pieces := pairBoundaryPieces (lift 0) (lift 1)
  (if i = 0 then pieces.1 else pieces.2).relabel pairBoundaryIndex

def preparePairBoundary (lift : Fin 2 → Lift) : Counted (Array (BoundaryCursorData (Fin 2))) :=
  ⟨unboundedRows (twoSiteBoundary lift), 36⟩

theorem preparePairBoundary_verified (lift : Fin 2 → Lift) (hX : (lift 0).1.1 < (lift 1).1.1) :
    (preparePairBoundary lift).out.size = 2 ∧
      ClosedUpperBoundaryDirectory lift Finset.univ (preparePairBoundary lift).out := by
  have hSet : Set.range lift = ({lift 0, lift 1} : Set Lift) := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have hPairLift : (lift ∘ pairBoundaryIndex) = fun side : Bool => if side then lift 1 else lift 0 := by
    funext b
    cases b <;> rfl
  let edge := (bridgeLine (lift 0) (lift 1)).eval 0
  have hTie : value (edge, 0) (lift 0) = value (edge, 0) (lift 1) := bridgeLine_tie _ _ hX.ne 0
  have forward : UpperHullEdge (Set.range lift) (lift 0) (lift 1) := by
    refine ⟨(edge, 0), ?_⟩
    rw [hSet]
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · simp
    · simp [hTie]
  have backward : UpperHullEdge (Set.range lift) (lift 1) (lift 0) := by
    refine ⟨(edge, 0), ?_⟩
    rw [hSet]
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · simp [hTie]
    · simp
  refine ⟨by simp [preparePairBoundary, unboundedRows], unboundedRows_closed lift _ ?_ ?_ ?_⟩
  · intro i
    fin_cases i <;> rfl
  · intro i y
    have hPair := pairBoundaryPieces_correct (lift 0) (lift 1) hX y
    rw [← hPairLift] at hPair
    rw [hSet]
    fin_cases i
    · simpa [twoSiteBoundary] using hPair.1.relabel pairBoundaryIndex lift _
    · simpa [twoSiteBoundary] using hPair.2.relabel pairBoundaryIndex lift _
  · intro i j hj
    fin_cases i
    · have he : j = 1 := by simpa [twoSiteBoundary, pairBoundaryPieces, BoundaryPiece.relabel, BoundaryLimit.relabel,
        pieceLabels] using hj
      subst j
      exact forward
    · have he : j = 0 := by simpa [twoSiteBoundary, pairBoundaryPieces, BoundaryPiece.relabel, BoundaryLimit.relabel,
        pieceLabels] using hj
      subst j
      exact backward

theorem prepareSingletonBoundary_mass : indexedBoundaryWork 1 prepareSingletonBoundary.out = 1 := by
  unfold indexedBoundaryWork
  rw [Fin.sum_univ_one]
  change ((unboundedRows (fun _ => ⟨none, none, none⟩)).getD ((0 : Fin 1).val) (emptyBoundaryCursor _)).remaining.length = 1
  rw [unboundedRows_read]
  rfl

theorem prepareSingletonBoundary_read (i : Fin 1) :
    prepareSingletonBoundary.out.getD i.val (emptyBoundaryCursor _) = ⟨none, [⟨none, none, none⟩]⟩ :=
  unboundedRows_read _ i

end
end ConvexLean.AreaEnvelope
