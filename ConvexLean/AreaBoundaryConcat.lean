import ConvexLean.AreaBoundaryRelabel
import ConvexLean.AreaIndexedBoundaryContacts

/-! Rebase two compact arrays of cursor rows into a single array of parent indices. -/
namespace ConvexLean.AreaEnvelope

open Cost (Counted)

def leftBoundaryIndex (m n : ℕ) : Fin m ↪ Fin (m + n) where
  toFun := Fin.castAdd n
  inj' := fun _ _ he => Fin.ext (congrArg (fun i : Fin (m + n) => i.val) he)

def rightBoundaryIndex (m n : ℕ) : Fin n ↪ Fin (m + n) where
  toFun := Fin.natAdd m
  inj' := by intro _ _ he; apply Fin.ext; have h := congrArg Fin.val he; simp only [Fin.val_natAdd] at h; omega

theorem mem_leftBoundaryBlock {m n : ℕ} (i : Fin (m + n)) :
    i ∈ Finset.univ.map (leftBoundaryIndex m n) ↔ i.val < m := by
  constructor
  · intro hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    exact j.isLt
  · intro hi
    exact Finset.mem_map.mpr ⟨⟨i.val, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩

theorem mem_rightBoundaryBlock {m n : ℕ} (i : Fin (m + n)) :
    i ∈ Finset.univ.map (rightBoundaryIndex m n) ↔ m ≤ i.val := by
  constructor
  · intro hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    exact Nat.le_add_right _ _
  · intro hi
    have hj : i.val - m < n := by have h := i.isLt; omega
    refine Finset.mem_map.mpr ⟨⟨i.val - m, hj⟩, Finset.mem_univ _, Fin.ext ?_⟩
    change m + (i.val - m) = i.val
    omega

theorem boundaryBlocks_union (m n : ℕ) :
    Finset.univ.map (leftBoundaryIndex m n) ∪ Finset.univ.map (rightBoundaryIndex m n) = Finset.univ := by
  ext i
  simp only [Finset.mem_union, mem_leftBoundaryBlock, mem_rightBoundaryBlock, Finset.mem_univ, iff_true]
  exact lt_or_ge _ _

theorem boundaryBlocks_separated {m n : ℕ} {i j : Fin (m + n)}
    (hi : i ∈ Finset.univ.map (leftBoundaryIndex m n)) (hj : j ∈ Finset.univ.map (rightBoundaryIndex m n)) : i < j :=
  ((mem_leftBoundaryBlock i).mp hi).trans_le ((mem_rightBoundaryBlock j).mp hj)

def boundaryRowsPieces {V : Type*} (rows : Array (BoundaryCursorData V)) : ℕ :=
  (rows.toList.map fun row => row.remaining.length).sum

def concatBoundaryRows {m n : ℕ} (left : Array (BoundaryCursorData (Fin m)))
    (right : Array (BoundaryCursorData (Fin n))) : Counted (Array (BoundaryCursorData (Fin (m + n)))) :=
  let first := left.map (BoundaryCursorData.relabel (leftBoundaryIndex m n))
  let second := right.map (BoundaryCursorData.relabel (rightBoundaryIndex m n))
  ⟨first ++ second, 32 * (left.size + right.size) + 16 * (boundaryRowsPieces left + boundaryRowsPieces right) + 8⟩

theorem concatBoundaryRows_verified {m n : ℕ} (left : Array (BoundaryCursorData (Fin m)))
    (right : Array (BoundaryCursorData (Fin n))) (hLeft : left.size = m) (hRight : right.size = n) :
    let output := concatBoundaryRows left right
    output.out.size = m + n ∧
      (∀ i, output.out.getD (leftBoundaryIndex m n i).val (emptyBoundaryCursor _) =
        (left.getD i.val (emptyBoundaryCursor _)).relabel (leftBoundaryIndex m n)) ∧
      (∀ i, output.out.getD (rightBoundaryIndex m n i).val (emptyBoundaryCursor _) =
        (right.getD i.val (emptyBoundaryCursor _)).relabel (rightBoundaryIndex m n)) ∧
      boundaryRowsPieces output.out = boundaryRowsPieces left + boundaryRowsPieces right ∧
      output.steps = 32 * (m + n) + 16 * (boundaryRowsPieces left + boundaryRowsPieces right) + 8 := by
  let first := left.map (BoundaryCursorData.relabel (leftBoundaryIndex m n))
  let second := right.map (BoundaryCursorData.relabel (rightBoundaryIndex m n))
  have hFirst : first.size = m := by simpa [first] using hLeft
  have hSecond : second.size = n := by simpa [second] using hRight
  have hSize : (first ++ second).size = m + n := by simp [hFirst, hSecond]
  refine ⟨hSize, ?_, ?_, ?_, ?_⟩
  · intro i
    have hi : i.val < left.size := by simp [hLeft]
    have hfi : i.val < first.size := by simp [hFirst]
    have hoi : i.val < (first ++ second).size := by rw [hSize]; omega
    change (first ++ second).getD i.val (emptyBoundaryCursor _) = _
    simp only [Array.getD, dite_eq_left hoi, dite_eq_left hi]
    change (first ++ second)[i.val] = left[i.val].relabel _
    rw [Array.getElem_append_left hfi]
    simp [first]
  · intro i
    have hi : i.val < right.size := by simp [hRight]
    have hop : m + i.val < (first ++ second).size := by rw [hSize]; omega
    have hfi : first.size ≤ m + i.val := by rw [hFirst]; omega
    change (first ++ second).getD (m + i.val) (emptyBoundaryCursor _) = _
    simp only [Array.getD, dite_eq_left hop, dite_eq_left hi]
    change (first ++ second)[m + i.val] = right[i.val].relabel _
    rw [Array.getElem_append_right hfi]
    simp [first, second, hLeft]
  · simp [concatBoundaryRows, boundaryRowsPieces, BoundaryCursorData.relabel, List.map_map, Function.comp_def]
  · simp [concatBoundaryRows, hLeft, hRight]

end ConvexLean.AreaEnvelope
