import ConvexLean.AreaBoundaryConcat
import ConvexLean.AreaClosedBoundaryStep

/-! A compact child retains its exact boundary certificates after embedding into the parent. -/
namespace ConvexLean.AreaEnvelope

private theorem liftedBlock_map {m n : ℕ} (rename : Fin m ↪ Fin n) (lift : Fin n → Lift)
    (block : Finset (Fin m)) :
    (lift ∘ rename) '' (block : Set (Fin m)) = lift '' (block.map rename : Set (Fin n)) := by
  ext z
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨rename i, Finset.mem_map.mpr ⟨i, hi, rfl⟩, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    exact ⟨i, hi, rfl⟩

theorem ClosedUpperBoundaryDirectory.rebase {m n : ℕ} (rename : Fin m ↪ Fin n)
    (lift : Fin n → Lift) (block : Finset (Fin m)) (original : Array (BoundaryCursorData (Fin m)))
    (parent : Array (BoundaryCursorData (Fin n)))
    (directory : ClosedUpperBoundaryDirectory (lift ∘ rename) block original)
    (lookup : ∀ i, parent.getD (rename i).val (emptyBoundaryCursor _) =
      (original.getD i.val (emptyBoundaryCursor _)).relabel rename) :
    ClosedUpperBoundaryDirectory lift (block.map rename) parent := by
  have hSites := liftedBlock_map rename lift block
  constructor
  · constructor
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      rw [lookup]
      exact (directory.order i hi).map _ (fun _ _ h => h)
    · intro j hj y x hMax
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      obtain ⟨p, hHead, hSlice⟩ := directory.cover i hi y x (by rwa [hSites])
      refine ⟨p.relabel rename, ?_, hSites ▸ hSlice.relabel rename lift _⟩
      rw [lookup]
      change (advanceBoundary y ((original.getD i.val (emptyBoundaryCursor _)).remaining.map
        (BoundaryPiece.relabel rename))).out.head? = _
      rw [advanceBoundary_relabel, List.head?_map, hHead]
      rfl
    · intro j hj p hPiece v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      rw [lookup] at hPiece
      let row := original.getD i.val (emptyBoundaryCursor _)
      change p ∈ row.remaining.map (BoundaryPiece.relabel rename) ∨ row.previous.map (BoundaryPiece.relabel rename) = some p at hPiece
      have hOriginal : ∃ old, (old ∈ row.remaining ∨ row.previous = some old) ∧ old.relabel rename = p := by
        rcases hPiece with hMem | hPrev
        · obtain ⟨old, hOld, he⟩ := List.mem_map.mp hMem
          exact ⟨old, Or.inl hOld, he⟩
        · obtain ⟨old, hOld, he⟩ := Option.map_eq_some_iff.mp hPrev
          exact ⟨old, Or.inr hOld, he⟩
      obtain ⟨old, hOld, rfl⟩ := hOriginal
      change v ∈ pieceLabels ((some old).map (BoundaryPiece.relabel rename)) at hv
      rw [pieceLabels_relabel] at hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      exact hSites ▸ directory.labels i hi old hOld u hu
  · intro j hj start p hHead y hTime hCap
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    have hCursor : boundaryCursorAt parent start (rename i) =
        (boundaryCursorAt original start i).relabel rename := by
      unfold boundaryCursorAt
      rw [lookup]
      exact advanceBoundaryWithPrevious_relabel rename start _ _
    rw [hCursor] at hHead
    change ((boundaryCursorAt original start i).remaining.map (BoundaryPiece.relabel rename)).head? = some p at hHead
    rw [List.head?_map] at hHead
    obtain ⟨old, hOld, rfl⟩ := Option.map_eq_some_iff.mp hHead
    exact hSites ▸ (directory.closed i hi start old hOld y hTime hCap).relabel rename lift _

theorem concatBoundaryRows_closed {m n : ℕ} (lift : Fin (m + n) → Lift)
    (left : Array (BoundaryCursorData (Fin m))) (right : Array (BoundaryCursorData (Fin n)))
    (hLeft : left.size = m) (hRight : right.size = n)
    (first : ClosedUpperBoundaryDirectory (lift ∘ leftBoundaryIndex m n) Finset.univ left)
    (second : ClosedUpperBoundaryDirectory (lift ∘ rightBoundaryIndex m n) Finset.univ right) :
    let rows := (concatBoundaryRows left right).out
    ClosedUpperBoundaryDirectory lift (Finset.univ.map (leftBoundaryIndex m n)) rows ∧
      ClosedUpperBoundaryDirectory lift (Finset.univ.map (rightBoundaryIndex m n)) rows := by
  obtain ⟨_, hReadL, hReadR, _, _⟩ := concatBoundaryRows_verified left right hLeft hRight
  exact ⟨first.rebase _ lift _ _ _ hReadL, second.rebase _ lift _ _ _ hReadR⟩

end ConvexLean.AreaEnvelope
