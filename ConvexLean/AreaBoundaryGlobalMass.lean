import ConvexLean.AreaBoundaryLabelMass
import ConvexLean.AreaIndexedBoundaryContacts
import ConvexLean.AreaPlanarDegree
import ConvexLean.AreaUpperHullPlanarity

/-! Charge coalesced boundary row pieces to exposed upper edges. -/
namespace ConvexLean.AreaEnvelope

open AreaPointLocation (meshNeighbors mem_meshNeighbors sum_meshDegrees_le)
open scoped Classical BigOperators

private theorem edge_reverse {S : Set Lift} {a b : Lift} (hb : b ∈ S)
    (he : UpperHullEdge S a b) : UpperHullEdge S b a := by
  obtain ⟨q, h⟩ := he
  have hEq : value q b = value q a := (h b hb).2.mpr (Or.inr rfl)
  exact ⟨q, fun w hw => by simpa only [hEq, or_comm] using h w hw⟩

private theorem directionalCard_le {V A : Type*} [DecidableEq V] [DecidableEq (Option V)] (labels : A → Option V)
    (pieces : List A) (support : Finset V) (hLabel : ∀ p ∈ pieces, ∀ j, labels p = some j → j ∈ support) :
    (pieces.map labels).toFinset.card ≤ support.card + 1 := by
  classical
  let wrap : V ↪ Option V := ⟨Option.some, fun _ _ => Option.some.inj⟩
  have hs : (pieces.map labels).toFinset ⊆ insert none (support.map wrap) := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    cases h : labels p with
    | none => exact Finset.mem_insert_self _ _
    | some j => exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j, hLabel p hp j h, rfl⟩)
  exact (Finset.card_le_card hs).trans ((Finset.card_insert_le _ _).trans_eq (by simp))

theorem coalescedBoundaryRows_mass {n : ℕ} (lift : Fin n → Lift) (hX : Function.Injective fun i => (lift i).1.1)
    (rows : Array (BoundaryCursorData (Fin n)))
    (hWest : ∀ i : Fin n, directionalLabelRuns (fun p => p.west.map BoundaryLimit.neighbor)
      (rows.getD i.val (emptyBoundaryCursor _)).remaining)
    (hEast : ∀ i : Fin n, directionalLabelRuns (fun p => p.east.map BoundaryLimit.neighbor)
      (rows.getD i.val (emptyBoundaryCursor _)).remaining)
    (hCoalesced : ∀ i : Fin n, boundaryBoundsChange (fun p => p.west.map BoundaryLimit.neighbor)
      (fun p => p.east.map BoundaryLimit.neighbor) (rows.getD i.val (emptyBoundaryCursor _)).remaining)
    (hLabel : ∀ i : Fin n, ∀ piece ∈ (rows.getD i.val (emptyBoundaryCursor _)).remaining,
      ∀ j ∈ pieceLabels (some piece), j ≠ i ∧ UpperHullEdge (Set.range lift) (lift i) (lift j)) :
    indexedBoundaryWork n rows ≤ 14 * n := by
  classical
  let edges := (Finset.univ : Finset (Fin n × Fin n)).filter fun e =>
    (lift e.1).1.1 < (lift e.2).1.1 ∧ UpperHullEdge (Set.range lift) (lift e.1) (lift e.2)
  have hEdges : edges.card ≤ 3 * n := upperHullEdge_card_le lift hX edges
    (fun _ he => (Finset.mem_filter.mp he).2.1) (fun _ he => (Finset.mem_filter.mp he).2.2)
  have hDegrees : (∑ i, (meshNeighbors edges i).card) ≤ 6 * n := by
    have h := sum_meshDegrees_le edges
    omega
  have hNeighbor (i j : Fin n) (hn : j ≠ i) (he : UpperHullEdge (Set.range lift) (lift i) (lift j)) :
      j ∈ meshNeighbors edges i := by
    apply (mem_meshNeighbors edges i j).mpr
    have hDifferent : (lift i).1.1 ≠ (lift j).1.1 := fun h => hn (hX h).symm
    rcases lt_or_gt_of_ne hDifferent with h | h
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, he⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, edge_reverse ⟨j, rfl⟩ he⟩)
  have hRow (i : Fin n) : (rows.getD i.val (emptyBoundaryCursor _)).remaining.length ≤ 2 * (meshNeighbors edges i).card + 2 := by
    letI : DecidableEq (Option (Fin n)) := fun a b => Classical.propDecidable (a = b)
    let pieces := (rows.getD i.val (emptyBoundaryCursor _)).remaining
    let west := fun p : BoundaryPiece (Fin n) => p.west.map BoundaryLimit.neighbor
    let east := fun p : BoundaryPiece (Fin n) => p.east.map BoundaryLimit.neighbor
    have hW (p : BoundaryPiece (Fin n)) (hp : p ∈ pieces) (j : Fin n) (hj : west p = some j) :
        j ∈ meshNeighbors edges i := by
      have hLabel' : j ∈ pieceLabels (some p) := by
        change j ∈ (west p).toList ++ (east p).toList
        simp [hj]
      obtain ⟨hn, he⟩ := hLabel i p hp j hLabel'
      exact hNeighbor i j hn he
    have hE (p : BoundaryPiece (Fin n)) (hp : p ∈ pieces) (j : Fin n) (hj : east p = some j) :
        j ∈ meshNeighbors edges i := by
      have hLabel' : j ∈ pieceLabels (some p) := by
        change j ∈ (west p).toList ++ (east p).toList
        simp [hj]
      obtain ⟨hn, he⟩ := hLabel i p hp j hLabel'
      exact hNeighbor i j hn he
    have hLocal := boundaryLabelMass_bound west east pieces (hWest i) (hEast i) (hCoalesced i)
    have hWestCount := directionalCard_le west pieces _ hW
    have hEastCount := directionalCard_le east pieces _ hE
    change pieces.length ≤ _
    calc
      _ ≤ (pieces.map west).toFinset.card + (pieces.map east).toFinset.card := hLocal
      _ ≤ ((meshNeighbors edges i).card + 1) + ((meshNeighbors edges i).card + 1) :=
        Nat.add_le_add hWestCount hEastCount
      _ = _ := by ring
  calc
    _ ≤ ∑ i : Fin n, (2 * (meshNeighbors edges i).card + 2) := Finset.sum_le_sum fun i _ => hRow i
    _ = 2 * (∑ i, (meshNeighbors edges i).card) + 2 * n := by
      simp [Finset.sum_add_distrib, Finset.mul_sum, Nat.mul_comm]
    _ ≤ _ := by omega

end ConvexLean.AreaEnvelope
