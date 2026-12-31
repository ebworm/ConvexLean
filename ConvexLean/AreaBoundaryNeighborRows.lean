import ConvexLean.AreaBoundaryDirectory
import ConvexLean.LinearArcIndex

/-! Extract and deduplicate exact incident upper edges from a directory row. -/
namespace ConvexLean.AreaEnvelope

open Cost (Counted)
open PathRepresentation.ArcList (uniqueSorted uniqueSorted_mem uniqueSorted_nodup uniqueSorted_sublist)
open scoped Classical

def boundaryNeighborIDs {n : ℕ} (row : BoundaryCursorData (Fin n)) : List (Fin n) :=
  pieceLabels row.previous ++ row.remaining.flatMap (fun p => pieceLabels (some p))

theorem boundaryNeighborIDs_length {n : ℕ} (row : BoundaryCursorData (Fin n)) :
    (boundaryNeighborIDs row).length ≤ 2 * row.remaining.length + 2 := by
  have hEach (pieces : List (BoundaryPiece (Fin n))) :
      (pieces.flatMap (fun p => pieceLabels (some p))).length ≤ 2 * pieces.length := by
    induction pieces with
    | nil => simp
    | cons p ps ih =>
      have hP := pieceLabels_length (some p)
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
      omega
  have hPrev := pieceLabels_length row.previous
  have hRest := hEach row.remaining
  unfold boundaryNeighborIDs
  rw [List.length_append]
  omega

private theorem boundaryNeighborIDs_mem {n : ℕ} (row : BoundaryCursorData (Fin n)) (j : Fin n) :
    j ∈ boundaryNeighborIDs row ↔
      ∃ p, (p ∈ row.remaining ∨ row.previous = some p) ∧ j ∈ pieceLabels (some p) := by
  unfold boundaryNeighborIDs
  rw [List.mem_append, List.mem_flatMap]
  constructor
  · rintro (hPrev | ⟨p, hp, hj⟩)
    · cases h : row.previous with
      | none => simp [h, pieceLabels] at hPrev
      | some p => exact ⟨p, Or.inr rfl, by simpa only [h] using hPrev⟩
    · exact ⟨p, Or.inl hp, hj⟩
  · rintro ⟨p, hp | he, hj⟩
    · exact Or.inr ⟨p, hp, hj⟩
    · exact Or.inl (by rwa [he])

private def neighborLE {n : ℕ} (i j : Fin n) : Bool := decide (i ≤ j)

def prepareBoundaryNeighbors {n : ℕ} (row : BoundaryCursorData (Fin n)) (site : Fin n) : Counted (List (Fin n)) :=
  let labels := (boundaryNeighborIDs row).filter (fun i => decide (i ≠ site))
  let sorted := Cost.sort neighborLE 8 labels
  ⟨uniqueSorted sorted.out, sorted.steps + 64 * row.remaining.length + 48⟩

theorem prepareBoundaryNeighbors_verified {n : ℕ} (row : BoundaryCursorData (Fin n)) (site : Fin n) :
    let result := prepareBoundaryNeighbors row site
    (∀ j, j ∈ result.out ↔ j ≠ site ∧ j ∈ boundaryNeighborIDs row) ∧ result.out.Nodup ∧
      result.out.length ≤ 2 * row.remaining.length + 2 ∧
      result.steps ≤ 104 * ((2 * row.remaining.length + 2).log2 + 2) * (2 * row.remaining.length + 2) +
        64 * row.remaining.length + 48 := by
  let labels := (boundaryNeighborIDs row).filter (fun i => decide (i ≠ site))
  let sorted := Cost.sort neighborLE 8 labels
  have hPerm := Cost.sort_perm neighborLE 8 labels
  have hOrder := Cost.sort_pairwise neighborLE 8 labels
    (by intro u v w huv hvw; exact decide_eq_true ((of_decide_eq_true huv).trans (of_decide_eq_true hvw)))
    (by intro u v; simp only [neighborLE, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
  have hLen := (List.length_filter_le (fun i => decide (i ≠ site)) (boundaryNeighborIDs row)).trans
    (boundaryNeighborIDs_length row)
  have hN := uniqueSorted_nodup (hOrder.imp fun h => of_decide_eq_true h)
  have hSub := uniqueSorted_sublist sorted.out
  refine ⟨?_, hN, hSub.length_le.trans (hPerm.length_eq.trans_le hLen), ?_⟩
  · intro j
    change j ∈ uniqueSorted sorted.out ↔ _
    rw [uniqueSorted_mem, hPerm.mem_iff]
    simp [labels, and_comm]
  · let cap := 2 * row.remaining.length + 2
    have hLog : labels.length.log2 ≤ cap.log2 := by
      by_cases he : labels.length = 0
      · simp [he]
      · exact (Nat.le_log2 (by dsimp [cap]; omega)).mpr ((Nat.log2_self_le he).trans hLen)
    have hBound : max 1 labels.length ≤ cap := max_le (by dsimp [cap]; omega) hLen
    have hSteps := (Cost.sort_steps_log neighborLE 8 labels).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left 104 (Nat.add_le_add_right hLog 2)) hBound)
    exact Nat.add_le_add_right (Nat.add_le_add_right hSteps _) _

theorem prepareBoundaryNeighbors_exact {n : ℕ} (lift : Fin n → Lift) (hX : StrictMono fun i => (lift i).1.1)
    (directory : Array (BoundaryCursorData (Fin n))) (certified : UpperBoundaryDirectory lift Finset.univ directory)
    (hTurn : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c → orient (lift a).1 (lift b).1 (lift c).1 ≠ 0)
    (site j : Fin n) :
    j ∈ (prepareBoundaryNeighbors (directory.getD site.val (emptyBoundaryCursor _)) site).out ↔
      j ≠ site ∧ UpperHullEdge (Set.range lift) (lift site) (lift j) := by
  let row := directory.getD site.val (emptyBoundaryCursor _)
  have hRange : lift '' ((Finset.univ : Finset (Fin n)) : Set (Fin n)) = Set.range lift := by simp
  rw [(prepareBoundaryNeighbors_verified row site).1, boundaryNeighborIDs_mem]
  constructor
  · rintro ⟨hne, p, hp, hLabel⟩
    exact ⟨hne, hRange ▸ certified.labels site (Finset.mem_univ _) p hp j hLabel⟩
  · rintro ⟨hne, hEdge⟩
    obtain ⟨q, hCap⟩ := hEdge
    have hMax (i : Fin n) (_ : i ∈ (Finset.univ : Finset (Fin n))) : value q (lift i) ≤ value q (lift site) :=
      (hCap (lift i) ⟨i, rfl⟩).1
    let eligible : Fin n → Bool := fun i => decide (i ∈ (Finset.univ : Finset (Fin n)) ∧ value q (lift i) = value q (lift site))
    have hEligible (i : Fin n) : eligible i = true ↔
        i ∈ (Finset.univ : Finset (Fin n)) ∧ value q (lift i) = value q (lift site) := by simp [eligible]
    have hi := (hEligible site).mpr ⟨Finset.mem_univ _, rfl⟩
    have hj := (hEligible j).mpr ⟨Finset.mem_univ _, (hCap (lift j) ⟨j, rfl⟩).2.mpr (Or.inr rfl)⟩
    have hResult := (boundaryContactRow_exact lift hX Finset.univ directory certified q site hMax hTurn
      eligible hEligible site hi j).mpr ⟨hj, hne, hRange.symm ▸ ⟨q, hCap⟩⟩
    have hCandidate := (collectBoundaryLabels_membership (advanceBoundaryWithPrevious q.2 row.remaining row.previous).out
      eligible site j).mp hResult
    exact ⟨hne, advancedLabel_original q.2 row j hCandidate.1⟩

end ConvexLean.AreaEnvelope
