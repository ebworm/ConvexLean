import ConvexLean.AreaUpperCapFilterLogical
import ConvexLean.AreaBoundaryNeighborhood

/-! An indexed cursor recognizes a finite stored cap exactly when its
predecessor ends at the requested ordinate. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped Classical

private theorem advanceBoundaryWithPrevious_cap_read {V : Type*} (before after : List (BoundaryPiece V)) (p : BoundaryPiece V)
    (previous : Option (BoundaryPiece V)) (y : ℝ) (hBefore : ∀ q ∈ before, q.passed y = true)
    (hp : p.passed y = true) (hAfter : ∀ q ∈ after, q.passed y = false) :
    (advanceBoundaryWithPrevious y (before ++ p :: after) previous).out.previous = some p := by
  induction before generalizing previous with
  | nil =>
    cases after with
    | nil => simp [advanceBoundaryWithPrevious, hp]
    | cons head tail =>
      have hHead := hAfter head List.mem_cons_self
      simp [advanceBoundaryWithPrevious, hp, hHead]
  | cons head tail ih =>
    simp only [List.cons_append, advanceBoundaryWithPrevious, ite_eq_left (hBefore head List.mem_cons_self)]
    exact ih (some head) (fun q hq => hBefore q (List.mem_cons_of_mem _ hq))

theorem boundaryCursorAt_previous_ends_iff {n : Nat} (rows : Array (BoundaryCursorData (Fin n))) (i : Fin n) (y : ℝ)
    (hNone : (rows.getD i.val (emptyBoundaryCursor _)).previous = none)
    (hOrder : (rows.getD i.val (emptyBoundaryCursor _)).remaining.Pairwise BoundaryPiece.endsBefore)
    (hCaps : ∀ before p after, (rows.getD i.val (emptyBoundaryCursor _)).remaining = before ++ p :: after →
      ∀ q ∈ before, ∃ z, q.endsAt = some z) :
    ((boundaryCursorAt rows y i).previous.bind BoundaryPiece.endsAt) = some y ↔
      ∃ p ∈ (rows.getD i.val (emptyBoundaryCursor _)).remaining, p.endsAt = some y := by
  let row := rows.getD i.val (emptyBoundaryCursor _)
  constructor
  · intro hPrev
    obtain ⟨earlier, hSplit, hLast, _⟩ := advanceBoundaryWithPrevious_partition y row.remaining row.previous
    change (advanceBoundaryWithPrevious y row.remaining row.previous).out.previous.bind BoundaryPiece.endsAt = some y at hPrev
    rw [hLast, hNone, Option.or_none] at hPrev
    cases he : earlier.getLast? with
    | none => simp [he] at hPrev
    | some p =>
      exact ⟨p, hSplit.symm ▸ List.mem_append_left _ (List.mem_of_getLast? he), by simpa only [he, Option.bind_some] using hPrev⟩
  · rintro ⟨p, hm, hp⟩
    obtain ⟨before, after, hSplit⟩ := List.append_of_mem hm
    have hSorted : (before ++ p :: after).Pairwise BoundaryPiece.endsBefore := hSplit ▸ hOrder
    obtain ⟨_, hSuffix, hAcross⟩ := List.pairwise_append.mp hSorted
    have hBefore (q : BoundaryPiece (Fin n)) (hq : q ∈ before) : q.passed y = true := by
      obtain ⟨cap, hCap⟩ := hCaps before p after hSplit q hq
      have hLt := hAcross q hq p List.mem_cons_self cap y hCap hp
      simp [BoundaryPiece.passed, hCap, hLt.le]
    have hAfter (q : BoundaryPiece (Fin n)) (hq : q ∈ after) : q.passed y = false := by
      cases he : q.endsAt with
      | none => simp [BoundaryPiece.passed, he]
      | some cap =>
        have hLt := (List.pairwise_cons.mp hSuffix).1 q hq y cap hp he
        simp [BoundaryPiece.passed, he, hLt.not_ge]
    have hRead := advanceBoundaryWithPrevious_cap_read before after p row.previous y hBefore (by simp [BoundaryPiece.passed, hp]) hAfter
    change (advanceBoundaryWithPrevious y row.remaining row.previous).out.previous.bind BoundaryPiece.endsAt = some y
    rw [hSplit, hRead]
    exact hp

theorem upperCapFilterMatch_iff {n : Nat} (hints : Array UpperCapHints) (rows : Array (BoundaryCursorData (Fin n)))
    (i : Fin n) (y : ℝ) (hNone : (rows.getD i.val (emptyBoundaryCursor _)).previous = none)
    (hOrder : (rows.getD i.val (emptyBoundaryCursor _)).remaining.Pairwise BoundaryPiece.endsBefore)
    (hCaps : ∀ before p after, (rows.getD i.val (emptyBoundaryCursor _)).remaining = before ++ p :: after →
      ∀ q ∈ before, ∃ z, q.endsAt = some z) :
    upperCapFilterMatch hints (boundaryCursorAt rows y i) (y, i) = true ↔
      (∃ p ∈ (rows.getD i.val (emptyBoundaryCursor _)).remaining, p.endsAt = some y) ∨
      (hints.getD i.val (none, none)).1 = some y ∨ (hints.getD i.val (none, none)).2 = some y := by
  simp only [upperCapFilterMatch, decide_eq_true_eq, boundaryCursorAt_previous_ends_iff rows i y hNone hOrder hCaps]

end ConvexLean.AreaEnvelope
