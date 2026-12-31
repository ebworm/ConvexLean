import ConvexLean.AreaBoundaryFaceLabel

/-! Retain the piece immediately before the current cursor. At a tied
event, the two adjacent pieces offer at most four candidate edge labels. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)
open scoped Classical

structure BoundaryCursorData (V : Type*) where
  previous : Option (BoundaryPiece V)
  remaining : List (BoundaryPiece V)

def advanceBoundaryWithPrevious {V : Type*} (y : ℝ) :
    List (BoundaryPiece V) → Option (BoundaryPiece V) → Counted (BoundaryCursorData V)
  | [], before => ⟨⟨before, []⟩, 8⟩
  | piece :: tail, before =>
    if piece.passed y then
      let rest := advanceBoundaryWithPrevious y tail (some piece)
      ⟨rest.out, rest.steps + 12⟩
    else ⟨⟨before, piece :: tail⟩, 8⟩

theorem advanceBoundaryWithPrevious_remaining {V : Type*} (y : ℝ)
    (pieces : List (BoundaryPiece V)) (before : Option (BoundaryPiece V)) :
    let result := advanceBoundaryWithPrevious y pieces before
    result.out.remaining = (advanceBoundary y pieces).out ∧ result.steps = (advanceBoundary y pieces).steps := by
  induction pieces generalizing before with
  | nil => simp [advanceBoundaryWithPrevious, advanceBoundary]
  | cons piece tail ih =>
    by_cases h : piece.passed y = true
    · have hRec := ih (some piece)
      simp [advanceBoundaryWithPrevious, advanceBoundary, h, hRec.1, hRec.2]
    · simp [advanceBoundaryWithPrevious, advanceBoundary, h]

theorem advanceBoundaryWithPrevious_partition {V : Type*} (y : ℝ)
    (pieces : List (BoundaryPiece V)) (before : Option (BoundaryPiece V)) :
    let result := advanceBoundaryWithPrevious y pieces before
    ∃ earlier, pieces = earlier ++ result.out.remaining ∧
      result.out.previous = earlier.getLast?.or before ∧ ∀ p ∈ earlier, p.passed y = true := by
  induction pieces generalizing before with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | cons piece tail ih =>
    by_cases hp : piece.passed y = true
    · let rest := advanceBoundaryWithPrevious y tail (some piece)
      obtain ⟨earlier, hSplit, hLast, hPassed⟩ := ih (some piece)
      simp only [advanceBoundaryWithPrevious, ite_eq_left hp]
      refine ⟨piece :: earlier, congrArg (List.cons piece) hSplit, ?_, ?_⟩
      · change rest.out.previous = _
        rw [hLast]
        cases he : earlier.getLast? with
        | none => simp [List.getLast?_cons, he]
        | some part => simp [List.getLast?_cons, he]
      · intro p hMem
        rcases List.mem_cons.mp hMem with he | hMem
        · rwa [he]
        · exact hPassed p hMem
    · simp only [advanceBoundaryWithPrevious, ite_eq_right hp]
      exact ⟨[], rfl, rfl, by simp⟩

theorem advanceBoundaryWithPrevious_compose {V : Type*} {x y : ℝ} (h : x ≤ y)
    (pieces : List (BoundaryPiece V)) (before : Option (BoundaryPiece V)) :
    let cursor := (advanceBoundaryWithPrevious x pieces before).out
    (advanceBoundaryWithPrevious y cursor.remaining cursor.previous).out =
      (advanceBoundaryWithPrevious y pieces before).out := by
  induction pieces generalizing before with
  | nil => rfl
  | cons p tail ih =>
    by_cases hx : p.passed x = true
    · have hy := p.passed_mono h hx
      simpa only [advanceBoundaryWithPrevious, ite_eq_left hx, ite_eq_left hy] using ih (some p)
    · simp only [advanceBoundaryWithPrevious, ite_eq_right hx]

theorem advanceBoundaryWithPrevious_idempotent {V : Type*} (y : ℝ) (pieces : List (BoundaryPiece V))
    (before : Option (BoundaryPiece V)) :
    let cursor := (advanceBoundaryWithPrevious y pieces before).out
    (advanceBoundaryWithPrevious y cursor.remaining cursor.previous).out = cursor :=
  advanceBoundaryWithPrevious_compose le_rfl pieces before

def pieceLabels {V : Type*} : Option (BoundaryPiece V) → List V
  | none => []
  | some piece => (piece.west.map BoundaryLimit.neighbor).toList ++ (piece.east.map BoundaryLimit.neighbor).toList

def collectBoundaryLabels {n : Nat} (cursor : BoundaryCursorData (Fin n)) (eligible : Fin n → Bool)
    (site : Fin n) : Counted (List (Fin n)) :=
  let candidates := pieceLabels cursor.previous ++ pieceLabels cursor.remaining.head?
  ⟨(candidates.filter (fun v => eligible v && decide (v ≠ site))).dedup, 120⟩

theorem collectBoundaryLabels_membership {n : Nat} (cursor : BoundaryCursorData (Fin n)) (eligible : Fin n → Bool)
    (site v : Fin n) :
    v ∈ (collectBoundaryLabels cursor eligible site).out ↔
      (v ∈ pieceLabels cursor.previous ∨ v ∈ pieceLabels cursor.remaining.head?) ∧ eligible v = true ∧ v ≠ site := by
  simp [collectBoundaryLabels, List.mem_dedup, List.mem_filter, Bool.and_eq_true]
  tauto

theorem collectBoundaryLabels_nodup {n : Nat} (cursor : BoundaryCursorData (Fin n)) (eligible : Fin n → Bool)
    (site : Fin n) : (collectBoundaryLabels cursor eligible site).out.Nodup := by
  exact List.nodup_dedup _

theorem pieceLabels_length {V : Type*} (piece : Option (BoundaryPiece V)) : (pieceLabels piece).length ≤ 2 := by
  cases piece with
  | none => simp [pieceLabels]
  | some p => cases hw : p.west <;> cases he : p.east <;> simp [pieceLabels, hw, he]

theorem collectBoundaryLabels_length {n : Nat} (cursor : BoundaryCursorData (Fin n)) (eligible : Fin n → Bool)
    (site : Fin n) : (collectBoundaryLabels cursor eligible site).out.length ≤ 4 := by
  let candidates := pieceLabels cursor.previous ++ pieceLabels cursor.remaining.head?
  let filter := candidates.filter (fun v => eligible v && decide (v ≠ site))
  change filter.dedup.length ≤ 4
  have hList : filter.dedup.length ≤ candidates.length :=
    (List.dedup_sublist filter).length_le.trans (List.filter_sublist.length_le)
  have hPrev := pieceLabels_length cursor.previous
  have hNow := pieceLabels_length cursor.remaining.head?
  apply hList.trans
  rw [List.length_append]
  omega

theorem sliceContacts_mem_pieceLabels {V : Type*} (piece : BoundaryPiece V) (x y : ℝ) (v : V)
    (hv : v ∈ (sliceContacts piece x y).out) : v ∈ pieceLabels (some piece) := by
  unfold sliceContacts at hv
  change v ∈ (piece.west.map BoundaryLimit.neighbor).toList ++ (piece.east.map BoundaryLimit.neighbor).toList
  rcases List.mem_append.mp hv with hWest | hEast
  · apply List.mem_append_left
    cases hw : piece.west with
    | none =>
      rw [hw] at hWest
      exact (List.not_mem_nil hWest).elim
    | some bound =>
      rw [hw] at hWest
      change v ∈ (if bound.line.eval y = x then [bound.neighbor] else []) at hWest
      by_cases he : bound.line.eval y = x
      · simpa only [hw, Option.map_some, Option.toList_some, ite_eq_left he] using hWest
      · simp [he] at hWest
  · apply List.mem_append_right
    cases he : piece.east with
    | none =>
      rw [he] at hEast
      exact (List.not_mem_nil hEast).elim
    | some bound =>
      rw [he] at hEast
      change v ∈ (if bound.line.eval y = x then [bound.neighbor] else []) at hEast
      by_cases ht : bound.line.eval y = x
      · simpa only [he, Option.map_some, Option.toList_some, ite_eq_left ht] using hEast
      · simp [ht] at hEast

end ConvexLean.AreaEnvelope
