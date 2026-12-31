import ConvexLean.AreaBoundaryOrdinate
import ConvexLean.AreaBoundaryDirectory

/-! Scan a stored boundary row for a strict support point in one of its spans. -/
namespace ConvexLean.AreaEnvelope

open AreaBuckets (StrictSupport)
open Cost (Counted)

noncomputable section

def searchStrictBoundary {V : Type*} (low : Option ℝ) : List (BoundaryPiece V) → Counted (Option Point)
  | [] => ⟨none, 4⟩
  | piece :: rest =>
    match sampleStrictBoundaryPiece low piece with
    | some q => ⟨some q, 96⟩
    | none =>
      match piece.endsAt with
      | none => ⟨none, 96⟩
      | some cap =>
        let next := searchStrictBoundary (some cap) rest
        ⟨next.out, next.steps + 96⟩

theorem searchStrictBoundary_steps {V : Type*} (low : Option ℝ) (pieces : List (BoundaryPiece V)) :
    (searchStrictBoundary low pieces).steps ≤ 96 * pieces.length + 4 := by
  induction pieces generalizing low with
  | nil => simp [searchStrictBoundary]
  | cons p ps ih =>
    cases hs : sampleStrictBoundaryPiece low p with
    | some q => simp [searchStrictBoundary, hs, Nat.mul_succ]
    | none =>
      cases he : p.endsAt with
      | none => simp [searchStrictBoundary, hs, he, Nat.mul_succ]
      | some cap =>
        have hNext := ih (some cap)
        simp only [searchStrictBoundary, hs, he, List.length_cons, Nat.mul_succ]
        omega

private theorem passed_eq_true_at_cap {V : Type*} (p : BoundaryPiece V) {cap y : ℝ}
    (hEnd : p.endsAt = some cap) : p.passed y = true ↔ cap ≤ y := by
  simp [BoundaryPiece.passed, hEnd]

private theorem not_passed_before {V : Type*} {p : BoundaryPiece V} {y : ℝ} :
    p.passed y = false ↔ beforeOrdinate p.endsAt y := by
  cases h : p.endsAt <;> simp [BoundaryPiece.passed, beforeOrdinate, h, not_le]

theorem searchStrictBoundary_sound {V : Type*} (low : Option ℝ) (pieces : List (BoundaryPiece V))
    (hOrder : pieces.Pairwise BoundaryPiece.endsBefore)
    (hLow : ∀ l, low = some l → ∀ p ∈ pieces, ∀ y, p.endsAt = some y → l < y) {q : Point}
    (hFound : (searchStrictBoundary low pieces).out = some q) :
    afterOrdinate low q.2 ∧
      ∃ p, (advanceBoundary q.2 pieces).out.head? = some p ∧ p.strictAllows q.2 q.1 := by
  induction pieces generalizing low with
  | nil => simp [searchStrictBoundary] at hFound
  | cons p ps ih =>
    obtain ⟨hFirst, hTail⟩ := List.pairwise_cons.mp hOrder
    cases hs : sampleStrictBoundaryPiece low p with
    | some b =>
      have he : b = q := by simpa [searchStrictBoundary, hs] using hFound
      subst b
      obtain ⟨hAfter, hBefore, hStrict⟩ := sampleStrictBoundaryPiece_sound hs
      have hp := not_passed_before.mpr hBefore
      exact ⟨hAfter, p, by simp [advanceBoundary, hp], hStrict⟩
    | none =>
      cases he : p.endsAt with
      | none => simp [searchStrictBoundary, hs, he] at hFound
      | some cap =>
        have hk (l : ℝ) (hl : some cap = some l) (r : BoundaryPiece V) (hr : r ∈ ps) (y : ℝ)
            (hy : r.endsAt = some y) : l < y := by
          cases hl
          exact hFirst r hr cap y he hy
        have hRest : (searchStrictBoundary (some cap) ps).out = some q := by
          simpa only [searchStrictBoundary, hs, he] using hFound
        obtain ⟨hAfter, r, hr, hStrict⟩ := ih (some cap) hTail hk hRest
        have hq := hAfter cap rfl
        have hp := (passed_eq_true_at_cap p he).mpr hq.le
        exact ⟨fun l hl => (hLow l hl p List.mem_cons_self cap he).trans hq,
          r, by simpa only [advanceBoundary, hp, ite_true] using hr, hStrict⟩

theorem searchStrictBoundary_complete {V : Type*} (low : Option ℝ) (pieces : List (BoundaryPiece V))
    {q : Point} (hLow : atOrAfterOrdinate low q.2) {piece : BoundaryPiece V}
    (hHead : (advanceBoundary q.2 pieces).out.head? = some piece) (hStrict : piece.strictAllows q.2 q.1) :
    (searchStrictBoundary low pieces).out.isSome = true := by
  induction pieces generalizing low with
  | nil => simp [advanceBoundary] at hHead
  | cons p ps ih =>
    cases hs : sampleStrictBoundaryPiece low p with
    | some b => simp [searchStrictBoundary, hs]
    | none =>
      cases hPassed : p.passed q.2 with
      | false =>
        have he : p = piece := by simpa [advanceBoundary, hPassed] using hHead
        subst p
        have hSample := sampleStrictBoundaryPiece_complete hLow (not_passed_before.mp hPassed) hStrict
        simp [hs] at hSample
      | true =>
        have hRest : (advanceBoundary q.2 ps).out.head? = some piece := by
          simpa only [advanceBoundary, hPassed, ite_true] using hHead
        cases he : p.endsAt with
        | none => simp [BoundaryPiece.passed, he] at hPassed
        | some cap =>
          have hAfter : atOrAfterOrdinate (some cap) q.2 :=
            fun z hz => (Option.some.inj hz) ▸ (passed_eq_true_at_cap p he).mp hPassed
          simpa only [searchStrictBoundary, hs, he] using ih (some cap) hAfter hRest

end
end ConvexLean.AreaEnvelope
