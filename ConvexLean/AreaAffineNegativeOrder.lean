import ConvexLean.AreaAffineRightOrder

/-! Compare affine bounds on the initial unbounded interval. The larger
slope is lower there; equal slopes compare by their intercepts. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)
open scoped Classical

def affineLENegative (a b : AffineLine) : Bool :=
  decide (b.slope < a.slope ∨ a.slope = b.slope ∧ a.intercept ≤ b.intercept)

private theorem affineLT_negative (a b : AffineLine) (hs : b.slope < a.slope) :
    ∃ lower, ∀ y < lower, a.eval y < b.eval y := by
  refine ⟨(b.intercept - a.intercept) / (a.slope - b.slope), fun y hy => ?_⟩
  have h := (lt_div_iff₀ (sub_pos.mpr hs)).mp hy
  unfold AffineLine.eval
  nlinarith only [h]

theorem affineLENegative_spec (a b : AffineLine) :
    ∃ lower, ∀ y < lower, affineLENegative a b = true ↔ a.eval y ≤ b.eval y := by
  rcases lt_trichotomy a.slope b.slope with hLt | he | hGt
  · obtain ⟨lower, hLower⟩ := affineLT_negative b a hLt
    refine ⟨lower, fun y hy => ?_⟩
    simp [affineLENegative, hLt.not_gt, hLt.ne, (hLower y hy).not_ge]
  · refine ⟨0, fun y _ => ?_⟩
    simp [affineLENegative, he, AffineLine.eval]
  · obtain ⟨lower, hLower⟩ := affineLT_negative a b hGt
    refine ⟨lower, fun y hy => ?_⟩
    simp [affineLENegative, hGt, (hLower y hy).le]

def classifySeamLeftNegative {V : Type*} (p : BoundaryPiece V) (other : V) (line : AffineLine) :
    Counted (Option (BoundaryPiece V)) :=
  if p.west.any (fun bound => !affineLENegative bound.line line) then ⟨none, 32⟩
  else if p.east.any (fun bound => affineLENegative bound.line line) then ⟨some p, 48⟩
  else ⟨some (seamLeftBoundary p other line).out, 60⟩

def classifySeamRightNegative {V : Type*} (p : BoundaryPiece V) (other : V) (line : AffineLine) :
    Counted (Option (BoundaryPiece V)) :=
  if p.east.any (fun bound => !affineLENegative line bound.line) then ⟨none, 32⟩
  else if p.west.any (fun bound => affineLENegative line bound.line) then ⟨some p, 48⟩
  else ⟨some (seamRightBoundary p other line).out, 60⟩

private theorem optionalLimit_negative {V : Type*} (candidate : Option (BoundaryLimit V))
    (a b : BoundaryLimit V → AffineLine) : ∃ lower, ∀ y < lower, ∀ limit, candidate = some limit →
      affineLENegative (a limit) (b limit) = decide ((a limit).eval y ≤ (b limit).eval y) := by
  cases candidate with
  | none => exact ⟨0, fun _ _ _ h => by cases h⟩
  | some bound =>
    obtain ⟨lower, h⟩ := affineLENegative_spec (a bound) (b bound)
    refine ⟨lower, fun y hy limit hEq => ?_⟩
    cases Option.some.inj hEq
    exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using h y hy)

theorem classifySeamLeftNegative_spec {V : Type*} (p : BoundaryPiece V) (other : V) (line : AffineLine) :
    ∃ lower, ∀ y < lower, (classifySeamLeftNegative p other line).out = (classifySeamLeft p other line y).out := by
  obtain ⟨a, hWest⟩ := optionalLimit_negative p.west BoundaryLimit.line (fun _ => line)
  obtain ⟨b, hEast⟩ := optionalLimit_negative p.east BoundaryLimit.line (fun _ => line)
  refine ⟨min a b, fun t ht => ?_⟩
  have hA := ht.trans_le (min_le_left a b)
  have hB := ht.trans_le (min_le_right a b)
  have hW : p.west.any (fun bound => !affineLENegative bound.line line) = true ↔ ¬p.westAllows t (line.eval t) := by
    cases he : p.west with
    | none => simp [BoundaryPiece.westAllows, he]
    | some bound => simp [BoundaryPiece.westAllows, he, hWest t hA bound he]
  have hE : p.east.any (fun bound => affineLENegative bound.line line) =
      p.east.any (fun bound => decide (bound.line.eval t ≤ line.eval t)) := by
    cases he : p.east with
    | none => rfl
    | some bound => exact hEast t hB bound he
  by_cases h : ¬ p.westAllows t (line.eval t)
  · simp only [classifySeamLeftNegative, classifySeamLeft, ite_eq_left h, ite_eq_left (hW.mpr h)]
  · have h' : ¬ p.west.any (fun bound => !affineLENegative bound.line line) = true := fun he => h (hW.mp he)
    simp only [classifySeamLeftNegative, classifySeamLeft, ite_eq_right h, ite_eq_right h', hE]
    split <;> rfl

theorem classifySeamRightNegative_spec {V : Type*} (p : BoundaryPiece V) (other : V) (line : AffineLine) :
    ∃ lower, ∀ y < lower, (classifySeamRightNegative p other line).out = (classifySeamRight p other line y).out := by
  obtain ⟨a, hWest⟩ := optionalLimit_negative p.west (fun _ => line) BoundaryLimit.line
  obtain ⟨b, hEast⟩ := optionalLimit_negative p.east (fun _ => line) BoundaryLimit.line
  refine ⟨min a b, fun t ht => ?_⟩
  have hA := ht.trans_le (min_le_left a b)
  have hB := ht.trans_le (min_le_right a b)
  have hE : p.east.any (fun bound => !affineLENegative line bound.line) = true ↔ ¬p.eastAllows t (line.eval t) := by
    cases he : p.east with
    | none => simp [BoundaryPiece.eastAllows, he]
    | some bound => simp [BoundaryPiece.eastAllows, he, hEast t hB bound he]
  have hW : p.west.any (fun bound => affineLENegative line bound.line) =
      p.west.any (fun bound => decide (line.eval t ≤ bound.line.eval t)) := by
    cases he : p.west with
    | none => rfl
    | some bound => exact hWest t hA bound he
  by_cases h : ¬ p.eastAllows t (line.eval t)
  · simp only [classifySeamRightNegative, classifySeamRight, ite_eq_left h, ite_eq_left (hE.mpr h)]
  · have h' : ¬ p.east.any (fun bound => !affineLENegative line bound.line) = true := fun he => h (hE.mp he)
    simp only [classifySeamRightNegative, classifySeamRight, ite_eq_right h, ite_eq_right h', hW]
    split <;> rfl

def positiveWidthAfter {V : Type*} (p : BoundaryPiece V) (y : ℝ) : Bool :=
  match p.west, p.east with
  | some west, some east => !affineLEAfter east.line west.line y
  | _, _ => true

def positiveWidthNegative {V : Type*} (p : BoundaryPiece V) : Bool :=
  match p.west, p.east with
  | some west, some east => !affineLENegative east.line west.line
  | _, _ => true

def positiveWidthAt {V : Type*} (p : BoundaryPiece V) (y : ℝ) : Prop :=
  match p.west, p.east with
  | some west, some east => west.line.eval y < east.line.eval y
  | _, _ => True

theorem positiveWidthAfter_spec {V : Type*} (p : BoundaryPiece V) (y : ℝ) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo y (y + δ), positiveWidthAfter p y = true ↔ positiveWidthAt p t := by
  cases he : p.west with
  | none => exact ⟨1, zero_lt_one, fun _ _ => by simp [positiveWidthAfter, positiveWidthAt, he]⟩
  | some west =>
    cases he' : p.east with
    | none => exact ⟨1, zero_lt_one, fun _ _ => by simp [positiveWidthAfter, positiveWidthAt, he, he']⟩
    | some east =>
      obtain ⟨δ, hδ, h⟩ := affineLEAfter_spec east.line west.line y
      refine ⟨δ, hδ, fun t ht => ?_⟩
      have hNeg := (h t ht).not
      simpa [positiveWidthAfter, positiveWidthAt, he, he'] using hNeg

theorem positiveWidth_of_separated_slice {V : Type*} (p : BoundaryPiece V) (y a b : ℝ)
    (hA : p.allows y a) (hB : p.allows y b) (hDiff : a < b) : positiveWidthAt p y := by
  cases he : p.west with
  | none => simp [positiveWidthAt, he]
  | some west =>
    cases he' : p.east with
    | none => simp [positiveWidthAt, he, he']
    | some east =>
      have hLo : west.line.eval y ≤ a := by simpa [BoundaryPiece.westAllows, he] using hA.2.1
      have hHi : b ≤ east.line.eval y := by simpa [BoundaryPiece.eastAllows, he'] using hB.2.2
      simpa only [positiveWidthAt, he, he'] using hLo.trans_lt (hDiff.trans_le hHi)

theorem positiveWidthNegative_spec {V : Type*} (p : BoundaryPiece V) :
    ∃ lower, ∀ y < lower, positiveWidthNegative p = true ↔ positiveWidthAt p y := by
  cases he : p.west with
  | none => exact ⟨0, fun _ _ => by simp [positiveWidthNegative, positiveWidthAt, he]⟩
  | some west =>
    cases he' : p.east with
    | none => exact ⟨0, fun _ _ => by simp [positiveWidthNegative, positiveWidthAt, he, he']⟩
    | some east =>
      obtain ⟨lower, h⟩ := affineLENegative_spec east.line west.line
      exact ⟨lower, fun y hy => by simpa [positiveWidthNegative, positiveWidthAt, he, he'] using (h y hy).not⟩

end ConvexLean.AreaEnvelope
