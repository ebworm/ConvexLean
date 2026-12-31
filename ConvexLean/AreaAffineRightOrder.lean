import ConvexLean.AreaSeamSliceClassify

/-! Compare two affine boundaries immediately after an event without
choosing a numerical perturbation. Equal event values are ordered by
their outgoing slopes. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)
open scoped Classical

def affineLEAfter (a b : AffineLine) (y : ℝ) : Bool :=
  decide (a.eval y < b.eval y ∨ a.eval y = b.eval y ∧ a.slope ≤ b.slope)

private theorem affineLT_neighborhood (a b : AffineLine) (y : ℝ) (he : a.eval y < b.eval y) :
    ∃ δ > 0, ∀ t, |t - y| < δ → a.eval t < b.eval t := by
  have hContinuous (line : AffineLine) : Continuous line.eval := by
    unfold AffineLine.eval
    fun_prop
  have hOpen : IsOpen {t : ℝ | a.eval t < b.eval t} := isOpen_lt (hContinuous a) (hContinuous b)
  obtain ⟨δ, hPos, hBall⟩ := Metric.isOpen_iff.mp hOpen y he
  exact ⟨δ, hPos, fun t ht => hBall (by simpa [Metric.mem_ball, Real.dist_eq] using ht)⟩

theorem affineLEAfter_spec (a b : AffineLine) (y : ℝ) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo y (y + δ), affineLEAfter a b y = true ↔ a.eval t ≤ b.eval t := by
  rcases lt_trichotomy (a.eval y) (b.eval y) with hLt | he | hGt
  · obtain ⟨δ, hδ, hNear⟩ := affineLT_neighborhood a b y hLt
    refine ⟨δ, hδ, fun t ht => ?_⟩
    have ht' : |t - y| < δ := by rw [abs_of_pos (sub_pos.mpr ht.1)]; linarith only [ht.2]
    exact ⟨fun _ => (hNear t ht').le, fun _ => by simp [affineLEAfter, hLt]⟩
  · refine ⟨1, zero_lt_one, fun t ht => ?_⟩
    have hLine : b.eval t - a.eval t = (b.slope - a.slope) * (t - y) := by
      unfold AffineLine.eval at he ⊢
      linear_combination -he
    have hRight : 0 < t - y := sub_pos.mpr ht.1
    simp only [affineLEAfter, he, lt_self_iff_false, true_and, false_or, decide_eq_true_eq]
    constructor
    · intro h
      exact sub_nonneg.mp (by rw [hLine]; exact mul_nonneg (sub_nonneg.mpr h) hRight.le)
    · intro h
      have hProduct : 0 ≤ (b.slope - a.slope) * (t - y) := by rw [← hLine]; exact sub_nonneg.mpr h
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hProduct hRight)
  · obtain ⟨δ, hδ, hNear⟩ := affineLT_neighborhood b a y hGt
    refine ⟨δ, hδ, fun t ht => ?_⟩
    have ht' : |t - y| < δ := by rw [abs_of_pos (sub_pos.mpr ht.1)]; linarith only [ht.2]
    simp [affineLEAfter, hGt.not_gt, hGt.ne', (hNear t ht').not_ge]

def classifySeamLeftAfter {V : Type*} (p : BoundaryPiece V) (other : V) (line : AffineLine) (y : ℝ) :
    Counted (Option (BoundaryPiece V)) :=
  if p.west.any (fun bound => !affineLEAfter bound.line line y) then ⟨none, 40⟩
  else if p.east.any (fun bound => affineLEAfter bound.line line y) then ⟨some p, 64⟩
  else ⟨some (seamLeftBoundary p other line).out, 76⟩

def classifySeamRightAfter {V : Type*} (p : BoundaryPiece V) (other : V) (line : AffineLine) (y : ℝ) :
    Counted (Option (BoundaryPiece V)) :=
  if p.east.any (fun bound => !affineLEAfter line bound.line y) then ⟨none, 40⟩
  else if p.west.any (fun bound => affineLEAfter line bound.line y) then ⟨some p, 64⟩
  else ⟨some (seamRightBoundary p other line).out, 76⟩

private theorem boundLEAfter {V : Type*} (bound : Option (BoundaryLimit V))
    (a b : BoundaryLimit V → AffineLine) (y : ℝ) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo y (y + δ), ∀ limit, bound = some limit →
      affineLEAfter (a limit) (b limit) y = decide ((a limit).eval t ≤ (b limit).eval t) := by
  cases bound with
  | none => exact ⟨1, zero_lt_one, fun _ _ _ h => by cases h⟩
  | some limit =>
    obtain ⟨δ, hδ, hSpec⟩ := affineLEAfter_spec (a limit) (b limit) y
    refine ⟨δ, hδ, fun t ht w hw => ?_⟩
    cases Option.some.inj hw
    exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using hSpec t ht)

theorem classifySeamLeftAfter_spec {V : Type*} (p : BoundaryPiece V) (other : V) (line : AffineLine) (y : ℝ) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo y (y + δ),
      (classifySeamLeftAfter p other line y).out = (classifySeamLeft p other line t).out := by
  obtain ⟨a, ha, hWest⟩ := boundLEAfter p.west BoundaryLimit.line (fun _ => line) y
  obtain ⟨b, hb, hEast⟩ := boundLEAfter p.east BoundaryLimit.line (fun _ => line) y
  refine ⟨min a b, lt_min ha hb, fun t ht => ?_⟩
  have hA : t ∈ Set.Ioo y (y + a) := ⟨ht.1, ht.2.trans_le (by linarith only [min_le_left a b])⟩
  have hB : t ∈ Set.Ioo y (y + b) := ⟨ht.1, ht.2.trans_le (by linarith only [min_le_right a b])⟩
  have hW : p.west.any (fun bound => !affineLEAfter bound.line line y) = true ↔ ¬p.westAllows t (line.eval t) := by
    cases he : p.west with
    | none => simp [BoundaryPiece.westAllows, he]
    | some bound => simp [BoundaryPiece.westAllows, he, hWest t hA bound he]
  have hE : p.east.any (fun bound => affineLEAfter bound.line line y) =
      p.east.any (fun bound => decide (bound.line.eval t ≤ line.eval t)) := by
    cases he : p.east with
    | none => rfl
    | some bound => exact hEast t hB bound he
  by_cases h : ¬ p.westAllows t (line.eval t)
  · simp only [classifySeamLeftAfter, classifySeamLeft, ite_eq_left h, ite_eq_left (hW.mpr h)]
  · have h' : ¬ p.west.any (fun bound => !affineLEAfter bound.line line y) = true := fun he => h (hW.mp he)
    simp only [classifySeamLeftAfter, classifySeamLeft, ite_eq_right h, ite_eq_right h', hE]
    split <;> rfl

theorem classifySeamRightAfter_spec {V : Type*} (p : BoundaryPiece V) (other : V) (line : AffineLine) (y : ℝ) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo y (y + δ),
      (classifySeamRightAfter p other line y).out = (classifySeamRight p other line t).out := by
  obtain ⟨a, ha, hWest⟩ := boundLEAfter p.west (fun _ => line) BoundaryLimit.line y
  obtain ⟨b, hb, hEast⟩ := boundLEAfter p.east (fun _ => line) BoundaryLimit.line y
  refine ⟨min a b, lt_min ha hb, fun t ht => ?_⟩
  have hA : t ∈ Set.Ioo y (y + a) := ⟨ht.1, ht.2.trans_le (by linarith only [min_le_left a b])⟩
  have hB : t ∈ Set.Ioo y (y + b) := ⟨ht.1, ht.2.trans_le (by linarith only [min_le_right a b])⟩
  have hE : p.east.any (fun bound => !affineLEAfter line bound.line y) = true ↔ ¬p.eastAllows t (line.eval t) := by
    cases he : p.east with
    | none => simp [BoundaryPiece.eastAllows, he]
    | some bound => simp [BoundaryPiece.eastAllows, he, hEast t hB bound he]
  have hW : p.west.any (fun bound => affineLEAfter line bound.line y) =
      p.west.any (fun bound => decide (line.eval t ≤ bound.line.eval t)) := by
    cases he : p.west with
    | none => rfl
    | some bound => exact hWest t hA bound he
  by_cases h : ¬ p.eastAllows t (line.eval t)
  · simp only [classifySeamRightAfter, classifySeamRight, ite_eq_left h, ite_eq_left (hE.mpr h)]
  · have h' : ¬ p.east.any (fun bound => !affineLEAfter line bound.line y) = true := fun he => h (hE.mp he)
    simp only [classifySeamRightAfter, classifySeamRight, ite_eq_right h, ite_eq_right h', hW]
    split <;> rfl

end ConvexLean.AreaEnvelope
