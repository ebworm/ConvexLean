import ConvexLean.Coordinates
import ConvexLean.Directions

/-! A finite mark rotates the direction order so that the rightward ray of
    its slope is the cut. No edge has the cut slope. -/
noncomputable section
namespace ConvexLean.Directions

open Scan (Edge)
open Prod.Lex

variable {n : ℕ}

def finiteDirection (P : Input n) (t : ℝ) (e : Edge (Fin n)) : ℕ ×ₗ (ℕ ×ₗ ℝ) :=
  toLex (if half P e = 0 ∧ slope (P.pt e.1) (P.pt e.2) < t then 1 else 0, direction P e)

theorem finiteDirection_rotate (P : Input n) (t : ℝ) (e : Edge (Fin n)) :
    finiteDirection P t e =
      toLex (if direction P e < toLex (0, t) then 1 else 0, direction P e) := by
  have hFromCut :
      direction P e < toLex (0, t) ↔ half P e = 0 ∧ slope (P.pt e.1) (P.pt e.2) < t := by
    simp [direction, Prod.Lex.toLex_lt_toLex]
  by_cases h : direction P e < toLex (0, t)
  · simp [finiteDirection, h, hFromCut.mp h]
  · simp [finiteDirection, h, mt hFromCut.mpr h]

private theorem frame_slope (t : ℝ) {a b : Point} (hx : b.1 ≠ a.1)
    (ht : slope a b ≠ t) : slope (frame t a) (frame t b) = -1 / (slope a b - t) := by
  rw [slope, frame_x_diff t hx]
  change (-b.1 - -a.1) / ((slope a b - t) * (b.1 - a.1)) = -1 / (slope a b - t)
  field_simp [sub_ne_zero.mpr hx, sub_ne_zero.mpr ht]
  <;> ring

private theorem frame_half_eq_zero (t : ℝ) {a b : Point} (hx : b.1 ≠ a.1) :
    (frame t a).1 < (frame t b).1 ↔
      (t < slope a b ∧ a.1 < b.1) ∨ (slope a b < t ∧ b.1 < a.1) := by
  rw [← sub_pos, frame_x_diff t hx, mul_pos_iff]
  simp only [sub_pos, sub_neg]

private theorem frac_lt_iff_same_side {s u t : ℝ}
    (h : (t < s ∧ t < u) ∨ (s < t ∧ u < t)) :
    (-1 : ℝ) / (s - t) < -1 / (u - t) ↔ s < u := by
  have hs : s ≠ t := h.elim (fun h => h.1.ne') (fun h => h.1.ne)
  have hu : u ≠ t := h.elim (fun h => h.2.ne') (fun h => h.2.ne)
  have hp : 0 < (s - t) * (u - t) :=
    h.elim (fun h => mul_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2))
      (fun h => mul_pos_of_neg_of_neg (sub_neg.mpr h.1) (sub_neg.mpr h.2))
  have he : ((-1 : ℝ) / (u - t) - -1 / (s - t)) * ((s - t) * (u - t)) = u - s := by
    field_simp [sub_ne_zero.mpr hs, sub_ne_zero.mpr hu]
    <;> ring
  constructor
  · intro h
    have h' := mul_pos (sub_pos.mpr h) hp
    rw [he] at h'
    exact sub_pos.mp h'
  · intro h
    by_contra! h'
    have h'' := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h') hp.le
    rw [he] at h''
    exact (sub_pos.mpr h).not_ge h''

/-- Directions sorted after a finite cut correspond to the usual vertical
    cut after applying the mark's frame. -/
theorem finiteDirection_lt_iff_framed {P : Input n} {a b : Edge (Fin n)} (t : ℝ)
    (hx : Function.Injective fun i => (P.pt i).1) (ha : a.1 ≠ a.2) (hb : b.1 ≠ b.2)
    (ht : ∀ i j, i ≠ j → slope (P.pt i) (P.pt j) ≠ t) :
    finiteDirection P t a < finiteDirection P t b ↔ directionLT (framed P t) a b := by
  have haX : (P.pt a.2).1 ≠ (P.pt a.1).1 := fun h => ha (hx h.symm)
  have hbX : (P.pt b.2).1 ≠ (P.pt b.1).1 := fun h => hb (hx h.symm)
  have hta := ht a.1 a.2 ha
  have htb := ht b.1 b.2 hb
  have hframeA := frame_half_eq_zero t (a := P.pt a.1) (b := P.pt a.2) haX
  have hframeB := frame_half_eq_zero t (a := P.pt b.1) (b := P.pt b.2) hbX
  let sa := slope (P.pt a.1) (P.pt a.2)
  let sb := slope (P.pt b.1) (P.pt b.2)
  have haf : slope ((framed P t).pt a.1) ((framed P t).pt a.2) = -1 / (sa - t) :=
    frame_slope t haX hta
  have hbf : slope ((framed P t).pt b.1) ((framed P t).pt b.2) = -1 / (sb - t) :=
    frame_slope t hbX htb
  have hquot := @frac_lt_iff_same_side sa sb t
  have hSa : slope (P.pt a.1) (P.pt a.2) = sa := rfl
  have hSb : slope (P.pt b.1) (P.pt b.2) = sb := rfl
  rw [finiteDirection, finiteDirection, Prod.Lex.toLex_lt_toLex, directionLT_iff, haf, hbf]
  change (_ ∨ _ ∧ directionLT P a b) ↔ _
  rw [directionLT_iff]
  change (_ ∨ _ ∧ (_ ∨ _ ∧ sa < sb)) ↔ _
  change (((framed P t).pt a.1).1 < ((framed P t).pt a.2).1) ↔ _ at hframeA
  change (((framed P t).pt b.1).1 < ((framed P t).pt b.2).1) ↔ _ at hframeB
  simp only [half, hframeA, hframeB, hSa, hSb]
  change sa ≠ t at hta
  change sb ≠ t at htb
  have hNeg : (-1 : ℝ) < 0 := neg_lt_zero.mpr zero_lt_one
  rcases lt_or_gt_of_ne haX with hax | hax <;> rcases lt_or_gt_of_ne hbX with hbx | hbx <;>
    rcases lt_or_gt_of_ne hta with hat | hat <;> rcases lt_or_gt_of_ne htb with hbt | hbt
  all_goals
    simp [hax, hbx, hax.not_gt, hbx.not_gt, hat, hbt, hat.not_gt, hbt.not_gt]
  all_goals
    first
    | exact (hquot (Or.inl ⟨hat, hbt⟩)).symm
    | exact (hquot (Or.inr ⟨hat, hbt⟩)).symm
    | exact hat.trans hbt
    | exact (hbt.trans hat).le
    | exact (div_neg_of_neg_of_pos hNeg (sub_pos.mpr hat)).trans
        (div_pos_of_neg_of_neg hNeg (sub_neg.mpr hbt))
    | exact ((div_neg_of_neg_of_pos hNeg (sub_pos.mpr hbt)).trans
        (div_pos_of_neg_of_neg hNeg (sub_neg.mpr hat))).le

theorem finite_selected_iff {P : Input n} (t : ℝ)
    (hx : Function.Injective fun i => (P.pt i).1)
    (ht : ∀ i j, i ≠ j → slope (P.pt i) (P.pt j) ≠ t) {es : List (Edge (Fin n))} :
    Scan.Selected (schedule (framed P t)) es ↔
      es.Pairwise (fun a b => finiteDirection P t a < finiteDirection P t b) ∧
        ∀ e ∈ es, e.1 ≠ e.2 := by
  rw [schedule_selected_iff]
  constructor <;> rintro ⟨h, hNonloop⟩ <;> refine ⟨List.Pairwise.imp_of_mem ?_ h, hNonloop⟩
  · intro a b ha hb hab
    exact (finiteDirection_lt_iff_framed t hx (hNonloop a ha) (hNonloop b hb) ht).mpr hab
  · intro a b ha hb hab
    exact (finiteDirection_lt_iff_framed t hx (hNonloop a ha) (hNonloop b hb) ht).mp hab

end ConvexLean.Directions
