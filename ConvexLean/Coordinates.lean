import ConvexLean.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace ConvexLean

def pairValues {n : ℕ} (P : Input n) (f : Point → Point → ℝ) : List ℝ :=
  (List.finRange n).flatMap fun i => (List.finRange n).map fun j => f (P.pt i) (P.pt j)

private theorem mem_pairValues {n : ℕ} (P : Input n) (f : Point → Point → ℝ)
    (i j : Fin n) : f (P.pt i) (P.pt j) ∈ pairValues P f := by
  apply List.mem_flatMap.mpr
  exact ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩

def minPositive : List ℝ → Option ℝ
  | [] => none
  | a :: as =>
    if 0 < a then some ((minPositive as).elim a (min a)) else minPositive as

private theorem minPositive_spec (xs : List ℝ) :
    (∀ a, minPositive xs = some a → 0 < a) ∧
    (∀ a ∈ xs, 0 < a → ∃ d, minPositive xs = some d ∧ d ≤ a) := by
  induction xs with
  | nil => simp [minPositive]
  | cons x xs ih =>
    by_cases hx : 0 < x
    · cases ht : minPositive xs with
      | none =>
        have hnone : ∀ a ∈ xs, ¬ 0 < a := by
          intro a ha hp
          obtain ⟨d, hd, _⟩ := ih.2 a ha hp
          rw [ht] at hd
          cases hd
        simp only [minPositive, if_pos hx, ht, Option.elim_none, Option.some.injEq]
        refine ⟨fun a ha => ha ▸ hx, ?_⟩
        intro a ha hp
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨_, rfl, le_rfl⟩
        · exact (hnone a ha hp).elim
      | some t =>
        have hpos := ih.1 t ht
        simp only [minPositive, if_pos hx, ht, Option.elim_some, Option.some.injEq]
        refine ⟨fun a ha => ha ▸ lt_min hx hpos, ?_⟩
        intro a ha hp
        refine ⟨min x t, rfl, ?_⟩
        rcases List.mem_cons.mp ha with rfl | ha
        · exact min_le_left ..
        · obtain ⟨d, hd, hda⟩ := ih.2 a ha hp
          rw [ht, Option.some.injEq] at hd
          exact (min_le_right x t).trans (hd ▸ hda)
    · rw [minPositive, if_neg hx]
      refine ⟨ih.1, ?_⟩
      intro a ha hp
      rcases List.mem_cons.mp ha with rfl | ha
      · exact (hx hp).elim
      · exact ih.2 a ha hp

def maxNonneg : List ℝ → ℝ
  | [] => 0
  | a :: as => max a (maxNonneg as)

private theorem maxNonneg_nonneg (xs : List ℝ) : 0 ≤ maxNonneg xs := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih => exact ih.trans (le_max_right a (maxNonneg xs))

private theorem le_maxNonneg {xs : List ℝ} {x : ℝ} (h : x ∈ xs) : x ≤ maxNonneg xs := by
  induction xs with
  | nil => simp at h
  | cons a as ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · exact le_max_left x (maxNonneg as)
    · exact (ih ht).trans (le_max_right a (maxNonneg as))

/-- The smallest positive horizontal difference, with default one when all tie. -/
def horizontalGap {n : ℕ} (P : Input n) : ℝ :=
  (minPositive (pairValues P fun a b => b.1 - a.1)).getD 1

theorem horizontalGap_pos {n : ℕ} (P : Input n) : 0 < horizontalGap P := by
  unfold horizontalGap
  generalize h : minPositive (pairValues P fun a b => b.1 - a.1) = d
  cases d with
  | none => exact zero_lt_one
  | some a => exact (minPositive_spec _).1 a h

theorem horizontalGap_le {n : ℕ} (P : Input n) (i j : Fin n)
    (h : (P.pt i).1 < (P.pt j).1) : horizontalGap P ≤ (P.pt j).1 - (P.pt i).1 := by
  obtain ⟨d, hd, hle⟩ := (minPositive_spec _).2 _
    (mem_pairValues P (fun a b => b.1 - a.1) i j) (sub_pos.mpr h)
  simpa [horizontalGap, hd] using hle

/-- The vertical spread, computed from pair differences with zero for an empty input. -/
def verticalSpread {n : ℕ} (P : Input n) : ℝ :=
  maxNonneg (pairValues P fun a b => a.2 - b.2)

theorem verticalSpread_nonneg {n : ℕ} (P : Input n) : 0 ≤ verticalSpread P :=
  maxNonneg_nonneg _

theorem abs_vertical_sub_le {n : ℕ} (P : Input n) (i j : Fin n) :
    |(P.pt i).2 - (P.pt j).2| ≤ verticalSpread P := by
  apply abs_le.mpr
  constructor
  · have h := le_maxNonneg (mem_pairValues P (fun a b => a.2 - b.2) j i)
    change (P.pt j).2 - (P.pt i).2 ≤ verticalSpread P at h
    linarith
  · exact le_maxNonneg (mem_pairValues P (fun a b => a.2 - b.2) i j)

def shearCoefficient {n : ℕ} (P : Input n) : ℝ :=
  horizontalGap P / (2 * (1 + verticalSpread P))

theorem shearCoefficient_pos {n : ℕ} (P : Input n) : 0 < shearCoefficient P := by
  unfold shearCoefficient
  exact div_pos (horizontalGap_pos P) (by linarith [verticalSpread_nonneg P])

theorem shear_displacement_lt {n : ℕ} (P : Input n) (i j : Fin n) :
    |shearCoefficient P * ((P.pt i).2 - (P.pt j).2)| < horizontalGap P / 2 := by
  have hk := shearCoefficient_pos P
  have hcancel : shearCoefficient P * (1 + verticalSpread P) = horizontalGap P / 2 := by
    have hne : 1 + verticalSpread P ≠ 0 := by linarith [verticalSpread_nonneg P]
    unfold shearCoefficient
    field_simp
  rw [abs_mul, abs_of_pos hk, ← hcancel]
  exact mul_lt_mul_of_pos_left (by linarith [abs_vertical_sub_le P i j]) hk

def sheared {n : ℕ} (P : Input n) : Input n where
  pt i := shear (shearCoefficient P) (P.pt i)
  distinct := (shear_injective _).comp P.distinct

theorem sheared_x_lt {n : ℕ} (P : Input n) (i j : Fin n)
    (h : (P.pt i).1 < (P.pt j).1) : ((sheared P).pt i).1 < ((sheared P).pt j).1 := by
  have hgap := horizontalGap_le P i j h
  have hpos := horizontalGap_pos P
  have hdisp := (le_abs_self _).trans_lt (shear_displacement_lt P i j)
  change (P.pt i).1 + shearCoefficient P * (P.pt i).2 <
    (P.pt j).1 + shearCoefficient P * (P.pt j).2
  rw [mul_sub] at hdisp
  linarith

theorem sheared_x_lt_of_tie {n : ℕ} (P : Input n) (i j : Fin n)
    (hx : (P.pt i).1 = (P.pt j).1) (hy : (P.pt i).2 < (P.pt j).2) :
    ((sheared P).pt i).1 < ((sheared P).pt j).1 := by
  change (P.pt i).1 + shearCoefficient P * (P.pt i).2 <
    (P.pt j).1 + shearCoefficient P * (P.pt j).2
  rw [hx]
  linarith [mul_lt_mul_of_pos_left hy (shearCoefficient_pos P)]

theorem sheared_x_injective {n : ℕ} (P : Input n) :
    Function.Injective fun i => ((sheared P).pt i).1 := by
  intro i j hij
  rcases lt_trichotomy (P.pt i).1 (P.pt j).1 with h | h | h
  · exact ((ne_of_lt (sheared_x_lt P i j h)) hij).elim
  · rcases lt_trichotomy (P.pt i).2 (P.pt j).2 with hy | hy | hy
    · exact ((ne_of_lt (sheared_x_lt_of_tie P i j h hy)) hij).elim
    · exact P.distinct (Prod.ext h hy)
    · exact ((ne_of_lt (sheared_x_lt_of_tie P j i h.symm hy)) hij.symm).elim
  · exact ((ne_of_lt (sheared_x_lt P j i h)) hij.symm).elim

theorem position_sheared_iff {n : ℕ} (P : Input n) (s : Finset (Fin n)) :
    InConvexPosition (pts (sheared P) s) ↔ InConvexPosition (pts P s) := by
  have he : pts (sheared P) s = shearMap (shearCoefficient P) '' pts P s := by
    rw [pts, pts, Set.image_image]
    rfl
  rw [he]
  exact position_linear_image_iff _ (shear_injective _) _

theorem ccw_sheared_iff {n : ℕ} (P : Input n) (vs : List (Fin n)) :
    CCW (sheared P) vs ↔ CCW P vs := by
  have he (a b c : Fin n) : orient ((sheared P).pt a) ((sheared P).pt b) ((sheared P).pt c) =
      orient (P.pt a) (P.pt b) (P.pt c) := orient_shear _ _ _ _
  simp only [CCW, he]

def framed {n : ℕ} (P : Input n) (t : ℝ) : Input n where
  pt i := frame t (P.pt i)
  distinct := (frame_injective t).comp P.distinct

theorem framed_x_injective {n : ℕ} (P : Input n) (t : ℝ)
    (hx : Function.Injective fun i => (P.pt i).1)
    (hcut : ∀ i j : Fin n, i ≠ j → slope (P.pt i) (P.pt j) ≠ t) :
    Function.Injective fun i => ((framed P t).pt i).1 := by
  intro i j h
  by_contra! hne
  have hdx := sub_ne_zero.mpr (fun he => hne (hx he.symm))
  change (P.pt i).2 - t * (P.pt i).1 = (P.pt j).2 - t * (P.pt j).1 at h
  apply hcut i j hne
  unfold slope
  apply (div_eq_iff hdx).mpr
  linarith

/-- A strict gap in the global slope set supplies a cut that meets no input edge. -/
theorem midpoint_avoids_slopes {n : ℕ} (P : Input n) {lo hi : ℝ} (h : lo < hi)
    (hgap : ∀ i j : Fin n, i ≠ j →
      ¬ (lo < slope (P.pt i) (P.pt j) ∧ slope (P.pt i) (P.pt j) < hi)) :
    ∀ i j : Fin n, i ≠ j → slope (P.pt i) (P.pt j) ≠ (lo + hi) / 2 := by
  intro i j hn he
  apply hgap i j hn
  rw [he]
  constructor <;> linarith

theorem frame_x_diff {a b : Point} (t : ℝ) (h : b.1 ≠ a.1) :
    (frame t b).1 - (frame t a).1 = (slope a b - t) * (b.1 - a.1) := by
  have hs := slope_mul_dx h
  change b.2 - t * b.1 - (a.2 - t * a.1) = _
  linear_combination -hs

theorem frame_left_of_incoming {a b : Point} {t : ℝ} (h : a.1 < b.1)
    (hs : slope a b < t) : (frame t b).1 < (frame t a).1 := by
  have he := frame_x_diff t h.ne'
  have hz := mul_neg_of_neg_of_pos (sub_neg.mpr hs) (sub_pos.mpr h)
  linarith

theorem frame_left_of_outgoing {a b : Point} {t : ℝ} (h : a.1 < b.1)
    (hs : t < slope a b) : (frame t a).1 < (frame t b).1 := by
  have he := frame_x_diff t h.ne'
  have hz := mul_pos (sub_pos.mpr hs) (sub_pos.mpr h)
  linarith

end ConvexLean
