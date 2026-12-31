import ConvexLean.AreaSlabTriangulation
import ConvexLean.AreaPerturbation

/-! Nonintersecting vertical bands keep their order throughout their common interval. -/
namespace ConvexLean.AreaEnvelope

open scoped Classical

noncomputable section

structure SweepBand where
  left : ℝ
  right : ℝ
  lower : AffineLine
  upper : AffineLine
  width : left < right
  gap : ∀ x, left < x → x < right → lower.eval x < upper.eval x

def SweepBand.active (band : SweepBand) (x : ℝ) : Prop := band.left < x ∧ x < band.right

def SweepBand.openRegion (band : SweepBand) : Set Point :=
  {q | band.active q.1 ∧ band.lower.eval q.1 < q.2 ∧ q.2 < band.upper.eval q.1}

def SweepBand.closedRegion (band : SweepBand) : Set Point :=
  boundedBand band.left band.right band.lower band.upper

theorem SweepBand.open_in_closed (band : SweepBand) : band.openRegion ⊆ band.closedRegion := by
  rintro q ⟨⟨hl, hr⟩, hb, ht⟩
  exact ⟨hl.le, hr.le, hb.le, ht.le⟩

theorem SweepBand.isOpen (band : SweepBand) : IsOpen band.openRegion := by
  have hLine (l : AffineLine) : Continuous (fun q : Point => l.eval q.1) := by unfold AffineLine.eval; fun_prop
  exact ((isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)).inter
    ((isOpen_lt (hLine band.lower) continuous_snd).inter (isOpen_lt continuous_snd (hLine band.upper)))

theorem SweepBand.vertical_apart (a b : SweepBand) (hSep : Disjoint a.openRegion b.openRegion)
    {x : ℝ} (ha : a.active x) (hb : b.active x) : a.upper.eval x ≤ b.lower.eval x ∨ b.upper.eval x ≤ a.lower.eval x := by
  by_contra! h
  have haGap := a.gap x ha.1 ha.2
  have hbGap := b.gap x hb.1 hb.2
  let low := max (a.lower.eval x) (b.lower.eval x)
  let high := min (a.upper.eval x) (b.upper.eval x)
  have hGap : low < high := lt_min (max_lt_iff.mpr ⟨haGap, h.1⟩) (max_lt_iff.mpr ⟨h.2, hbGap⟩)
  let y := (low + high) / 2
  have hLow : low < y := by unfold y; linarith
  have hHigh : y < high := by unfold y; linarith
  exact Set.disjoint_left.mp hSep
    (show (x, y) ∈ a.openRegion from ⟨ha, (le_max_left _ _).trans_lt hLow, hHigh.trans_le (min_le_left _ _)⟩)
    (show (x, y) ∈ b.openRegion from ⟨hb, (le_max_right _ _).trans_lt hLow, hHigh.trans_le (min_le_right _ _)⟩)

theorem SweepBand.lower_ne (a b : SweepBand) (hSep : Disjoint a.openRegion b.openRegion) {x : ℝ}
    (ha : a.active x) (hb : b.active x) : a.lower.eval x ≠ b.lower.eval x := by
  intro he
  rcases a.vertical_apart b hSep ha hb with h | h
  · exact (a.gap x ha.1 ha.2).not_ge (h.trans_eq he.symm)
  · exact (b.gap x hb.1 hb.2).not_ge (h.trans_eq he)

theorem SweepBand.lower_order_fixed (a b : SweepBand) (hSep : Disjoint a.openRegion b.openRegion) {x y : ℝ}
    (hax : a.active x) (hbx : b.active x) (hay : a.active y) (hby : b.active y)
    (hxy : a.lower.eval x < b.lower.eval x) : a.lower.eval y < b.lower.eval y := by
  by_contra! hReversed
  have hStrict := lt_of_le_of_ne hReversed (b.lower_ne a hSep.symm hby hay)
  let dx := b.lower.eval x - a.lower.eval x
  let dy := a.lower.eval y - b.lower.eval y
  have hx : 0 < dx := sub_pos.mpr hxy
  have hy : 0 < dy := sub_pos.mpr hStrict
  have hDen := add_pos hx hy
  let s := dy / (dx + dy)
  let t := dx / (dx + dy)
  have hs : 0 ≤ s := (div_pos hy hDen).le
  have ht : 0 ≤ t := (div_pos hx hDen).le
  have hSum : s + t = 1 := by unfold s t; rw [← add_div, add_comm dy dx, div_self hDen.ne']
  let z := s * x + t * y
  have hSegment : z ∈ segment ℝ x y := ⟨s, t, hs, ht, hSum, rfl⟩
  have ha : a.active z := (convex_Ioo a.left a.right).segment_subset hax hay hSegment
  have hb : b.active z := (convex_Ioo b.left b.right).segment_subset hbx hby hSegment
  apply a.lower_ne b hSep ha hb
  have hAffine (l : AffineLine) : l.eval z = s * l.eval x + t * l.eval y := by
    unfold AffineLine.eval z
    linear_combination -l.intercept * hSum
  rw [hAffine, hAffine]
  have hBalance : s * dx = t * dy := by unfold s t; ring
  unfold dx dy at hBalance
  linear_combination -hBalance

theorem SweepBand.below_eventually (band : SweepBand) (q : Point) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t < δ →
      (band.lower.eval (drift q t).1 < (drift q t).2 ↔
        FirstPositive (q.2 - band.lower.eval q.1) (-band.lower.slope) 1) := by
  have hNonzero : (q.2 - band.lower.eval q.1) ≠ 0 ∨ (-band.lower.slope) ≠ 0 ∨ (1 : ℝ) ≠ 0 :=
    Or.inr (Or.inr one_ne_zero)
  obtain ⟨δ, hδ, hSpec⟩ := firstPositive_eventually_sign hNonzero
  refine ⟨δ, hδ, fun t ht hSmall => ?_⟩
  have hCalc : (drift q t).2 - band.lower.eval (drift q t).1 =
      q.2 - band.lower.eval q.1 + (-band.lower.slope) * t + 1 * t ^ 2 := by
    unfold drift AffineLine.eval
    simp only
    ring
  rw [← sub_pos, hCalc]
  exact hSpec t ht hSmall

end
end ConvexLean.AreaEnvelope
