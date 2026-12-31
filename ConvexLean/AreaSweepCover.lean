import ConvexLean.AreaSweepSymbolic

/-! The symbolic ray meets the interior of one band covering an interior query. -/
namespace ConvexLean.AreaEnvelope

open AreaPointLocation (positiveSign line_eventually)

private def SweepBand.symbolic (band : SweepBand) (q : Point) : Prop :=
  positiveSign (band.left, 1) (band.left, 0) q ∧ positiveSign (band.right, 0) (band.right, 1) q ∧
    positiveSign (0, band.lower.eval 0) (1, band.lower.eval 1) q ∧
      positiveSign (1, band.upper.eval 1) (0, band.upper.eval 0) q

private theorem SweepBand.eventually (band : SweepBand) (q : Point) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t < δ →
      ((drift q t ∈ band.closedRegion) ↔ drift q t ∈ band.openRegion) ∧
        ((drift q t ∈ band.openRegion) ↔ band.symbolic q) := by
  have hl : ((band.left, 1) : Point) ≠ (band.left, 0) := by intro h; exact one_ne_zero (congrArg Prod.snd h)
  have hr : ((band.right, 0) : Point) ≠ (band.right, 1) := by intro h; exact zero_ne_one (congrArg Prod.snd h)
  have hb : ((0, band.lower.eval 0) : Point) ≠ (1, band.lower.eval 1) := by intro h; exact zero_ne_one (congrArg Prod.fst h)
  have hu : ((1, band.upper.eval 1) : Point) ≠ (0, band.upper.eval 0) := by intro h; exact one_ne_zero (congrArg Prod.fst h)
  obtain ⟨dl, hdl, hL⟩ := line_eventually _ _ q hl
  obtain ⟨dr, hdr, hR⟩ := line_eventually _ _ q hr
  obtain ⟨db, hdb, hB⟩ := line_eventually _ _ q hb
  obtain ⟨du, hdu, hU⟩ := line_eventually _ _ q hu
  refine ⟨min (min dl dr) (min db du), lt_min (lt_min hdl hdr) (lt_min hdb hdu), fun t ht hSmall => ?_⟩
  have hLt := hSmall.trans_le (min_le_left (min dl dr) (min db du))
  have hRt := hSmall.trans_le (min_le_right (min dl dr) (min db du))
  obtain ⟨hL, hnL⟩ := hL t ht (hLt.trans_le (min_le_left dl dr))
  obtain ⟨hR, hnR⟩ := hR t ht (hLt.trans_le (min_le_right dl dr))
  obtain ⟨hB, hnB⟩ := hB t ht (hRt.trans_le (min_le_left db du))
  obtain ⟨hU, hnU⟩ := hU t ht (hRt.trans_le (min_le_right db du))
  let p := drift q t
  have eL : orient (band.left, 1) (band.left, 0) p = p.1 - band.left := by unfold orient; dsimp only; ring
  have eR : orient (band.right, 0) (band.right, 1) p = band.right - p.1 := by unfold orient; dsimp only; ring
  have eB : orient (0, band.lower.eval 0) (1, band.lower.eval 1) p = p.2 - band.lower.eval p.1 := by
    unfold orient AffineLine.eval
    dsimp only
    ring
  have eU : orient (1, band.upper.eval 1) (0, band.upper.eval 0) p = band.upper.eval p.1 - p.2 := by
    unfold orient AffineLine.eval
    dsimp only
    ring
  change orient (band.left, 1) (band.left, 0) p ≠ 0 at hnL
  change orient (band.right, 0) (band.right, 1) p ≠ 0 at hnR
  change orient (0, band.lower.eval 0) (1, band.lower.eval 1) p ≠ 0 at hnB
  change orient (1, band.upper.eval 1) (0, band.upper.eval 0) p ≠ 0 at hnU
  rw [eL] at hnL
  rw [eR] at hnR
  rw [eB] at hnB
  rw [eU] at hnU
  refine ⟨?_, ?_⟩
  · change band.left ≤ p.1 ∧ p.1 ≤ band.right ∧ band.lower.eval p.1 ≤ p.2 ∧ p.2 ≤ band.upper.eval p.1 ↔ _
    constructor
    · rintro ⟨hl, hr, hb, hu⟩
      exact ⟨⟨lt_of_le_of_ne hl (Ne.symm (sub_ne_zero.mp hnL)), lt_of_le_of_ne hr (Ne.symm (sub_ne_zero.mp hnR))⟩,
        lt_of_le_of_ne hb (Ne.symm (sub_ne_zero.mp hnB)), lt_of_le_of_ne hu (Ne.symm (sub_ne_zero.mp hnU))⟩
    · exact fun hp => ⟨hp.1.1.le, hp.1.2.le, hp.2.1.le, hp.2.2.le⟩
  · change (band.left < p.1 ∧ p.1 < band.right) ∧ band.lower.eval p.1 < p.2 ∧ p.2 < band.upper.eval p.1 ↔ _
    unfold SweepBand.symbolic
    change (0 < orient (band.left, 1) (band.left, 0) p ↔ _) at hL
    change (0 < orient (band.right, 0) (band.right, 1) p ↔ _) at hR
    change (0 < orient (0, band.lower.eval 0) (1, band.lower.eval 1) p ↔ _) at hB
    change (0 < orient (1, band.upper.eval 1) (0, band.upper.eval 0) p ↔ _) at hU
    rw [eL, sub_pos] at hL
    rw [eR, sub_pos] at hR
    rw [eB, sub_pos] at hB
    rw [eU, sub_pos] at hU
    rw [hL, hR, hB, hU]
    tauto

private theorem covered_bands_eventually {n : ℕ} (bands : Fin n → SweepBand) (vs : List (Fin n)) (q : Point) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ vs, ∀ t, 0 < t → t < δ →
      (drift q t ∈ (bands i).closedRegion ↔ drift q t ∈ (bands i).openRegion) ∧
        (drift q t ∈ (bands i).openRegion ↔ (bands i).symbolic q) := by
  induction vs with
  | nil => exact ⟨1, zero_lt_one, by simp⟩
  | cons v vs ih =>
    obtain ⟨a, ha, hA⟩ := (bands v).eventually q
    obtain ⟨b, hb, hB⟩ := ih
    refine ⟨min a b, lt_min ha hb, ?_⟩
    intro i hi t ht hSmall
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hA t ht (hSmall.trans_le (min_le_left a b))
    · exact hB i hi t ht (hSmall.trans_le (min_le_right a b))

theorem sweepBand_symbolic_exists {n : ℕ} (bands : Fin n → SweepBand) (region : Set Point) {q : Point}
    (hq : q ∈ interior region) (hCover : ∀ p ∈ interior region, ∃ i, p ∈ (bands i).closedRegion) :
    ∃ i, ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t < δ → drift q t ∈ (bands i).openRegion := by
  let step := fun t : ℝ => drift q t
  have hCont : Continuous step := by unfold step drift; fun_prop
  have hOpen : IsOpen (step ⁻¹' interior region) := isOpen_interior.preimage hCont
  have hZero : (0 : ℝ) ∈ step ⁻¹' interior region := by simpa [step, drift] using hq
  obtain ⟨ε, hε, hNear⟩ := Metric.isOpen_iff.mp hOpen 0 hZero
  obtain ⟨δ, hδ, hBands⟩ := covered_bands_eventually bands (List.finRange n) q
  let t := min ε δ / 2
  have ht : 0 < t := half_pos (lt_min hε hδ)
  have hSmall : t < min ε δ := half_lt_self (lt_min hε hδ)
  have htε := hSmall.trans_le (min_le_left ε δ)
  have htδ := hSmall.trans_le (min_le_right ε δ)
  have hBall : t ∈ Metric.ball (0 : ℝ) ε := by simpa [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos ht] using htε
  obtain ⟨i, hi⟩ := hCover (step t) (hNear hBall)
  obtain ⟨hIn, hSym⟩ := hBands i (List.mem_finRange _) t ht htδ
  exact ⟨i, δ, hδ, fun s hs hsδ => (hBands i (List.mem_finRange _) s hs hsδ).2.mpr (hSym.mp (hIn.mp hi))⟩

end ConvexLean.AreaEnvelope
