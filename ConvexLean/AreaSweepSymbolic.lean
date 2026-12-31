import ConvexLean.AreaSweepLookup

/-! Read the snapshot to the right of the query and return a closed band containing it. -/
namespace ConvexLean.AreaEnvelope

open BalancedStatus (Balanced)
open MeetingTree (Tree)
open scoped Classical

noncomputable section

private theorem belowQuery_common {n : ℕ} (bands : Fin n → SweepBand) (vertices : List (Fin n)) (q : Point) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t < δ → ∀ v ∈ vertices,
      belowQuery q (bands v) = true ↔ (bands v).lower.eval (drift q t).1 < (drift q t).2 := by
  induction vertices with
  | nil => exact ⟨1, zero_lt_one, by simp⟩
  | cons v rest ih =>
    obtain ⟨d, hd, hHead⟩ := (bands v).below_eventually q
    obtain ⟨e, he, hRest⟩ := ih
    refine ⟨min d e, lt_min hd he, ?_⟩
    intro t ht hSmall w hw
    rcases List.mem_cons.mp hw with rfl | hMem
    · simpa only [belowQuery, decide_eq_true_eq] using (hHead t ht (hSmall.trans_le (min_le_left d e))).symm
    · exact hRest t ht (hSmall.trans_le (min_le_right d e)) w hMem

theorem SweepBand.isClosed (band : SweepBand) : IsClosed band.closedRegion := by
  have hLine (l : AffineLine) : Continuous (fun q : Point => l.eval q.1) := by unfold AffineLine.eval; fun_prop
  have he : band.closedRegion = ({q : Point | band.left ≤ q.1} ∩ {q : Point | q.1 ≤ band.right}) ∩
      ({q : Point | band.lower.eval q.1 ≤ q.2} ∩ {q : Point | q.2 ≤ band.upper.eval q.1}) := by
    ext q
    simp only [SweepBand.closedRegion, boundedBand, Set.mem_setOf_eq, Set.mem_inter_iff]
    tauto
  rw [he]
  exact ((isClosed_le continuous_const continuous_fst).inter (isClosed_le continuous_fst continuous_const)).inter
    ((isClosed_le (hLine band.lower) continuous_snd).inter (isClosed_le continuous_snd (hLine band.upper)))

private theorem eventually_in_band_at_zero {band : SweepBand} {q : Point} {δ : ℝ} (hd : 0 < δ)
    (h : ∀ t, 0 < t → t < δ → drift q t ∈ band.openRegion) : q ∈ band.closedRegion := by
  by_contra hOut
  let step := fun t : ℝ => drift q t
  have hCont : Continuous step := by unfold step drift; fun_prop
  have hIsOpen : IsOpen (step ⁻¹' band.closedRegionᶜ) := band.isClosed.isOpen_compl.preimage hCont
  have h0 : (0 : ℝ) ∈ step ⁻¹' band.closedRegionᶜ := by simpa [step, drift] using hOut
  have hNear : IsOpen ((step ⁻¹' band.closedRegionᶜ) ∩ Set.Iio δ) := hIsOpen.inter isOpen_Iio
  have hLim : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by
    rw [closure_Ioi]
    exact Set.mem_Ici.mpr (le_rfl : (0 : ℝ) ≤ 0)
  obtain ⟨t, ht, hPos⟩ := mem_closure_iff_nhds.mp hLim _ (hNear.mem_nhds ⟨h0, hd⟩)
  exact ht.1 (band.open_in_closed (h t hPos ht.2))

theorem locateSweepBand_symbolic {n : ℕ} {P : Input n} (bands : Fin n → SweepBand) (tree : Tree n) (q : Point)
    (h : Balanced P tree) (hSep : ∀ u v, u ≠ v → Disjoint (bands u).openRegion (bands v).openRegion)
    {l r x : ℝ} (hx : l < x ∧ x < r) (hq : l ≤ q.1 ∧ q.1 < r)
    (hOrder : SweepOrder bands x tree)
    (hActive : ∀ v ∈ tree.lines, ∀ z, l < z → z < r → (bands v).active z)
    (hWitness : ∃ winner ∈ tree.lines, ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t < δ → drift q t ∈ (bands winner).openRegion) :
    ∃ winner, (locateSweepBand bands tree q).out = some winner ∧ q ∈ (bands winner).closedRegion := by
  obtain ⟨winner, hw, δ, hδ, hWin⟩ := hWitness
  obtain ⟨d, hd, hBelow⟩ := belowQuery_common bands tree.lines q
  let ε := min d (min δ (r - q.1))
  have hε : 0 < ε := lt_min hd (lt_min hδ (sub_pos.mpr hq.2))
  let t := ε / 2
  have ht : 0 < t := half_pos hε
  have hSmall : t < ε := half_lt_self hε
  have hCompare : t < d := hSmall.trans_le (min_le_left d _)
  have hWitnessNear : t < δ := hSmall.trans_le ((min_le_right d _).trans (min_le_left δ _))
  have hWidth : t < r - q.1 := hSmall.trans_le ((min_le_right d _).trans (min_le_right δ _))
  let point := drift q t
  have hp : l < point.1 ∧ point.1 < r := by change l < q.1 + t ∧ q.1 + t < r; constructor <;> linarith [hq.1, ht, hWidth]
  have hActual := hOrder.move hSep (fun _ hv => hActive _ hv x hx.1 hx.2)
    (fun _ hv => hActive _ hv point.1 hp.1 hp.2)
  refine ⟨winner, locateSweepBand_at bands tree q point h hSep hActual (fun v hv => hActive v hv point.1 hp.1 hp.2)
    (hBelow t ht hCompare) hw (hWin t ht hWitnessNear), eventually_in_band_at_zero hδ hWin⟩

end
end ConvexLean.AreaEnvelope
