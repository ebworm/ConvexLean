import ConvexLean.AreaUpperContactDrift

/-! The upper incident edges determine a strict optimizer's whole cell.
The area backend only needs the upper subdivision and can omit lower hull
incidences for support queries. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped Classical

theorem upperNeighbors_suffice (S neighbors : Finset Lift) (u : Lift) (base query : Point)
    (hBase : ∀ v ∈ S, v ≠ u → value base v < value base u)
    (hTurn : ∀ a ∈ S, ∀ b ∈ S, a ≠ u → b ≠ u → a ≠ b → orient u.1 a.1 b.1 ≠ 0)
    (hSubset : ∀ v ∈ neighbors, v ∈ S ∧ v ≠ u)
    (hComplete : ∀ v ∈ S, v ≠ u → UpperHullEdge (S : Set Lift) u v → v ∈ neighbors)
    (hLocal : ∀ v ∈ neighbors, value query v ≤ value query u) : ∀ v ∈ S, value query v ≤ value query u := by
  by_contra! hOutside
  obtain ⟨w, hw, hWrong⟩ := hOutside
  have hwNe : w ≠ u := fun he => (lt_irrefl _) (he ▸ hWrong)
  let g0 := value base w - value base u
  let g1 := value query w - value query u
  have hNeg : g0 < 0 := sub_neg.mpr (hBase w hw hwNe)
  have hPos : 0 < g1 := sub_pos.mpr hWrong
  have hDen : 0 < g1 - g0 := sub_pos.mpr (hNeg.trans hPos)
  let start := -g0 / (g1 - g0)
  have hStartPos : 0 < start := div_pos (neg_pos.mpr hNeg) hDen
  have hStartLt : start < 1 := (div_lt_one hDen).mpr (by linarith)
  have hStartEq : start * (g1 - g0) = -g0 := div_mul_cancel₀ _ hDen.ne'
  let s := (1 + start) / 2
  have hs : 0 < s := by dsimp [s]; linarith
  have hEarlier : start < s := by dsimp [s]; linarith
  have hSOne : s < 1 := by dsimp [s]; linarith
  let close : Point := ((1 - s) * base.1 + s * query.1, (1 - s) * base.2 + s * query.2)
  have hMix (v : Lift) : value close v - value close u =
      (1 - s) * (value base v - value base u) + s * (value query v - value query u) := by
    unfold close value
    dsimp only
    ring
  have hAtW : value close u < value close w := by
    have hRise := mul_lt_mul_of_pos_right hEarlier hDen
    rw [hStartEq] at hRise
    apply sub_pos.mp
    rw [hMix]
    change 0 < (1 - s) * g0 + s * g1
    nlinarith only [hRise]
  have hAtN (v : Lift) (hv : v ∈ neighbors) : value close v < value close u := by
    apply sub_neg.mp
    rw [hMix]
    obtain ⟨hvS, hvNe⟩ := hSubset v hv
    exact add_neg_of_neg_of_nonpos
      (mul_neg_of_pos_of_neg (sub_pos.mpr hSOne) (sub_neg.mpr (hBase v hvS hvNe)))
      (mul_nonpos_of_nonneg_of_nonpos hs.le (sub_nonpos.mpr (hLocal v hv)))
  obtain ⟨δN, hδN, hNB⟩ := finitePositiveNeighborhood neighbors (fun v t => value (drift close t) v < value (drift close t) u)
    (fun v hv => betterSymbolically_eventually close (Or.inl (sub_pos.mpr (hAtN v hv))))
  obtain ⟨δW, hδW, hWB⟩ := betterSymbolically_eventually close (u := u) (v := w) (Or.inl (sub_pos.mpr hAtW))
  obtain ⟨δG, hδG, hGB⟩ := genericContact_of_small_drift S u base close hBase hTurn
  let δ := min δN (min δW δG)
  let t := δ / 2
  have hδ : 0 < δ := lt_min hδN (lt_min hδW hδG)
  have ht : 0 < t := half_pos hδ
  have hNear : t < δ := half_lt_self hδ
  have hNearN : t < δN := hNear.trans_le (min_le_left _ _)
  have hNearRest : t < min δW δG := hNear.trans_le (min_le_right _ _)
  let target := drift close t
  have hGeneric := hGB t ht (hNearRest.trans_le (min_le_right _ _))
  obtain ⟨v, hv, hEdge, hFails⟩ := genericSegment_upperNeighbor S u base target hBase hGeneric
    ⟨w, hw, hWB t ht (hNearRest.trans_le (min_le_left _ _))⟩
  have hvNe : v ≠ u := fun he => (lt_irrefl _) (he ▸ hFails)
  exact hFails.not_ge (hNB t ht hNearN v (hComplete v hv hvNe hEdge)).le

theorem cell_given_upper_neighbors (R : Set Point) (S neighbors : Finset Lift) (u : Lift) (base : Point)
    (hBase : ∀ v ∈ S, v ≠ u → value base v < value base u)
    (hTurn : ∀ a ∈ S, ∀ b ∈ S, a ≠ u → b ≠ u → a ≠ b → orient u.1 a.1 b.1 ≠ 0)
    (hSubset : ∀ v ∈ neighbors, v ∈ S ∧ v ≠ u)
    (hComplete : ∀ v ∈ S, v ≠ u → UpperHullEdge (S : Set Lift) u v → v ∈ neighbors) :
    Cell R (S : Set Lift) u = {q | q ∈ R ∧ ∀ v ∈ neighbors, value q v ≤ value q u} := by
  ext q
  constructor
  · exact fun h => ⟨h.1, fun v hv => h.2 v (hSubset v hv).1⟩
  · exact fun h => ⟨h.1, upperNeighbors_suffice S neighbors u base q hBase hTurn hSubset hComplete h.2⟩

end ConvexLean.AreaEnvelope
