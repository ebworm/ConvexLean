import ConvexLean.RaySearch
import Mathlib.Data.Fintype.Basic

/-! A higher terrain vertex blocks the chord to any later lower vertex. -/

namespace ConvexLean.RaySearch

variable {V : Type*} [LinearOrder V]

theorem Terrain.higher_blocks_lower (T : Terrain V) {p q r : V} (hpq : p < q) (hqr : q < r)
    (hq : (T.pt p).2 < (T.pt q).2) (hr : (T.pt r).2 < (T.pt p).2) : ¬ T.Visible p r := by
  intro h
  have hChord := (T.visible_iff_chord.mp h).2 q hpq hqr
  have hSlope : slope (T.pt p) (T.pt r) < 0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr hr) (sub_pos.mpr (T.x_strict (hpq.trans hqr)))
  unfold height at hChord
  have hm := mul_nonpos_of_nonpos_of_nonneg hSlope.le (sub_nonneg.mpr (T.x_strict hpq).le)
  linarith

open Classical in
noncomputable def Terrain.firstHigher [Fintype V] (T : Terrain V) (p : V) : WithTop V :=
  ((Finset.univ : Finset V).filter fun q => p < q ∧ (T.pt p).2 < (T.pt q).2).min

theorem Terrain.lower_visible_iff_before_higher [Fintype V] (T : Terrain V)
    (hy : Function.Injective fun v => (T.pt v).2) {p r : V} (hv : T.Visible p r) :
    (T.pt r).2 < (T.pt p).2 ↔ (r : WithTop V) < T.firstHigher p := by
  classical
  constructor
  · intro hLow
    by_contra! h
    have hn : T.firstHigher p ≠ ⊤ := fun he => WithTop.not_top_le_coe r (he ▸ h)
    obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.mp hn
    have hKey := Finset.mem_filter.mp (Finset.mem_of_min hq.symm)
    have hqr : q ≤ r := WithTop.coe_le_coe.mp (hq ▸ h)
    rcases hqr.eq_or_lt with rfl | hqr
    · exact hLow.not_ge hKey.2.2.le
    · exact T.higher_blocks_lower hKey.2.1 hqr hKey.2.2 hLow hv
  · intro h
    rcases lt_trichotomy (T.pt r).2 (T.pt p).2 with hLow | he | hHigh
    · exact hLow
    · exact (hv.1.ne (hy he).symm).elim
    · have hMember : r ∈ (Finset.univ : Finset V).filter (fun q => p < q ∧ (T.pt p).2 < (T.pt q).2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.1, hHigh⟩
      exact (h.not_ge (Finset.min_le hMember)).elim

end ConvexLean.RaySearch
