import ConvexLean.RaisedFamily
import Mathlib.Data.Fintype.BigOperators

/-! Centers and witness cardinalities in a finite dyadic terrain. -/

namespace ConvexLean.DyadicWitnesses

open scoped BigOperators

noncomputable section

abbrev CenterScale (H : ℕ) := Fin (H - 6)
abbrev CenterSlot (H : ℕ) (k : CenterScale H) := Fin (2 ^ (H - (k.val + 7)))

def center {H : ℕ} (k : CenterScale H) (s : CenterSlot H k) : ℕ :=
  (2 * s.val + 1) * 2 ^ (k.val + 6)

theorem center_factorization {H : ℕ} (k : CenterScale H) (s : CenterSlot H k) :
    (center k s).factorization 2 = k.val + 6 := by
  have hOdd : (2 * s.val + 1).factorization 2 = 0 := by
    have hNZ : 2 * s.val + 1 ≠ 0 := by omega
    have hNot : ¬ 2 ∣ 2 * s.val + 1 := by
      rw [Nat.dvd_iff_mod_eq_zero]
      omega
    have h := Nat.prime_two.dvd_iff_one_le_factorization hNZ
    exact Nat.eq_zero_of_not_pos (hNot ∘ h.mpr)
  unfold center
  rw [Nat.factorization_mul (by omega) (pow_ne_zero _ (by decide)), Finsupp.add_apply,
    hOdd, Nat.factorization_pow_self Nat.prime_two, zero_add]

theorem center_room {H : ℕ} (k : CenterScale H) (s : CenterSlot H k) :
    2 ^ (k.val + 6) ≤ center k s ∧ center k s + 2 ^ (k.val + 6) ≤ 2 ^ H := by
  have hK : k.val + 7 ≤ H := by have := k.isLt; omega
  refine ⟨?_, ?_⟩
  · unfold center
    exact Nat.le_mul_of_pos_left _ (by omega)
  · calc
      _ = (s.val + 1) * 2 ^ (k.val + 7) := by
        unfold center
        rw [show (2 : ℕ) ^ (k.val + 7) = 2 ^ (k.val + 6) * 2 from Nat.pow_succ _ _]
        ring
      _ ≤ 2 ^ (H - (k.val + 7)) * 2 ^ (k.val + 7) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt s.isLt)
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel hK]

def finiteTerrain (H : ℕ) : RaySearch.Terrain (Fin (2 ^ H)) := ⟨fun v => raisedPoint v.val, by
  intro a b hab
  exact raisedTerrain.x_strict (show a.val < b.val from hab)⟩

theorem finite_visible {H : ℕ} {a b : Fin (2 ^ H)} :
    (finiteTerrain H).Visible a b ↔ raisedTerrain.Visible a.val b.val := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro w ha hb
    exact h.2 ⟨w, hb.trans b.isLt⟩ ha hb
  · intro h
    exact ⟨h.1, fun w ha hb => h.2 w.val ha hb⟩

abbrev Witness (H : ℕ) :=
  Σ k : CenterScale H, CenterSlot H k × {j : Choice k.val // j ∈ accepted k.val}

theorem witness_card (H : ℕ) :
    ((H - 6 : ℕ) : ℝ) * ((2 : ℝ) ^ (H - 7) / 20) ≤ (Fintype.card (Witness H) : ℝ) := by
  have hCard : Fintype.card (Witness H) =
      ∑ k : CenterScale H, 2 ^ (H - (k.val + 7)) * (accepted k.val).card := by
    simp [Witness, CenterSlot]
  rw [hCard]
  push_cast
  calc
    _ = ∑ _k : CenterScale H, (2 : ℝ) ^ (H - 7) / 20 := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k _
      have hk : H - (k.val + 7) + k.val = H - 7 := by have := k.isLt; omega
      calc
        _ = (2 : ℝ) ^ (H - (k.val + 7)) * ((2 : ℝ) ^ k.val / 20) := by rw [← mul_div_assoc, ← pow_add, hk]
        _ ≤ _ := mul_le_mul_of_nonneg_left (accepted_card k.val) (by positivity)

end
end ConvexLean.DyadicWitnesses
