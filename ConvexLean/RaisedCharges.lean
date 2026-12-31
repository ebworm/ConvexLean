import ConvexLean.RaisedParabola
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.Floor.Ring

/-! Charging failed records to earlier perturbations in the raised terrain. -/

namespace ConvexLean.DyadicWitnesses

open scoped BigOperators

noncomputable section

def notRecords (k cap : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 cap).filter fun d => ¬ IsRecord k d

private theorem correction_nonneg (d : ℕ) : 0 ≤ correction d := by
  unfold correction raise
  positivity

theorem nonrecord_count (k cap : ℕ) :
    ((notRecords k cap).card : ℝ) ≤ ∑ d ∈ Finset.Icc 1 cap, correction d := by
  classical
  let charges := (Finset.Icc 1 cap).sigma (fun u => Finset.Icc 1 ⌊correction u⌋₊)
  have hCharge (d : {d // d ∈ notRecords k cap}) :
      ∃ u ∈ Finset.Icc 1 cap, u < d.val ∧ 1 ≤ d.val - u ∧ d.val - u ≤ ⌊correction u⌋₊ := by
    have hD := d.property
    change d.val ∈ (Finset.Icc 1 cap).filter (fun z => ¬ IsRecord k z) at hD
    obtain ⟨hRange, hNR⟩ := Finset.mem_filter.mp hD
    have hCap := (Finset.mem_Icc.mp hRange).2
    unfold IsRecord at hNR
    push_neg at hNR
    obtain ⟨u, hu, hlt, hScore⟩ := hNR
    have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
    have hltR : (u : ℝ) < (d.val : ℝ) := by exact_mod_cast hlt
    have hBound := nonrecord_charge (2 ^ k) huR hltR (correction_nonneg d.val) hScore
    have hCast : ((d.val - u : ℕ) : ℝ) ≤ correction u := by simpa [Nat.cast_sub hlt.le] using hBound
    exact ⟨u, Finset.mem_Icc.mpr ⟨hu, hlt.le.trans hCap⟩, hlt, by omega, Nat.le_floor hCast⟩
  let key (d : {d // d ∈ notRecords k cap}) := (hCharge d).choose
  let whereTo (d : {d // d ∈ notRecords k cap}) : {p // p ∈ charges} := by
    have h := (hCharge d).choose_spec
    exact ⟨⟨key d, d.val - key d⟩, Finset.mem_sigma.mpr ⟨h.1, Finset.mem_Icc.mpr ⟨h.2.2.1, h.2.2.2⟩⟩⟩
  have hinj : Function.Injective whereTo := by
    intro a b hab
    have h1 : key a = key b := congrArg (fun p => p.val.1) hab
    have h2 : a.val - key a = b.val - key b := congrArg (fun p => p.val.2) hab
    have ha : key a < a.val := (hCharge a).choose_spec.2.1
    have hb : key b < b.val := (hCharge b).choose_spec.2.1
    exact Subtype.ext (by omega)
  have hCard : (notRecords k cap).card ≤ charges.card := by
    simpa using Fintype.card_le_of_injective whereTo hinj
  calc
    _ ≤ (charges.card : ℝ) := by exact_mod_cast hCard
    _ = ∑ u ∈ Finset.Icc 1 cap, (⌊correction u⌋₊ : ℝ) := by
      rw [show charges.card = ∑ u ∈ Finset.Icc 1 cap, ⌊correction u⌋₊ from by
        simp [charges, Finset.card_sigma]]
      push_cast
      rfl
    _ ≤ _ := Finset.sum_le_sum fun d _ => Nat.floor_le (correction_nonneg d)

def largeCorrections (cap : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 cap).filter fun d => 1 < correction d

theorem large_correction_count (cap : ℕ) :
    ((largeCorrections cap).card : ℝ) ≤ ∑ d ∈ Finset.Icc 1 cap, correction d := by
  classical
  have hSub : largeCorrections cap ⊆ Finset.Icc 1 cap := Finset.filter_subset _ _
  calc
    _ = ∑ _ ∈ largeCorrections cap, (1 : ℝ) := by simp
    _ ≤ ∑ d ∈ largeCorrections cap, correction d := by
      apply Finset.sum_le_sum
      intro d hd
      exact (Finset.mem_filter.mp hd).2.le
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hSub (fun d _ _ => correction_nonneg d)

theorem unusable_count (k cap : ℕ) :
    ((notRecords k cap ∪ largeCorrections cap).card : ℝ) ≤
      2 * ∑ d ∈ Finset.Icc 1 cap, correction d := by
  have hu := Finset.card_union_le (s := notRecords k cap) (t := largeCorrections cap)
  have hR : ((notRecords k cap ∪ largeCorrections cap).card : ℝ) ≤
      (notRecords k cap).card + (largeCorrections cap).card := by exact_mod_cast hu
  linarith only [hR, nonrecord_count k cap, large_correction_count cap]

end
end ConvexLean.DyadicWitnesses
