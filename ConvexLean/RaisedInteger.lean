import ConvexLean.RaisedTerrainLower

/-! The explicit cubic perturbation and integral heights of Appendix A.1. -/

namespace ConvexLean.DyadicWitnesses

noncomputable section

def heightDenominator (n : ℕ) : ℝ := 16384 * (n : ℝ) ^ 4

def cubicPoint (n i : ℕ) : Point := (i, (raisedPoint i).2 + (i : ℝ) ^ 3 / heightDenominator n)

def integralHeight (n i : ℕ) : ℕ := 4 * n ^ 4 * (4096 * i ^ 2 + powerPart i ^ 2) + i ^ 3

def integerTerrain (n : ℕ) : RaySearch.Terrain (Fin n) :=
  ⟨fun i => (i.val, integralHeight n i.val), fun {a b} h => by
    change (a.val : ℝ) < b.val
    exact_mod_cast (show a.val < b.val from h)⟩

def numerator (a b c : ℕ) : ℤ :=
  let y (i : ℕ) : ℤ := 4096 * (i : ℤ) ^ 2 + (powerPart i : ℤ) ^ 2
  ((b : ℤ) - (a : ℤ)) * (y c - y a) - ((c : ℤ) - (a : ℤ)) * (y b - y a)

theorem old_determinant (a b c : ℕ) :
    4096 * orient (raisedPoint a) (raisedPoint b) (raisedPoint c) = (numerator a b c : ℤ) := by
  unfold orient raisedPoint raise numerator
  push_cast
  ring

def cubicError (n a b c : ℕ) : ℝ :=
  ((b : ℝ) - a) * ((c : ℝ) - b) * ((c : ℝ) - a) * ((a : ℝ) + b + c) / heightDenominator n

theorem cubic_determinant (n a b c : ℕ) :
    orient (cubicPoint n a) (cubicPoint n b) (cubicPoint n c) =
      orient (raisedPoint a) (raisedPoint b) (raisedPoint c) + cubicError n a b c := by
  unfold orient cubicPoint raisedPoint cubicError
  ring

theorem integral_determinant {n : ℕ} (hn : 0 < n) (a b c : Fin n) :
    orient ((integerTerrain n).pt a) ((integerTerrain n).pt b) ((integerTerrain n).pt c) =
      heightDenominator n * orient (cubicPoint n a.val) (cubicPoint n b.val) (cubicPoint n c.val) := by
  have hPos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hY (i : ℕ) : (integralHeight n i : ℝ) = heightDenominator n * (cubicPoint n i).2 := by
    simp only [integralHeight, cubicPoint, raisedPoint, raise, heightDenominator, Prod.snd]
    push_cast
    field_simp [hPos.ne']
    ring
  change orient (a.val, integralHeight n a.val) (b.val, integralHeight n b.val) (c.val, integralHeight n c.val) = _
  rw [hY a.val, hY b.val, hY c.val]
  simp only [orient, cubicPoint, Prod.fst, Prod.snd]
  ring

theorem cubicError_abs {n a b c : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) :
    |cubicError n a b c| < 1 / 4096 := by
  have hA : (a : ℝ) < n := by exact_mod_cast ha
  have hB : (b : ℝ) < n := by exact_mod_cast hb
  have hC : (c : ℝ) < n := by exact_mod_cast hc
  have hPos : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt ha)
  have ha₀ : (0 : ℝ) ≤ a := by positivity
  have hb₀ : (0 : ℝ) ≤ b := by positivity
  have hc₀ : (0 : ℝ) ≤ c := by positivity
  have hAB : |(b : ℝ) - a| ≤ n := abs_le.mpr ⟨by linarith, by linarith⟩
  have hBC : |(c : ℝ) - b| ≤ n := abs_le.mpr ⟨by linarith, by linarith⟩
  have hAC : |(c : ℝ) - a| ≤ n := abs_le.mpr ⟨by linarith, by linarith⟩
  have hSum : |(a : ℝ) + b + c| ≤ 3 * (n : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
  have hDen : 0 < heightDenominator n := by unfold heightDenominator; positivity
  unfold cubicError
  rw [abs_div, abs_of_pos hDen, div_lt_iff₀ hDen]
  simp only [abs_mul]
  have hProduct := mul_le_mul (mul_le_mul (mul_le_mul hAB hBC (abs_nonneg _) hPos.le) hAC (abs_nonneg _)
    (mul_nonneg hPos.le hPos.le)) hSum (abs_nonneg _) (by positivity)
  apply hProduct.trans_lt
  unfold heightDenominator
  nlinarith only [show 0 < (n : ℝ) ^ 4 by positivity]

theorem cubicError_ne_zero {n a b c : ℕ} (ha : a < n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    cubicError n a b c ≠ 0 := by
  have hPos : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt ha)
  have hSum : 0 < (a : ℝ) + b + c := by exact_mod_cast (show 0 < a + b + c by omega)
  unfold cubicError heightDenominator
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (sub_ne_zero.mpr (by exact_mod_cast hab.symm)) (sub_ne_zero.mpr (by exact_mod_cast hbc.symm)))
    (sub_ne_zero.mpr (by exact_mod_cast hac.symm))) hSum.ne') (by positivity)

theorem cubic_preserves_signs {n a b c : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) :
    let o := orient (raisedPoint a) (raisedPoint b) (raisedPoint c)
    let p := orient (cubicPoint n a) (cubicPoint n b) (cubicPoint n c)
    (0 < o → 0 < p) ∧ (o < 0 → p < 0) := by
  dsimp only
  have hOld := old_determinant a b c
  have hErr := abs_lt.mp (cubicError_abs ha hb hc)
  rw [cubic_determinant]
  constructor
  · intro hp
    have hInt : (0 : ℤ) < numerator a b c := by exact_mod_cast (show 0 < (numerator a b c : ℝ) by linarith)
    have hOne : (1 : ℝ) ≤ numerator a b c := by exact_mod_cast (show (1 : ℤ) ≤ numerator a b c by omega)
    linarith [hErr.1]
  · intro hp
    have hInt : numerator a b c < (0 : ℤ) := by exact_mod_cast (show (numerator a b c : ℝ) < 0 by linarith)
    have hOne : (numerator a b c : ℝ) ≤ -1 := by exact_mod_cast (show numerator a b c ≤ (-1 : ℤ) by omega)
    linarith [hErr.2]

theorem integerTerrain_signs {n : ℕ} (a b c : Fin n) :
    let o := orient (raisedPoint a.val) (raisedPoint b.val) (raisedPoint c.val)
    let p := orient ((integerTerrain n).pt a) ((integerTerrain n).pt b) ((integerTerrain n).pt c)
    (0 < o → 0 < p) ∧ (o < 0 → p < 0) := by
  dsimp only
  have hn : 0 < n := Nat.zero_lt_of_lt a.isLt
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hDen : 0 < heightDenominator n := by unfold heightDenominator; positivity
  have h := cubic_preserves_signs a.isLt b.isLt c.isLt
  rw [integral_determinant hn]
  exact ⟨fun hp => mul_pos hDen (h.1 hp), fun hp => mul_neg_of_pos_of_neg hDen (h.2 hp)⟩

def integerInput (n : ℕ) : Input n :=
  ⟨(integerTerrain n).pt, fun _ _ h => (integerTerrain n).x_strict.injective (congrArg Prod.fst h)⟩

theorem integerInput_generalPosition (n : ℕ) : Projection.GeneralPosition (integerInput n) := by
  intro a b c hab hac hbc
  have hn : 0 < n := Nat.zero_lt_of_lt a.isLt
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hDen : 0 < heightDenominator n := by unfold heightDenominator; positivity
  change orient ((integerTerrain n).pt a) ((integerTerrain n).pt b) ((integerTerrain n).pt c) ≠ 0
  by_cases hOld : orient (raisedPoint a.val) (raisedPoint b.val) (raisedPoint c.val) = 0
  · rw [integral_determinant hn, cubic_determinant, hOld, zero_add]
    exact mul_ne_zero hDen.ne' (cubicError_ne_zero a.isLt (fun h => hab (Fin.ext h))
      (fun h => hac (Fin.ext h)) (fun h => hbc (Fin.ext h)))
  · rcases lt_or_gt_of_ne hOld with h | h
    · exact ((integerTerrain_signs a b c).2 h).ne
    · exact ((integerTerrain_signs a b c).1 h).ne'

theorem integralHeight_le (n : ℕ) (i : Fin n) : integralHeight n i.val ≤ 16389 * n ^ 6 := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hPart : powerPart i.val ≤ n := by
    by_cases hz : i.val = 0
    · simpa [powerPart, hz] using (Nat.succ_le_of_lt hn)
    · have hDiv : powerPart i.val ∣ i.val := (Nat.prime_two.pow_dvd_iff_le_factorization hz).mpr le_rfl
      exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hDiv).trans i.isLt.le
  have hX : i.val ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left i.isLt.le _
  have hY : powerPart i.val ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hPart _
  have hCube : i.val ^ 3 ≤ n ^ 6 := (Nat.pow_le_pow_left i.isLt.le _).trans (Nat.pow_le_pow_right hn (by decide))
  unfold integralHeight
  calc
    _ ≤ 4 * n ^ 4 * (4096 * n ^ 2 + n ^ 2) + n ^ 6 :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ hX) hY)) hCube
    _ = _ := by ring

theorem integer_finite_visible {H : ℕ} {a b : Fin (2 ^ H)} (h : (finiteTerrain H).Visible a b) :
    (integerTerrain (2 ^ H)).Visible a b := by
  rw [RaySearch.Terrain.visible_iff_chord] at h ⊢
  refine ⟨h.1, fun v hav hvb => ?_⟩
  have ho := (orient_neg_iff_below ((finiteTerrain H).x_strict h.1)).mpr (h.2 v hav hvb)
  exact (orient_neg_iff_below ((integerTerrain (2 ^ H)).x_strict h.1)).mp ((integerTerrain_signs a b v).2 ho)

theorem integral_terrain_lower_bound (H : ℕ) {N : Type} [Fintype N]
    (D : PathRepresentation.LabeledDAG N (Fin (2 ^ H)))
    (hD : D.Represents (fun vs => vs.Pairwise (integerTerrain (2 ^ H)).Visible)) :
    ((H - 6 : ℕ) : ℝ) * ((2 : ℝ) ^ (H - 7) / 20) ≤
      (Fintype.card {v : N // (D.label v).isSome} : ℝ) := by
  let T : RaySearch.Terrain (Fin (2 ^ H)) := integerTerrain (2 ^ H)
  have hTurn (a b c : Fin (2 ^ H)) (h : orient ((finiteTerrain H).pt a) ((finiteTerrain H).pt b) ((finiteTerrain H).pt c) < 0) :
      orient (T.pt a) (T.pt b) (T.pt c) < 0 := (integerTerrain_signs a b c).2 h
  exact (witness_card H).trans (by exact_mod_cast terrain_emission_bound T (fun _ _ => integer_finite_visible) hTurn D hD)

end
end ConvexLean.DyadicWitnesses
