import ConvexLean.AreaUpperQueryPlan
import ConvexLean.AreaSweepHullRate

/-! Charge the point-location directory in terms of the number of upper hull sites. -/
namespace ConvexLean.AreaBuckets

open AreaEnvelope

private theorem upperQuery_log2_mono {a b : ℕ} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases he : a = 0
  · simp [he]
  · exact (Nat.le_log2 ((Nat.pos_of_ne_zero he).trans_le h).ne').mpr ((Nat.log2_self_le he).trans h)

private theorem scaled_log2_le (a b c : ℕ) (h : b ≤ 2 ^ c * a) : b.log2 ≤ a.log2 + c := by
  by_cases he : b = 0
  · simp [he]
  · have hStrict : b < 2 ^ (a.log2 + c + 1) := calc
      b ≤ 2 ^ c * a := h
      _ < 2 ^ c * 2 ^ (a.log2 + 1) := Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (Nat.pow_pos (by decide))
      _ = _ := by rw [← Nat.pow_add]; congr 1; omega
    have hLe := (Nat.log2_lt he).mpr hStrict
    omega

theorem prepareUpperQueryPlan_rates {ws : List Write} (hull : UpperHullOutput ws) (hNonempty : ws ≠ [])
    (hSlope : Set.InjOn Prod.fst (liftedSites ws))
    (hTurn : ∀ u ∈ liftedSites ws, ∀ a ∈ liftedSites ws, ∀ b ∈ liftedSites ws,
      a ≠ u → b ≠ u → a ≠ b → orient u.1 a.1 b.1 ≠ 0) (r : ℝ) (hr : 0 < r)
    (a : ℕ) (hPositive : 0 < a) (hRows : hull.rows.length ≤ a) (hDegrees : upperSweepDegreeSum hull.rows ≤ 12 * a) :
    let plan := prepareUpperQueryPlan r hull.rows
    plan.out.rows.size ≤ 34 * a ∧ plan.steps ≤ 500000 * (a * (a.log2 + 2)) + 48 ∧
      ∀ q, (plan.out.locate q).steps ≤ 1000 * (a.log2 + 2) := by
  let bands := prepareUpperSweepBands r hull.rows
  let storage := bands.out.toArray
  let band (i : Fin storage.size) := storage[i.val].1
  let directory := prepareSweepDirectory (bandIndexInput storage.size) band
  let m := storage.size
  let L := a.log2 + 2
  obtain ⟨hCount, hMake⟩ := prepareUpperSweepBands_budget r hull.rows a hRows hDegrees
  have hm : m ≤ 34 * a := by simpa [m, storage] using hCount
  have hApart := (prepareUpperSweepBands_geometry hull hNonempty hSlope hTurn r hr).2.2
  have hSep : ∀ i j, i ≠ j → Disjoint (band i).openRegion (band j).openRegion :=
    upperBandArray_boundaries bands.out hApart
  have h68 : (2 * m).log2 ≤ a.log2 + 7 := scaled_log2_le a (2 * m) 7 (by norm_num; omega)
  have h34 : m.log2 ≤ a.log2 + 7 := (upperQuery_log2_mono (show m ≤ 2 * m by omega)).trans h68
  have h12 : (12 * a + 2).log2 ≤ a.log2 + 4 := scaled_log2_le a (12 * a + 2) 4 (by norm_num; omega)
  have hBuild := (prepareSweepDirectory_steps (bandIndexInput storage.size) band hSep).2.2
  change directory.steps ≤ 104 * ((2 * m).log2 + 2) * max 1 (2 * m) +
    (2 * m) * (640 * m.log2 + 412) + 200 * m + 36 at hBuild
  have hMax : max 1 (2 * m) ≤ 68 * a := max_le (by omega) (by omega)
  have hSort : 104 * ((2 * m).log2 + 2) * max 1 (2 * m) ≤ 35360 * (a * L) := calc
    _ ≤ (104 * (5 * L)) * (68 * a) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by change _ ≤ 5 * (a.log2 + 2); omega)) hMax
    _ = _ := by ring
  have hRun : (2 * m) * (640 * m.log2 + 412) ≤ 202096 * (a * L) := calc
    _ ≤ (68 * a) * (2972 * L) := Nat.mul_le_mul (by omega) (by change _ ≤ 2972 * (a.log2 + 2); omega)
    _ = _ := by ring
  change bands.steps ≤ (28500 * ((12 * a + 2).log2 + 5) + 3620) * a + 4 at hMake
  have hLocal : (28500 * ((12 * a + 2).log2 + 5) + 3620) * a ≤ 146120 * (a * L) := calc
    _ ≤ (146120 * L) * a := Nat.mul_le_mul_right _ (by change _ ≤ 146120 * (a.log2 + 2); omega)
    _ = _ := by ring
  have hLinear : a ≤ a * L := Nat.le_mul_of_pos_right _ (by unfold L; omega)
  refine ⟨hm, ?_, ?_⟩
  · change bands.steps + directory.steps + 12 * m + 8 ≤ 500000 * (a * L) + 48
    omega
  · intro q
    have hLocate := prepareSweepDirectory_query_steps (bandIndexInput storage.size) band hSep q
    change (directory.out.locate band q).steps ≤ 16 * (2 * m).log2 + 176 * m.log2 + 144 at hLocate
    change (directory.out.locate band q).steps + 8 ≤ 1000 * (a.log2 + 2)
    omega

end ConvexLean.AreaBuckets
