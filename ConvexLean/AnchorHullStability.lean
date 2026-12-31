import ConvexLean.InverseTerrain
import Mathlib.Analysis.Convex.Topology

/-! Strict separation from a finite convex hull persists as its vertices move. -/

namespace ConvexLean.AnchorArc

open scoped Pointwise Topology
open Filter

theorem hull_stable {V : Type*} [Finite V] (old : V → Point) (outside : Point)
    (hOutside : outside ∉ convexHull ℝ (Set.range old)) :
    ∃ r > 0, ∀ (next : V → Point) (q : Point), dist q outside < r →
      (∀ v, dist (next v) (old v) < r) → q ∉ convexHull ℝ (Set.range next) := by
  let C := convexHull ℝ (Set.range old)
  have hClosed : IsClosed C := ((Set.finite_range old).isCompact_convexHull ℝ).isClosed
  obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hClosed.isOpen_compl outside hOutside
  let r := ε / 3
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨r, hr, ?_⟩
  intro next q hQ hNext hIn
  let B : Set Point := Metric.closedBall 0 r
  have hSub : Set.range next ⊆ Set.range old + B := by
    rintro z ⟨v, rfl⟩
    refine ⟨old v, Set.mem_range_self v, next v - old v, ?_, ?_⟩
    · change dist (next v - old v) 0 ≤ r
      simpa only [dist_eq_norm, sub_zero] using (hNext v).le
    · abel
  have hSubset : convexHull ℝ (Set.range next) ⊆ C + B := by
    have hConvex : Convex ℝ B := by
      intro u hu v hv a b ha hb hSum
      have hu' : ‖u‖ ≤ r := by simpa only [B, Metric.mem_closedBall, dist_zero_right] using hu
      have hv' : ‖v‖ ≤ r := by simpa only [B, Metric.mem_closedBall, dist_zero_right] using hv
      change dist (a • u + b • v) 0 ≤ r
      rw [dist_zero_right]
      calc
        _ ≤ ‖a • u‖ + ‖b • v‖ := norm_add_le _ _
        _ = a * ‖u‖ + b * ‖v‖ := by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * r + b * r := add_le_add (mul_le_mul_of_nonneg_left hu' ha) (mul_le_mul_of_nonneg_left hv' hb)
        _ = r := by rw [← add_mul, hSum, one_mul]
    apply (convexHull_mono hSub).trans
    rw [convexHull_add, hConvex.convexHull_eq]
  obtain ⟨c, hc, b, hb, rfl⟩ := hSubset hIn
  have hb' : ‖b‖ ≤ r := by simpa only [B, Metric.mem_closedBall, dist_zero_right] using hb
  have hd : dist c (c + b) ≤ r := by
    rw [dist_eq_norm, show c - (c + b) = -b by abel, norm_neg]
    exact hb'
  have hNear : dist c outside < ε := (dist_triangle c (c + b) outside).trans_lt (by
    dsimp [r] at hd hQ
    linarith)
  exact hBall (show c ∈ Metric.ball outside ε from hNear) hc

theorem eventually_outside_hull {V X : Type*} [Finite V] [TopologicalSpace X]
    (vertices : X → V → Point) (q : X → Point) (t : X)
    (hContinuous : ∀ v, ContinuousAt (fun x => vertices x v) t) (hq : ContinuousAt q t)
    (hOutside : q t ∉ convexHull ℝ (Set.range (vertices t))) :
    ∀ᶠ x in 𝓝 t, q x ∉ convexHull ℝ (Set.range (vertices x)) := by
  obtain ⟨r, hr, h⟩ := hull_stable (vertices t) (q t) hOutside
  have hQ : ∀ᶠ x in 𝓝 t, dist (q x) (q t) < r :=
    hq.tendsto.eventually (Metric.ball_mem_nhds _ hr)
  have hVertices : ∀ᶠ x in 𝓝 t, ∀ v, dist (vertices x v) (vertices t v) < r :=
    Filter.eventually_all.mpr (fun v => (hContinuous v).tendsto.eventually (Metric.ball_mem_nhds _ hr))
  exact (hQ.and hVertices).mono (fun x hx => h (vertices x) (q x) hx.1 hx.2)

end ConvexLean.AnchorArc
