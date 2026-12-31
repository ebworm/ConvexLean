import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Basic

/-! A finite family of strict tests at zero holds at some positive parameter. -/

namespace ConvexLean

open Filter Topology

theorem finite_eventually {α X : Type*} {l : Filter X} (s : Finset α) (p : α → X → Prop)
    (h : ∀ i ∈ s, ∀ᶠ x in l, p i x) : ∀ᶠ x in l, ∀ i ∈ s, p i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hForRest := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    filter_upwards [h a (Finset.mem_insert_self _ _), hForRest] with x hx hxs i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hx
    · exact hxs i hi

theorem eventually_positive_of_continuousAt_zero {f : ℝ → ℝ} (hf : ContinuousAt f 0) (h0 : 0 < f 0) :
    ∀ᶠ x in 𝓝 (0 : ℝ), 0 < f x :=
  (show Tendsto f (𝓝 0) (𝓝 (f 0)) from hf).eventually (Ioi_mem_nhds h0)

theorem exists_positive_of_eventually_zero {p : ℝ → Prop} (h : ∀ᶠ x in 𝓝 (0 : ℝ), p x) : ∃ δ > 0, p δ := by
  obtain ⟨ε, hε, hBall⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨ε / 2, half_pos hε, hBall ?_⟩
  simpa [Real.dist_eq, abs_of_pos (half_pos hε)] using half_lt_self hε

theorem finite_strict_at_positive {α : Type*} (s : Finset α) (f : α → ℝ → ℝ)
    (hf : ∀ i ∈ s, ContinuousAt (f i) 0) (hp : ∀ i ∈ s, 0 < f i 0) :
    ∃ δ > 0, ∀ i ∈ s, 0 < f i δ :=
  exists_positive_of_eventually_zero (finite_eventually s (fun i x => 0 < f i x)
    (fun i hi => eventually_positive_of_continuousAt_zero (hf i hi) (hp i hi)))

end ConvexLean
