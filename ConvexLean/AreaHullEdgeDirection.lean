import ConvexLean.AreaUpperHullPlanarity
import ConvexLean.AreaExposedEdges
import ConvexLean.AreaPlanarDegree

/-! Every exposed lifted edge with distinct projected endpoints belongs
to the upper or lower count. A vertical supporting plane can be tilted
while preserving its strict inequalities on the other finite sites. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped Classical BigOperators

private def axisX : Lift := ((1, 0), 0)
private def axisY : Lift := ((0, 1), 0)
private def axisZ : Lift := ((0, 0), 1)

private theorem linear_coordinates (f : Lift →ₗ[ℝ] ℝ) (v : Lift) :
    f v = f axisX * v.1.1 + f axisY * v.1.2 + f axisZ * v.2 := by
  have he : v.1.1 • axisX + v.1.2 • axisY + v.2 • axisZ = v := by
    ext <;> simp [axisX, axisY, axisZ, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  conv_lhs => rw [← he]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

private theorem upper_of_positive {S : Set Lift} {a b : Lift} (f : Lift →ₗ[ℝ] ℝ) (hz : 0 < f axisZ)
    (hEdge : f (b - a) = 0) (hStrict : ∀ w ∈ S, w ≠ a → w ≠ b → f (w - a) < 0) : UpperHullEdge S a b := by
  let d := f axisZ
  let q : Point := (f axisX / d, f axisY / d)
  have hEval (v : Lift) : f v = d * value q v := by
    rw [linear_coordinates]
    change f axisX * v.1.1 + f axisY * v.1.2 + d * v.2 = d * (v.2 + v.1.1 * (f axisX / d) + v.1.2 * (f axisY / d))
    have hd : d ≠ 0 := hz.ne'
    field_simp [hd] <;> ring
  have hb : value q b = value q a := by
    have hEq : f b = f a := sub_eq_zero.mp (by simpa only [map_sub] using hEdge)
    rw [hEval b, hEval a] at hEq
    exact mul_left_cancel₀ hz.ne' hEq
  refine ⟨q, ?_⟩
  intro w hw
  rcases eq_or_ne w a with rfl | hwa
  · simp
  rcases eq_or_ne w b with rfl | hwb
  · simp [hb]
  have hLt : f w < f a := sub_neg.mp (by simpa only [map_sub] using hStrict w hw hwa hwb)
  have hValue : value q w < value q a := by
    by_contra! hn
    have hGe := mul_le_mul_of_nonneg_left hn hz.le
    rw [← hEval a, ← hEval w] at hGe
    exact hLt.not_ge hGe
  exact ⟨hValue.le, ⟨fun he => (hValue.ne he).elim, fun he => (he.elim hwa hwb).elim⟩⟩

private theorem normal_through_edge {a b : Lift} (hSlope : a.1 ≠ b.1) :
    ∃ g : Lift →ₗ[ℝ] ℝ, g axisZ = 1 ∧ g (b - a) = 0 := by
  by_cases hx : b.1.1 = a.1.1
  · have hy : b.1.2 - a.1.2 ≠ 0 := fun he => hSlope (Prod.ext hx.symm (sub_eq_zero.mp he).symm)
    let q : Point := (0, -(b.2 - a.2) / (b.1.2 - a.1.2))
    refine ⟨objective q, by simp [axisZ, value], ?_⟩
    change b.2 - a.2 + (b.1.1 - a.1.1) * 0 +
      (b.1.2 - a.1.2) * (-(b.2 - a.2) / (b.1.2 - a.1.2)) = 0
    field_simp [hy] <;> ring
  · have hx' : b.1.1 - a.1.1 ≠ 0 := sub_ne_zero.mpr hx
    let q : Point := (-(b.2 - a.2) / (b.1.1 - a.1.1), 0)
    refine ⟨objective q, by simp [axisZ, value], ?_⟩
    change b.2 - a.2 + (b.1.1 - a.1.1) * (-(b.2 - a.2) / (b.1.1 - a.1.1)) +
      (b.1.2 - a.1.2) * 0 = 0
    field_simp [hx'] <;> ring

private theorem common_window (s : Finset Lift) (F : Lift → ℝ → Prop)
    (h : ∀ v ∈ s, ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t < δ → F v t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t < δ → ∀ v ∈ s, F v t := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert v s hv ih =>
    obtain ⟨a, ha, hV⟩ := h v (Finset.mem_insert_self ..)
    obtain ⟨b, hb, hS⟩ := ih (fun w hw => h w (Finset.mem_insert_of_mem hw))
    refine ⟨min a b, lt_min ha hb, ?_⟩
    intro t ht hSmall w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact hV t ht (hSmall.trans_le (min_le_left _ _))
    · exact hS t ht (hSmall.trans_le (min_le_right _ _)) w hw

private theorem tilt_vertical {S : Set Lift} {a b : Lift} (hFinite : S.Finite) (hSlope : a.1 ≠ b.1)
    (f : Lift →ₗ[ℝ] ℝ) (hz : f axisZ = 0) (hEdge : f (b - a) = 0)
    (hStrict : ∀ w ∈ S, w ≠ a → w ≠ b → f (w - a) < 0) : UpperHullEdge S a b := by
  obtain ⟨g, hg, hG⟩ := normal_through_edge hSlope
  let sites := hFinite.toFinset.filter (fun w => w ≠ a ∧ w ≠ b)
  obtain ⟨δ, hδ, hWindow⟩ := common_window sites (fun w t => f (w - a) + t * g (w - a) < 0) (by
    intro w hw
    have hw' := Finset.mem_filter.mp hw
    have hF := hStrict w (hFinite.mem_toFinset.mp hw'.1) hw'.2.1 hw'.2.2
    obtain ⟨δ, hδ, hPos⟩ := firstPositive_eventually (a := -f (w - a)) (b := -g (w - a)) (c := 0)
      (Or.inl (neg_pos.mpr hF))
    refine ⟨δ, hδ, fun t ht hSmall => ?_⟩
    have h := hPos t ht hSmall
    nlinarith only [h])
  let t := δ / 2
  let normal := f + t • g
  refine upper_of_positive normal ?_ ?_ ?_
  · change 0 < f axisZ + t * g axisZ
    rw [hz, hg, mul_one, zero_add]
    exact half_pos hδ
  · change f (b - a) + t * g (b - a) = 0
    rw [hEdge, hG, mul_zero, add_zero]
  · intro w hw hwa hwb
    exact hWindow t (half_pos hδ) (half_lt_self hδ) w
      (Finset.mem_filter.mpr ⟨hFinite.mem_toFinset.mpr hw, hwa, hwb⟩)

private def reflectLinear : Lift →ₗ[ℝ] Lift where
  toFun := reflectLift
  map_add' := by intro u v; ext <;> simp [reflectLift, add_comm]
  map_smul' := by
    intro t u
    ext <;> simp [reflectLift, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]

private theorem reflectLinear_apply_twice (v : Lift) : reflectLinear (reflectLift v) = v := by
  change reflectLift (reflectLift v) = v
  simp [reflectLift]

theorem exposedIncident_upper_or_lower {S : Set Lift} {a b : Lift} (hFinite : S.Finite)
    (hSlope : a.1 ≠ b.1) (hEdge : ExposedIncident S a b) :
    UpperHullEdge S a b ∨ UpperHullEdge (reflectLift '' S) (reflectLift a) (reflectLift b) := by
  obtain ⟨f, hEq, hStrict⟩ := hEdge
  rcases lt_trichotomy (f axisZ) 0 with hz | hz | hz
  · apply Or.inr
    let normal := f.comp reflectLinear
    refine upper_of_positive normal ?_ ?_ ?_
    · change 0 < f (-axisZ)
      rw [map_neg]
      exact neg_pos.mpr hz
    · change f (reflectLinear (reflectLift b - reflectLift a)) = 0
      rw [map_sub, reflectLinear_apply_twice, reflectLinear_apply_twice]
      exact hEq
    · rintro _ ⟨w, hw, rfl⟩ hwa hwb
      change f (reflectLinear (reflectLift w - reflectLift a)) < 0
      rw [map_sub, reflectLinear_apply_twice, reflectLinear_apply_twice]
      exact hStrict w hw (fun he => hwa (congrArg reflectLift he)) (fun he => hwb (congrArg reflectLift he))
  · exact Or.inl (tilt_vertical hFinite hSlope f hz hEq hStrict)
  · exact Or.inl (upper_of_positive f hz hEq hStrict)

theorem exposedHullEdge_degree_sum_le {n : Nat} (lift : Fin n → Lift)
    (hX : Function.Injective fun i => (lift i).1.1) (edges : Finset (Fin n × Fin n))
    (hRight : ∀ e ∈ edges, (lift e.1).1.1 < (lift e.2).1.1)
    (hEdge : ∀ e ∈ edges, ExposedIncident (Set.range lift) (lift e.1) (lift e.2)) :
    (∑ i, (AreaPointLocation.meshNeighbors edges i).card) ≤ 12 * n := by
  have hBound := hullEdge_card_le_of_upper_or_lower lift hX edges hRight (fun e he => by
    have hSlope : (lift e.1).1 ≠ (lift e.2).1 :=
      fun h => (hRight e he).ne (congrArg Prod.fst h)
    simpa only [Set.range_comp] using exposedIncident_upper_or_lower (Set.finite_range lift) hSlope (hEdge e he))
  have hDegree := AreaPointLocation.sum_meshDegrees_le edges
  omega

end ConvexLean.AreaEnvelope
