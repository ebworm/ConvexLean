import ConvexLean.AreaPlane
import ConvexLean.RayRank

/-! Logarithmic support queries for coplanar lifts from two prepared
intercept directories. The remaining spatial case can use a different backend. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)
open RaySearch (Terrain intercept BlockMaximum)

variable {V : Type*} [LinearOrder V]

def reflectHeight (T : Terrain V) : Terrain V where
  pt v := ((T.pt v).1, -(T.pt v).2)
  x_strict := T.x_strict

structure PlanarSupport (T : Terrain V) (sites : Finset V) where
  upper : RayRank.Prepared T sites
  lower : RayRank.Prepared (reflectHeight T) sites
  first : Option V
  last : Option V
  first_spec : match first with
    | none => sites = ∅
    | some v => v ∈ sites ∧ ∀ u ∈ sites, v ≤ u
  last_spec : match last with
    | none => sites = ∅
    | some v => v ∈ sites ∧ ∀ u ∈ sites, u ≤ v

private def maxIntercept {T : Terrain V} {sites : Finset V} (plan : RayRank.Prepared T sites) (slope : ℝ) :
    Counted (Option V) :=
  let rank := RayRank.probe plan.rootMarks slope
  ⟨plan.table.lookup rank.out, 8 * rank.steps + 12⟩

private theorem maxIntercept_correct {T : Terrain V} {sites : Finset V}
    (plan : RayRank.Prepared T sites) (slope : ℝ) :
    RayOracle.WinnerSpec T sites slope (maxIntercept plan slope).out := by
  change RayOracle.WinnerSpec T sites slope (plan.table.lookup (RayRank.probe plan.rootMarks slope).out)
  rw [plan.rootMarks_eq, RayRank.probe_out]
  have h := RayOracle.Table.lookup_spec T plan.table plan.valid slope
  rw [plan.vertices_eq] at h
  exact h

private theorem dot2_intercept (z q : Point) (h : q.2 ≠ 0) :
    dot2 z q = q.2 * intercept (-q.1 / q.2) z := by
  unfold dot2 intercept
  field_simp
  ring

def planarQuery {T : Terrain V} {sites : Finset V} (plan : PlanarSupport T sites) (q : Point) :
    Counted (Option V) :=
  if 0 < q.2 then
    let chosen := maxIntercept plan.upper (-q.1 / q.2)
    ⟨chosen.out, chosen.steps + 12⟩
  else if q.2 < 0 then
    let chosen := maxIntercept plan.lower (-q.1 / -q.2)
    ⟨chosen.out, chosen.steps + 12⟩
  else ⟨if q.1 ≤ 0 then plan.first else plan.last, 12⟩

def PlanarBest (T : Terrain V) (sites : Finset V) (q : Point) : Option V → Prop
  | none => sites = ∅
  | some v => v ∈ sites ∧ ∀ u ∈ sites, dot2 (T.pt u) q ≤ dot2 (T.pt v) q

private theorem maxIntercept_positive {T : Terrain V} {sites : Finset V}
    (plan : RayRank.Prepared T sites) (q : Point) (h : 0 < q.2) :
    PlanarBest T sites q (maxIntercept plan (-q.1 / q.2)).out := by
  have hc := maxIntercept_correct plan (-q.1 / q.2)
  cases he : (maxIntercept plan (-q.1 / q.2)).out with
  | none => rwa [he] at hc
  | some v =>
    rw [he] at hc
    change BlockMaximum T sites (-q.1 / q.2) v at hc
    refine ⟨hc.mem, fun u hu => ?_⟩
    rw [dot2_intercept (T.pt u) q h.ne', dot2_intercept (T.pt v) q h.ne']
    exact mul_le_mul_of_nonneg_left (hc.max u hu) h.le

theorem planarQuery_correct {T : Terrain V} {sites : Finset V} (plan : PlanarSupport T sites) (q : Point) :
    PlanarBest T sites q (planarQuery plan q).out := by
  by_cases hp : 0 < q.2
  · simpa only [planarQuery, ite_eq_left hp] using maxIntercept_positive plan.upper q hp
  by_cases hn : q.2 < 0
  · let q' : Point := (q.1, -q.2)
    have hq' : 0 < q'.2 := neg_pos.mpr hn
    have h := maxIntercept_positive plan.lower q' hq'
    simp only [planarQuery, ite_eq_right hp, ite_eq_left hn]
    cases he : (maxIntercept plan.lower (-q.1 / -q.2)).out with
    | none =>
      change PlanarBest (reflectHeight T) sites q' (maxIntercept plan.lower (-q.1 / -q.2)).out at h
      rwa [he] at h
    | some v =>
      change PlanarBest (reflectHeight T) sites q' (maxIntercept plan.lower (-q.1 / -q.2)).out at h
      rw [he] at h
      exact ⟨h.1, fun u hu => by simpa [dot2, q', reflectHeight] using h.2 u hu⟩
  have hZero : q.2 = 0 := le_antisymm (le_of_not_gt hp) (le_of_not_gt hn)
  simp only [planarQuery, ite_eq_right hp, ite_eq_right hn]
  by_cases hX : q.1 ≤ 0
  · rw [ite_eq_left hX]
    have h := plan.first_spec
    cases he : plan.first with
    | none => rwa [he] at h
    | some v =>
      rw [he] at h
      refine ⟨h.1, fun u hu => ?_⟩
      have hLe := T.x_strict.monotone (h.2 u hu)
      simpa [dot2, hZero] using mul_le_mul_of_nonpos_right hLe hX
  · rw [ite_eq_right hX]
    have h := plan.last_spec
    cases he : plan.last with
    | none => rwa [he] at h
    | some v =>
      rw [he] at h
      refine ⟨h.1, fun u hu => ?_⟩
      have hLe := T.x_strict.monotone (h.2 u hu)
      simpa [dot2, hZero] using mul_le_mul_of_nonneg_right hLe (le_of_lt (lt_of_not_ge hX))

theorem planarQuery_steps {T : Terrain V} {sites : Finset V} (plan : PlanarSupport T sites) (q : Point) :
    (planarQuery plan q).steps ≤ 8 * (plan.upper.rootMarks.size.log2 + plan.lower.rootMarks.size.log2 + 1) + 24 := by
  by_cases hp : 0 < q.2
  · have h := RayRank.probe_steps_le plan.upper.rootMarks (-q.1 / q.2)
    simp only [planarQuery, ite_eq_left hp, maxIntercept]
    omega
  by_cases hn : q.2 < 0
  · have h := RayRank.probe_steps_le plan.lower.rootMarks (-q.1 / -q.2)
    simp only [planarQuery, ite_eq_right hp, ite_eq_left hn, maxIntercept]
    omega
  · simp only [planarQuery, ite_eq_right hp, ite_eq_right hn]; omega

def exchange (p : Point) : Point := (p.2, p.1)

theorem dot2_exchange (p q : Point) : dot2 (exchange p) (exchange q) = dot2 p q := by
  simp [dot2, exchange, add_comm]

def coplanarQuery {T : Terrain V} {sites : Finset V} (plan : PlanarSupport T sites)
    (plane : LiftPlane) (q : Point) : Counted (Option V) :=
  let result := planarQuery plan (exchange (plane.adjustQuery q))
  ⟨result.out, result.steps + 8⟩

theorem coplanarQuery_correct {T : Terrain V} {sites : Finset V} (plan : PlanarSupport T sites)
    (plane : LiftPlane) (lift : V → Lift) (hPlane : ∀ v ∈ sites, plane.Contains (lift v))
    (hPoint : ∀ v ∈ sites, T.pt v = exchange (lift v).1) (q : Point) :
    match (coplanarQuery plan plane q).out with
    | none => sites = ∅
    | some best => best ∈ sites ∧ ∀ v ∈ sites, value q (lift v) ≤ value q (lift best) := by
  have h := planarQuery_correct plan (exchange (plane.adjustQuery q))
  change PlanarBest T sites (exchange (plane.adjustQuery q)) (coplanarQuery plan plane q).out at h
  cases he : (coplanarQuery plan plane q).out with
  | none => rwa [he] at h
  | some best =>
    rw [he] at h
    refine ⟨h.1, fun v hv => ?_⟩
    have hLe := h.2 v hv
    rw [hPoint v hv, hPoint best h.1, dot2_exchange, dot2_exchange] at hLe
    rw [value_on_lift_plane q (hPlane v hv), value_on_lift_plane q (hPlane best h.1)]
    exact add_le_add hLe le_rfl

theorem coplanarQuery_steps {T : Terrain V} {sites : Finset V} (plan : PlanarSupport T sites)
    (plane : LiftPlane) (q : Point) : (coplanarQuery plan plane q).steps ≤
      8 * (plan.upper.rootMarks.size.log2 + plan.lower.rootMarks.size.log2 + 1) + 32 := by
  exact Nat.add_le_add_right (planarQuery_steps plan (exchange (plane.adjustQuery q))) 8

end ConvexLean.AreaEnvelope
