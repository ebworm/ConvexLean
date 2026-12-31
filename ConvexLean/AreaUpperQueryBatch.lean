import ConvexLean.AreaUpperQueryRate

/-! Prepare one query rectangle for a whole batch and keep the original query order. -/
namespace ConvexLean.AreaBuckets

open AreaEnvelope
open Cost (Counted)

noncomputable section

private def askUpperPlan (plan : UpperQueryPlan) : List TaggedQuery → Counted (List Answer)
  | [] => ⟨[], 4⟩
  | q :: qs =>
    let here := plan.locate q.query.point
    let rest := askUpperPlan plan qs
    ⟨(q, here.out) :: rest.out, here.steps + rest.steps + 8⟩

private theorem askUpperPlan_out (plan : UpperQueryPlan) (qs : List TaggedQuery) :
    (askUpperPlan plan qs).out = qs.map fun q => (q, (plan.locate q.query.point).out) := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp only [askUpperPlan, List.map_cons, ih]

private theorem askUpperPlan_steps (plan : UpperQueryPlan) (qs : List TaggedQuery) (b : ℕ)
    (hCost : ∀ q, (plan.locate q).steps ≤ b) : (askUpperPlan plan qs).steps ≤ qs.length * (b + 8) + 4 := by
  induction qs with
  | nil => simp [askUpperPlan]
  | cons q qs ih =>
    have hq := hCost q.query.point
    simp only [askUpperPlan, List.length_cons, Nat.succ_mul]
    omega

def runUpperQueryBatch {ws : List Write} (hull : UpperHullOutput ws) (qs : List TaggedQuery) : Counted (List Answer) :=
  let radius := queryRadius qs
  let plan := prepareUpperQueryPlan radius.out hull.rows
  let result := askUpperPlan plan.out qs
  ⟨result.out, radius.steps + plan.steps + result.steps + 8⟩

theorem runUpperQueryBatch_queryOrder {ws : List Write} (hull : UpperHullOutput ws) (qs : List TaggedQuery) :
    (runUpperQueryBatch hull qs).out.map Prod.fst = qs := by
  simp [runUpperQueryBatch, askUpperPlan_out, List.map_map, Function.comp_def]

theorem runUpperQueryBatch_correct {ws : List Write} (hull : UpperHullOutput ws) (hNonempty : ws ≠ [])
    (hSlope : Set.InjOn Prod.fst (liftedSites ws))
    (hTurn : ∀ u ∈ liftedSites ws, ∀ a ∈ liftedSites ws, ∀ b ∈ liftedSites ws,
      a ≠ u → b ≠ u → a ≠ b → orient u.1 a.1 b.1 ≠ 0)
    (qs : List TaggedQuery) (answer : Answer) (h : answer ∈ (runUpperQueryBatch hull qs).out) :
    Best answer.1.query.point (fun w => w ∈ ws) answer.2 := by
  simp only [runUpperQueryBatch, askUpperPlan_out] at h
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
  obtain ⟨hr, hContains, _⟩ := queryRadius_verified qs
  exact prepareUpperQueryPlan_correct hull hNonempty hSlope hTurn hr (hContains q hq)

theorem runUpperQueryBatch_steps {ws : List Write} (hull : UpperHullOutput ws) (hNonempty : ws ≠ [])
    (hSlope : Set.InjOn Prod.fst (liftedSites ws))
    (hTurn : ∀ u ∈ liftedSites ws, ∀ a ∈ liftedSites ws, ∀ b ∈ liftedSites ws,
      a ≠ u → b ≠ u → a ≠ b → orient u.1 a.1 b.1 ≠ 0)
    (qs : List TaggedQuery) (a : ℕ) (ha : 0 < a) (hRows : hull.rows.length ≤ a)
    (hDegree : upperSweepDegreeSum hull.rows ≤ 12 * a) :
    (runUpperQueryBatch hull qs).steps ≤ 500000 * ((a + qs.length) * (a.log2 + 2)) + 66 := by
  let radius := queryRadius qs
  let plan := prepareUpperQueryPlan radius.out hull.rows
  let L := a.log2 + 2
  obtain ⟨hr, _, hRadius⟩ := queryRadius_verified qs
  obtain ⟨_, hPlan, hAsk⟩ := prepareUpperQueryPlan_rates hull hNonempty hSlope hTurn radius.out hr a ha hRows hDegree
  change plan.steps ≤ 500000 * (a * L) + 48 at hPlan
  have hAnswers := askUpperPlan_steps plan.out qs (1000 * L) hAsk
  have hQuery : 12 * qs.length + qs.length * (1000 * L + 8) ≤ 500000 * (qs.length * L) := calc
    _ = qs.length * (1000 * L + 20) := by ring
    _ ≤ qs.length * (500000 * L) := Nat.mul_le_mul_left _ (by dsimp [L]; omega)
    _ = _ := by ring
  change radius.steps + plan.steps + (askUpperPlan plan.out qs).steps + 8 ≤
    500000 * ((a + qs.length) * L) + 66
  change radius.steps = 12 * qs.length + 6 at hRadius
  rw [Nat.add_mul, Nat.mul_add]
  omega

end
end ConvexLean.AreaBuckets
