import ConvexLean.AreaDirectUpperHull
import ConvexLean.AreaUpperQuerySize

/-! Answer support queries from raw lifted sites using the independently constructed upper hull. -/
namespace ConvexLean.AreaBuckets

open AreaEnvelope
open Cost (Counted)

noncomputable section

def directUpperQueries (ws : List Write) (good : UpperBucketSites ws) (qs : List TaggedQuery) : Counted (List Answer) :=
  if ws.isEmpty then ⟨qs.map (fun q => (q, none)), 8 * qs.length + 4⟩ else
    let hull := prepareDirectUpperHull ws good
    let answers := runUpperQueryBatch hull.out qs
    ⟨answers.out, hull.steps + answers.steps + 8⟩

theorem directUpperQueries_verified (ws : List Write) (good : UpperBucketSites ws) (qs : List TaggedQuery) :
    let result := directUpperQueries ws good qs
    result.out.map Prod.fst = qs ∧
    (∀ answer ∈ result.out, Best answer.1.query.point (fun w => w ∈ ws) answer.2) ∧
    result.steps ≤ 500 * (ws.length + 1) ^ 3 + 500000 * ((ws.length + qs.length + 1) * (ws.length.log2 + 2)) + 74 := by
  intro result
  by_cases hEmpty : ws = []
  · subst ws
    constructor
    · simp [result, directUpperQueries, List.map_map, Function.comp_def]
    constructor
    · intro answer hAnswer
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hAnswer
      simp [Best]
    · norm_num [result, directUpperQueries, Nat.add_mul]
      omega
  · have hNonempty : ws.isEmpty = false := by simpa using hEmpty
    let hull := prepareDirectUpperHull ws good
    let n := ws.length
    have hPos : 0 < n := List.length_pos_iff.mpr hEmpty
    obtain ⟨hRows, hDegree⟩ := hull.out.size_bounds good.distinctX
    have hDeg : upperSweepDegreeSum hull.out.rows ≤ 12 * n := by change upperSweepDegreeSum hull.out.rows ≤ 6 * n at hDegree; omega
    have hCost := prepareDirectUpperHull_steps ws good
    have hQuery := runUpperQueryBatch_steps hull.out hEmpty good.distinctSlope good.noncollinear qs n hPos hRows hDeg
    simp only [result, directUpperQueries, hNonempty, Bool.false_eq_true, ite_false]
    refine ⟨runUpperQueryBatch_queryOrder hull.out qs, fun q h =>
      runUpperQueryBatch_correct hull.out hEmpty good.distinctSlope good.noncollinear qs q h, ?_⟩
    change hull.steps ≤ 500 * (n + 1) ^ 3 at hCost
    change hull.steps + (runUpperQueryBatch hull.out qs).steps + 8 ≤
      500 * (n + 1) ^ 3 + 500000 * ((n + qs.length + 1) * (n.log2 + 2)) + 74
    have hGrow := Nat.mul_le_mul_left 500000 (Nat.mul_le_mul_right (n.log2 + 2) (Nat.le_succ (n + qs.length)))
    change 500000 * ((n + qs.length) * (n.log2 + 2)) ≤ 500000 * ((n + qs.length + 1) * (n.log2 + 2)) at hGrow
    omega

end
end ConvexLean.AreaBuckets
