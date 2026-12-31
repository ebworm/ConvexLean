import ConvexLean.AreaPlanarPrepare

/-! Lifts whose projected points are collinear still have a counted support
directory. The query reduces to one intercept lookup in the height plane. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)
open RaySearch (Terrain intercept)

structure CollinearLiftQueries {n : Nat} (lifts : Fin n → Lift) where
  locate : Point → Counted (Option (Fin n))
  correct : ∀ q, match (locate q).out with
    | none => n = 0
    | some i => ∀ j, value q (lifts j) ≤ value q (lifts i)
  steps : ∀ q, (locate q).steps ≤ 8 * (n.log2 + 1) + 24

def collinearHeightTerrain {n : Nat} (lifts : Fin n → Lift) (ordered : StrictMono fun i => (lifts i).1.1) :
    Terrain (Fin n) where
  pt i := ((lifts i).1.1, (lifts i).2)
  x_strict := ordered

private theorem value_on_projection_line (w : Lift) (q : Point) (slope offset : ℝ)
    (hLine : w.1.2 = slope * w.1.1 + offset) :
    value q w = intercept (-(q.1 + slope * q.2)) (w.1.1, w.2) + offset * q.2 := by
  unfold value intercept
  rw [hLine]
  dsimp only
  ring

def prepareCollinearLifts {n : Nat} (lifts : Fin n → Lift) (ordered : StrictMono fun i => (lifts i).1.1)
    (slope offset : ℝ) (hLine : ∀ i, (lifts i).1.2 = slope * (lifts i).1.1 + offset) :
    Counted (CollinearLiftQueries lifts) := by
  let T := collinearHeightTerrain lifts ordered
  let prepared := preparePlanar T
  let plan := prepared.out.upper
  let direction (q : Point) := -(q.1 + slope * q.2)
  let locate (q : Point) : Counted (Option (Fin n)) :=
    let search := RayRank.probe plan.rootMarks (direction q)
    ⟨plan.table.lookup search.out, 8 * search.steps + 24⟩
  refine ⟨⟨locate, ?_, ?_⟩, prepared.steps + 8⟩
  · intro q
    have hRun : (locate q).out = plan.table.lookup (RayOracle.rank plan.table.marks (direction q)) := by
      change plan.table.lookup (RayRank.probe plan.rootMarks (direction q)).out = _
      rw [plan.rootMarks_eq, RayRank.probe_out]
    have hBest := RayOracle.Table.lookup_spec T plan.table plan.valid (direction q)
    rw [plan.vertices_eq, ← hRun] at hBest
    cases h : (locate q).out with
    | none =>
      rw [h] at hBest
      have hEmpty : (Finset.univ : Finset (Fin n)) = ∅ := hBest
      simpa only [Finset.card_univ, Fintype.card_fin, Finset.card_empty] using congrArg Finset.card hEmpty
    | some i =>
      rw [h] at hBest
      intro j
      have hMax := hBest.max j (Finset.mem_univ j)
      rw [value_on_projection_line _ _ slope offset (hLine j), value_on_projection_line _ _ slope offset (hLine i)]
      exact add_le_add hMax (le_rfl : offset * q.2 ≤ offset * q.2)
  · intro q
    have hSize : plan.rootMarks.size < 2 ^ (n.log2 + 1) := (preparePlanar_marks T).1
    have hDepth : plan.rootMarks.size.log2 ≤ n.log2 := by
      by_cases hz : plan.rootMarks.size = 0
      · simp [hz]
      · exact Nat.lt_succ_iff.mp ((Nat.log2_lt hz).mpr hSize)
    have hProbe := RayRank.probe_steps_le plan.rootMarks (direction q)
    change 8 * (RayRank.probe plan.rootMarks (direction q)).steps + 24 ≤ _
    omega

theorem prepareCollinearLifts_steps {n : Nat} (lifts : Fin n → Lift) (ordered : StrictMono fun i => (lifts i).1.1)
    (slope offset : ℝ) (hLine : ∀ i, (lifts i).1.2 = slope * (lifts i).1.1 + offset) :
    (prepareCollinearLifts lifts ordered slope offset hLine).steps ≤ 1004 * ((n + 1) * (n.log2 + 2)) + 8 := by
  change (preparePlanar (collinearHeightTerrain lifts ordered)).steps + 8 ≤ _
  exact Nat.add_le_add_right (preparePlanar_steps _) 8

end ConvexLean.AreaEnvelope
