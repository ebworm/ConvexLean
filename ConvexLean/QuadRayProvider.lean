import ConvexLean.QuadRate
import ConvexLean.QuadRayReverse
import ConvexLean.RayTerrainInput
import ConvexLean.RayHierarchyCosts
import ConvexLean.EmptyDenseMeasured

/-! Wire the measured forward/reflected ray cut providers to quadrilateral
visibility rows. The empty-polygon histogram uses the caller's anchor DAGs. -/

noncomputable section

namespace ConvexLean.EmptyQuadIncidence

open Cost (Counted)
open RaySearch (Terrain)
open Projection (GeneralPosition RightVertex prepareRayTerrain prepareRayTerrain_graph terrainPointTable_steps)
open DyadicCuts (prepareFlatCrossing prepareFlatCrossing_steps prepareFlatCrossing_bounds)
open CutDAGAdapter (rankedTerrain rankedTerrain_capped)
open EmptyDagSolve (AnchorDAG countPolygonSizes)

variable {n m : Nat}

def terrainCuts (T : Terrain (Fin m)) (hT : T.visibilityGraph.Capped) (H : Nat) (hPad : m ≤ 2 ^ H) :
    Counted (VisibilityCuts T.visibilityGraph) :=
  let prepared := prepareFlatCrossing T hT H
  ⟨⟨H, prepared.out.arrays, hPad, prepared.out.side_eq, prepared.out.models,
    fun i _ _ hy hg => (prepareFlatCrossing_bounds T hT H i).last hy hg⟩, prepared.steps⟩

private def relabelCuts {G G' : OrderedGraph (Fin m)} (he : G = G') (cuts : VisibilityCuts G) : VisibilityCuts G' :=
  ⟨cuts.height, cuts.tables, cuts.padded, cuts.sideSize, by
    rw [← he]; exact cuts.models, cuts.bounded⟩

private theorem rankSize_le (P : Input n) (p : Fin n) : Nat.card (RightVertex P p) ≤ n := by
  classical
  let _ := Fintype.ofFinite (RightVertex P p)
  rw [Nat.card_eq_fintype_card]
  simpa using Fintype.card_le_of_injective Subtype.val
    (Subtype.val_injective : Function.Injective (Subtype.val : RightVertex P p → Fin n))

private theorem padded_width (n : Nat) : (2 : Nat) ^ (n.log2 + 1) ≤ 2 * (n + 1) := by
  by_cases h : n = 0
  · simp [h]
  · rw [Nat.pow_succ, Nat.mul_comm 2 (n + 1)]
    exact Nat.mul_le_mul_right _ ((Nat.log2_self_le h).trans (Nat.le_succ _))

def prepareMeasuredCuts (P : Input n) (p : Fin n) (hGP : GeneralPosition P) : MeasuredCuts P p hGP :=
  let H := n.log2 + 1
  let hPad := (rankSize_le P p).trans Nat.lt_log2_self.le
  let terrain := prepareRayTerrain P p hGP
  let forward := terrain.out
  let reversed := reverseRankedTerrain forward
  let fGraph := prepareRayTerrain_graph P p hGP
  let rGraph := (reverseRankedTerrain_graph forward).trans (congrArg reverseRanks fGraph)
  let hF := fGraph.symm ▸ rankedTerrain_capped P p hGP
  let hR := rGraph.symm ▸ reverseRanks_capped (rankedTerrain P p hGP) (rankedTerrain_capped P p hGP)
  let first := terrainCuts forward hF H hPad
  let second := terrainCuts reversed hR H hPad
  ⟨⟨relabelCuts fGraph first.out, terrain.steps + first.steps + 4⟩,
    ⟨relabelCuts rGraph second.out, second.steps + 4⟩⟩

private theorem terrainCutsWithin {T : Terrain (Fin m)} (hT : T.visibilityGraph.Capped)
    {G : OrderedGraph (Fin m)} (he : T.visibilityGraph = G) (hPad : m ≤ 2 ^ (n.log2 + 1)) :
    CutsWithin n (relabelCuts he (terrainCuts T hT (n.log2 + 1) hPad).out) := by
  exact ⟨le_rfl, padded_width n, fun i _ _ hx hr => (prepareFlatCrossing_bounds T hT _ i).internalLeft hx hr⟩

private theorem terrainCuts_steps {T : Terrain (Fin m)} (hT : T.visibilityGraph.Capped) (n : Nat)
    (hPad : m ≤ 2 ^ (n.log2 + 1)) :
    (terrainCuts T hT (n.log2 + 1) hPad).steps ≤ 22200 * anchorBudget n := by
  calc
    _ ≤ 11100 * ((n.log2 + 1 + 1) * 2 ^ (n.log2 + 1)) := prepareFlatCrossing_steps T hT _ hPad
    _ ≤ 11100 * ((n.log2 + 1 + 1) * (2 * (n + 1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (padded_width n))
    _ = _ := by unfold anchorBudget; ring

theorem prepareMeasuredCuts_within (P : Input n) (p : Fin n) (hGP : GeneralPosition P) :
    MeasuredCutsWithin 22500 (prepareMeasuredCuts P p hGP) := by
  let H := n.log2 + 1
  let hPad := (rankSize_le P p).trans Nat.lt_log2_self.le
  let terrain := prepareRayTerrain P p hGP
  let forward := terrain.out
  let reversed := reverseRankedTerrain forward
  let fGraph := prepareRayTerrain_graph P p hGP
  let rGraph := (reverseRankedTerrain_graph forward).trans (congrArg reverseRanks fGraph)
  let hF := fGraph.symm ▸ rankedTerrain_capped P p hGP
  let hR := rGraph.symm ▸ reverseRanks_capped (rankedTerrain P p hGP) (rankedTerrain_capped P p hGP)
  have hFSteps := terrainCuts_steps hF n hPad
  have hRSteps := terrainCuts_steps hR n hPad
  change (terrainCuts forward hF H hPad).steps ≤ _ at hFSteps
  change (terrainCuts reversed hR H hPad).steps ≤ _ at hRSteps
  have hTerrain : terrain.steps ≤ 192 * anchorBudget n + 4 := Nat.add_le_add_right (terrainPointTable_steps P p) _
  have hPos : 0 < anchorBudget n := Nat.mul_pos (Nat.succ_pos n) (by omega)
  refine ⟨terrainCutsWithin hF fGraph hPad, terrainCutsWithin hR rGraph hPad, ?_, ?_⟩
  · change terrain.steps + (terrainCuts forward hF H hPad).steps + 4 ≤ _
    omega
  · change (terrainCuts reversed hR H hPad).steps + 4 ≤ _
    omega

def runRayQuadCounts (P : Input n) (hGP : GeneralPosition P)
    (prepare : (p : Fin n) → Counted (AnchorDAG (sheared P) p)) : Counted (Nat × Nat) :=
  let hQ := (generalPosition_sheared_iff P).mpr hGP
  runPreparedQuadCounts P hGP prepare (fun p => prepareMeasuredCuts (sheared P) p hQ)
    (fun p => prepareMeasuredCuts (reflectX (sheared P)) p (reflectX_generalPosition _ hQ))

theorem runRayQuadCounts_correct (P : Input n) (hGP : GeneralPosition P)
    (prepare : (p : Fin n) → Counted (AnchorDAG (sheared P) p)) (hU : ∀ p, (prepare p).out.Unambiguous) :
    (runRayQuadCounts P hGP prepare).out =
      ((convexCycles (sheared P)).card, (nonconvexCycles (sheared P)).card) :=
  runPreparedQuadCounts_correct P hGP prepare hU _ _

theorem runRayQuadCounts_steps (P : Input n) (hGP : GeneralPosition P)
    (prepare : (p : Fin n) → Counted (AnchorDAG (sheared P) p)) (J : Nat)
    (hHist : (countPolygonSizes P prepare 3).steps ≤ (n + 1) * (J * anchorBudget n)) :
    (runRayQuadCounts P hGP prepare).steps ≤ (J + 48093150) * ((n + 1) * anchorBudget n) := by
  have h := runPreparedQuadCounts_steps P hGP prepare _ _ 22500 J
    (fun p => prepareMeasuredCuts_within _ p _) (fun p => prepareMeasuredCuts_within _ p _) hHist
  simpa [runRayQuadCounts, Nat.add_assoc] using h

private def transportMeasuredCuts {Q Q' : Input n} {p : Fin n} {hQ : GeneralPosition Q}
    {hQ' : GeneralPosition Q'} (he : Q = Q') (cuts : MeasuredCuts Q p hQ) : MeasuredCuts Q' p hQ' := by
  subst Q'
  exact cuts

def runRayQuadCountsMemo (P : Input n) (hGP : GeneralPosition P) (memo : {Q : Input n // Q = sheared P})
    (prepare : (p : Fin n) → Counted (AnchorDAG (sheared P) p)) : Counted (Nat × Nat) :=
  let hQ : GeneralPosition memo.val := memo.property.symm ▸ (generalPosition_sheared_iff P).mpr hGP
  let hReflect := congrArg reflectX memo.property
  runPreparedQuadCounts P hGP prepare
    (fun p => transportMeasuredCuts memo.property (prepareMeasuredCuts memo.val p hQ))
    (fun p => transportMeasuredCuts hReflect (prepareMeasuredCuts (reflectX memo.val) p (reflectX_generalPosition _ hQ)))

theorem runRayQuadCountsMemo_eq (P : Input n) (hGP : GeneralPosition P) (memo : {Q : Input n // Q = sheared P})
    (prepare : (p : Fin n) → Counted (AnchorDAG (sheared P) p)) :
    runRayQuadCountsMemo P hGP memo prepare = runRayQuadCounts P hGP prepare := by
  rcases memo with ⟨Q, hQ⟩
  subst Q
  rfl

def solveRayQuadCounts (P : Input n) (hGP : GeneralPosition P)
    (prepare : {Q : Input n // Q = sheared P} → (p : Fin n) → Counted (AnchorDAG (sheared P) p)) :
    Counted (Nat × Nat) :=
  let memo := EmptyDenseSolve.memoSheared P
  let result := runRayQuadCountsMemo P hGP memo.out (prepare memo.out)
  ⟨result.out, memo.steps + result.steps + 4⟩

theorem solveRayQuadCounts_correct (P : Input n) (hGP : GeneralPosition P)
    (prepare : {Q : Input n // Q = sheared P} → (p : Fin n) → Counted (AnchorDAG (sheared P) p))
    (hU : ∀ memo p, (prepare memo p).out.Unambiguous) :
    (solveRayQuadCounts P hGP prepare).out =
      ((convexCycles (sheared P)).card, (nonconvexCycles (sheared P)).card) := by
  simp only [solveRayQuadCounts, runRayQuadCountsMemo_eq]
  exact runRayQuadCounts_correct P hGP _ (hU _)

theorem solveRayQuadCounts_steps (P : Input n) (hGP : GeneralPosition P)
    (prepare : {Q : Input n // Q = sheared P} → (p : Fin n) → Counted (AnchorDAG (sheared P) p)) (J : Nat)
    (hHist : ∀ memo, (countPolygonSizes P (prepare memo) 3).steps ≤ (n + 1) * (J * anchorBudget n)) :
    (solveRayQuadCounts P hGP prepare).steps ≤ 64 * n * n + 16 * n + 36 +
      (J + 48093150) * ((n + 1) * anchorBudget n) := by
  have h := runRayQuadCounts_steps P hGP (prepare (EmptyDenseSolve.memoSheared P).out) J (hHist _)
  simp only [solveRayQuadCounts, runRayQuadCountsMemo_eq]
  change 64 * n * n + 16 * n + 32 + (runRayQuadCounts P hGP
    (prepare (EmptyDenseSolve.memoSheared P).out)).steps + 4 ≤ _
  omega

theorem quadHistogram_steps_within (P : Input n)
    (prepare : (p : Fin n) → Counted (AnchorDAG (sheared P) p)) (K : Nat)
    (hAnchor : ∀ p, (prepare p).steps + 64 * (prepare p).out.size +
      32 * (prepare p).out.dag.arcCount + 42 ≤ K * anchorBudget n) :
    (countPolygonSizes P prepare 3).steps ≤ (n + 1) * ((K + 10) * anchorBudget n) := by
  let fee := fun p => (prepare p).steps + 4 * (16 * (prepare p).out.size + 8 * (prepare p).out.dag.arcCount + 9) + 6
  have hFee (p : Fin n) : fee p ≤ K * anchorBudget n := by
    have he : fee p = (prepare p).steps + 64 * (prepare p).out.size + 32 * (prepare p).out.dag.arcCount + 42 := by
      unfold fee; ring
    rw [he]
    exact hAnchor p
  have hSum (ps : List (Fin n)) : (ps.map fee).sum ≤ ps.length * (K * anchorBudget n) := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      exact (Nat.add_le_add (hFee p) ih).trans_eq (Nat.add_comm ..)
  have hBound := hSum (List.finRange n)
  rw [List.length_finRange] at hBound
  have hEq := (EmptyDagSolve.countSizesFrom_spec prepare 3 (List.finRange n)).2
  change (countPolygonSizes P prepare 3).steps = ((List.finRange n).map fee).sum + 10 at hEq
  have hK : n * (K * anchorBudget n) ≤ (n + 1) * (K * anchorBudget n) := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hPos : 1 ≤ anchorBudget n := Nat.mul_pos (Nat.succ_pos _) (by omega)
  have hSmall : 10 ≤ (n + 1) * (10 * anchorBudget n) := by
    calc
      10 = 10 * 1 := by decide
      _ ≤ 10 * anchorBudget n := Nat.mul_le_mul_left 10 hPos
      _ = 1 * (10 * anchorBudget n) := (Nat.one_mul _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_pos n)
  rw [hEq, Nat.add_mul K 10 (anchorBudget n), Nat.mul_add (n + 1)]
  omega

end ConvexLean.EmptyQuadIncidence
