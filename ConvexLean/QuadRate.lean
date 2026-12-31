import ConvexLean.QuadStops
import ConvexLean.VisibleReachSum

/-! The measured quadrilateral composition charges the cut providers,
each visibility sweep, the stop tables, and the final histogram separately. -/

noncomputable section

namespace ConvexLean.EmptyQuadIncidence

open Cost (Counted)
open Projection (GeneralPosition RightVertex rankLookup)
open CutSchedule
open EmptyDagSolve (AnchorDAG countPolygonSizes)
open scoped BigOperators

variable {n m : Nat}

def anchorBudget (n : Nat) : Nat := (n + 1) * (n.log2 + 2)

structure CutsWithin {G : OrderedGraph (Fin m)} (n : Nat) (cuts : VisibilityCuts G) : Prop where
  depth : cuts.height ≤ n.log2 + 1
  width : 2 ^ cuts.height ≤ 2 * (n + 1)
  boundedR : ∀ i x r, x < (cuts.tables i).side → (cuts.tables i).r x = some r → r < (cuts.tables i).side

private theorem anchorBudget_ge (n : Nat) : n + 1 ≤ anchorBudget n := by
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem sweepWithin {G : OrderedGraph (Fin m)} (hG : G.Capped) {n : Nat} (cuts : VisibilityCuts G)
    (hCuts : CutsWithin n cuts) (first : Fin m → Fin m) :
    (VisibleHierarchy.run cuts.tables first).steps ≤ 12000000 * anchorBudget n := by
  calc
    _ ≤ 6000000 * ((cuts.height + 1) * 2 ^ cuts.height) :=
      VisibleReachSum.run_steps hG cuts.padded cuts.tables first cuts.sideSize cuts.models hCuts.boundedR
    _ ≤ 6000000 * ((n.log2 + 2) * (2 * (n + 1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (by have h := hCuts.depth; omega) hCuts.width)
    _ = _ := by unfold anchorBudget; ring

private theorem lookupWithin (P : Input n) (p : Fin n) :
    (rankLookup P p).steps ≤ 200 * anchorBudget n := by
  have h₀ := Projection.rankLookup_steps_log P p
  have h₁ : 128 * (n.log2 + 2) * max 1 n ≤ 128 * anchorBudget n := by
    calc
      _ ≤ 128 * (n.log2 + 2) * (n + 1) := Nat.mul_le_mul_left _ (max_le (by omega) (by omega))
      _ = _ := by unfold anchorBudget; ring
  have h₂ := anchorBudget_ge n
  omega

private theorem stopsWithin (P : Input n) (p : Fin n) (hGP : GeneralPosition P) :
    (computeRankStops P p hGP).steps ≤ 500 * anchorBudget n := by
  have h₀ := computeRankStops_steps_log P p hGP
  have h₁ : 256 * (n.log2 + 2) * max 1 n ≤ 256 * anchorBudget n := by
    calc
      _ ≤ 256 * (n.log2 + 2) * (n + 1) := Nat.mul_le_mul_left _ (max_le (by omega) (by omega))
      _ = _ := by unfold anchorBudget; ring
  have h₂ := anchorBudget_ge n
  omega

private theorem rankedRowsWithin {G : OrderedGraph (Fin m)} (hG : G.Capped)
    (forward : VisibilityCuts G) (backward : VisibilityCuts (reverseRanks G))
    (hF : CutsWithin n forward) (hB : CutsWithin n backward) (previous next : Fin m → Option (Fin m)) :
    (runRankedRows G forward backward previous next).steps ≤ 24000000 * anchorBudget n + 4 := by
  have h₁ := sweepWithin hG forward hF (fun y => lowerRank y (previous y))
  have h₂ := sweepWithin (reverseRanks_capped G hG) backward hB (fun y => lowerRank y ((next y.rev).map Fin.rev))
  simp only [runRankedRows]
  omega

theorem fullRowWithin (P : Input n) (p : Fin n) (hGP : GeneralPosition P) (cuts : MeasuredCuts P p hGP)
    (hF : CutsWithin n cuts.forward.out) (hB : CutsWithin n cuts.reversed.out) :
    (assembleFullRow P p hGP cuts.forward cuts.reversed).steps ≤
      cuts.forward.steps + cuts.reversed.steps + 24001000 * anchorBudget n := by
  have h₁ := rankedRowsWithin (CutDAGAdapter.rankedTerrain_capped P p hGP) _ _ hF hB (fun _ => none) (fun _ => none)
  have h₂ := lookupWithin P p
  have h₃ := anchorBudget_ge n
  simp only [assembleFullRow, unpackRankedRows]
  omega

theorem boundedRowWithin (P : Input n) (p : Fin n) (hGP : GeneralPosition P)
    (cuts : MeasuredCuts (reflectX P) p (reflectX_generalPosition P hGP))
    (hF : CutsWithin n cuts.forward.out) (hB : CutsWithin n cuts.reversed.out) :
    (assembleBoundedRow P p hGP cuts.forward cuts.reversed
      (computeRankStops (reflectX P) p (reflectX_generalPosition P hGP))).steps ≤
      cuts.forward.steps + cuts.reversed.steps + 24002000 * anchorBudget n := by
  let hGP' := reflectX_generalPosition P hGP
  let stops := computeRankStops (reflectX P) p hGP'
  have h₁ := rankedRowsWithin (CutDAGAdapter.rankedTerrain_capped (reflectX P) p hGP') _ _ hF hB
    stops.out.previous stops.out.next
  have h₂ := lookupWithin (reflectX P) p
  have h₃ := anchorBudget_ge n
  have h₄ : stops.steps ≤ 500 * anchorBudget n := stopsWithin (reflectX P) p hGP'
  change (assembleBoundedRow P p hGP cuts.forward cuts.reversed stops).steps ≤ _
  simp only [assembleBoundedRow, unpackRankedRows]
  omega

structure MeasuredCutsWithin {Q : Input n} {p : Fin n} {hGP : GeneralPosition Q}
    (K : Nat) (cuts : MeasuredCuts Q p hGP) : Prop where
  forward : CutsWithin n cuts.forward.out
  reversed : CutsWithin n cuts.reversed.out
  forwardSteps : cuts.forward.steps ≤ K * anchorBudget n
  reversedSteps : cuts.reversed.steps ≤ K * anchorBudget n

def runPreparedQuadCounts (P : Input n) (hGP : GeneralPosition P)
    (prepare : (p : Fin n) → Counted (AnchorDAG (sheared P) p))
    (full : ∀ p, MeasuredCuts (sheared P) p ((generalPosition_sheared_iff P).mpr hGP))
    (bounded : ∀ p, MeasuredCuts (reflectX (sheared P)) p
      (reflectX_generalPosition (sheared P) ((generalPosition_sheared_iff P).mpr hGP))) : Counted (Nat × Nat) :=
  let hQ := (generalPosition_sheared_iff P).mpr hGP
  let visibility := assembleVisibilityTables (sheared P) hQ full bounded
    (fun p => computeRankStops (reflectX (sheared P)) p (reflectX_generalPosition (sheared P) hQ))
  runFromVisibility P prepare visibility

theorem runPreparedQuadCounts_correct (P : Input n) (hGP : GeneralPosition P)
    (prepare : (p : Fin n) → Counted (AnchorDAG (sheared P) p))
    (hU : ∀ p, (prepare p).out.Unambiguous)
    (full : ∀ p, MeasuredCuts (sheared P) p ((generalPosition_sheared_iff P).mpr hGP))
    (bounded : ∀ p, MeasuredCuts (reflectX (sheared P)) p
      (reflectX_generalPosition (sheared P) ((generalPosition_sheared_iff P).mpr hGP))) :
    (runPreparedQuadCounts P hGP prepare full bounded).out =
      ((convexCycles (sheared P)).card, (nonconvexCycles (sheared P)).card) :=
  count_with_computed_stops_correct P hGP prepare hU full bounded

private theorem sum_anchor_bound (f : Fin n → Nat) (bound : Nat) (hf : ∀ p, f p ≤ bound) :
    ((List.finRange n).map f).sum ≤ (n + 1) * bound := by
  have hAll : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by ext p; simp
  rw [← List.sum_toFinset _ (List.nodup_finRange n), hAll]
  calc
    _ ≤ ∑ _ : Fin n, bound := Finset.sum_le_sum (fun p _ => hf p)
    _ = n * bound := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem runPreparedQuadCounts_steps (P : Input n) (hGP : GeneralPosition P)
    (prepare : (p : Fin n) → Counted (AnchorDAG (sheared P) p))
    (full : ∀ p, MeasuredCuts (sheared P) p ((generalPosition_sheared_iff P).mpr hGP))
    (bounded : ∀ p, MeasuredCuts (reflectX (sheared P)) p
      (reflectX_generalPosition (sheared P) ((generalPosition_sheared_iff P).mpr hGP)))
    (K J : Nat) (hFull : ∀ p, MeasuredCutsWithin K (full p)) (hBounded : ∀ p, MeasuredCutsWithin K (bounded p))
    (hHist : (countPolygonSizes P prepare 3).steps ≤ (n + 1) * (J * anchorBudget n)) :
    (runPreparedQuadCounts P hGP prepare full bounded).steps ≤
      (J + 4 * K + 48003150) * ((n + 1) * anchorBudget n) := by
  let hQ := (generalPosition_sheared_iff P).mpr hGP
  let stops := fun p => computeRankStops (reflectX (sheared P)) p (reflectX_generalPosition (sheared P) hQ)
  have hF := sum_anchor_bound (fun p => (assembleFullRow (sheared P) p hQ
      (full p).forward (full p).reversed).steps) ((K + K + 24001000) * anchorBudget n) (fun p => by
    have h := fullRowWithin (sheared P) p hQ (full p) (hFull p).forward (hFull p).reversed
    have h₁ := (hFull p).forwardSteps
    have h₂ := (hFull p).reversedSteps
    simp only [Nat.add_mul]
    omega)
  have hB := sum_anchor_bound (fun p => (assembleBoundedRow (sheared P) p hQ
      (bounded p).forward (bounded p).reversed (stops p)).steps) ((K + K + 24002000) * anchorBudget n) (fun p => by
    have h := boundedRowWithin (sheared P) p hQ (bounded p) (hBounded p).forward (hBounded p).reversed
    have h₁ := (hBounded p).forwardSteps
    have h₂ := (hBounded p).reversedSteps
    simp only [Nat.add_mul, stops]
    omega)
  have hQd : n * n ≤ (n + 1) * anchorBudget n :=
    Nat.mul_le_mul (by omega) (by have h := anchorBudget_ge n; omega)
  have hLn : n + 1 ≤ (n + 1) * anchorBudget n :=
    Nat.le_mul_of_pos_right _ (by have h := anchorBudget_ge n; omega)
  have hOver : 36 * n * n + 48 * n + 46 ≤ 150 * ((n + 1) * anchorBudget n) := by
    rw [Nat.mul_assoc]
    omega
  change (runFromVisibility P prepare (assembleVisibilityTables (sheared P) hQ full bounded stops)).steps ≤ _
  rw [runFromVisibility_steps, assembleVisibilityTables_steps]
  calc
    _ ≤ (n + 1) * (J * anchorBudget n) + (n + 1) * ((K + K + 24001000) * anchorBudget n) +
      (n + 1) * ((K + K + 24002000) * anchorBudget n) + 150 * ((n + 1) * anchorBudget n) := by omega
    _ = _ := by ring

end ConvexLean.EmptyQuadIncidence
