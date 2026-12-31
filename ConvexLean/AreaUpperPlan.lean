import ConvexLean.AreaUpperLayers
import ConvexLean.AreaPreparedBudget

/-! The measured ranked area plan with the geometric query implementation. -/
namespace ConvexLean.AreaRecurrence

open AreaBuckets (UpperHullBuilder)
open AreaTraversal (jobFee schedule scheduled_cut_index)
open Cost (Counted)
open DyadicCuts (CutFamily)

noncomputable section

variable {n k H : ℕ} {G : OrderedGraph (Fin k)}
variable (F : CutFamily G H) (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (fallback : Fin k) (test : Fin k → Fin k → Bool)
variable (builder : UpperHullBuilder) (vertex : Fin k → Fin n) (rankVertex : RankMap n)
    (hVertex : ∀ v : Fin k, rankVertex v.val = some (vertex v)) (vectors : Fin n → Point)
    (geometry : RankedGeometry vertex vectors) (size : Option Nat)

local notation "prep" => Cost.Counted.out (CutSchedule.SparseLiveAssembly.prepare F hG fallback test)

/-- Build all closures from the same prepared directory, with preparation charged by the caller. -/
def terrainUpperPlanWithGraph (graph : CutSchedule.SparseLiveAssembly.Prepared H) (hGraph : graph = prep) :
    Counted (BisectionProgram (AreaState n) n) :=
  let cache := runCache graph
  let total := graph.offsets.total
  let initial : AreaState n := Array.ofFn fun _ : Fin (layerCount size) => Array.replicate total none
  let cut := updateUpperCutWithGraph F hG fallback test builder vertex rankVertex hVertex vectors geometry size
    graph hGraph cache rfl
  ⟨⟨initial, updateLeaf graph rankVertex size, cut, finishTerrain graph size⟩,
    cache.steps + layerCount size * (4 * total + 4) + 12⟩

def terrainUpperPlan : Counted (BisectionProgram (AreaState n) n) :=
  terrainUpperPlanWithGraph F hG fallback test builder vertex rankVertex hVertex vectors geometry size prep rfl

local notation "plan" => terrainUpperPlan F hG fallback test builder vertex rankVertex hVertex vectors geometry size

theorem terrainUpperPlan_shape : (plan).out.initial.HasShape (layerCount size) (prep).offsets.total := by
  refine ⟨by simp [terrainUpperPlan, terrainUpperPlanWithGraph], ?_⟩
  intro i hi
  simp [terrainUpperPlan, terrainUpperPlanWithGraph]

theorem terrainUpperPlan_steps : (plan).steps =
    4 * 2 ^ H + 16 * (prep).runs.length + layerCount size * (4 * (prep).offsets.total + 4) + 20 := by
  simp only [terrainUpperPlan, terrainUpperPlanWithGraph, runCache_steps]
  omega

def solvePreparedUpperAnchor : Counted (Option (Prefix (Fin n))) := runAnchor H plan

def solvePreparedUpperAnchorWithGraph (graph : CutSchedule.SparseLiveAssembly.Prepared H) (hGraph : graph = prep) :
    Counted (Option (Prefix (Fin n))) :=
  runAnchor H (terrainUpperPlanWithGraph F hG fallback test builder vertex rankVertex hVertex vectors geometry size graph hGraph)

theorem solvePreparedUpperAnchorWithGraph_eq (graph : CutSchedule.SparseLiveAssembly.Prepared H) (hGraph : graph = prep) :
    solvePreparedUpperAnchorWithGraph F hG fallback test builder vertex rankVertex hVertex vectors geometry size graph hGraph =
      solvePreparedUpperAnchor F hG fallback test builder vertex rankVertex hVertex vectors geometry size := by
  cases hGraph
  rfl

theorem solvePreparedUpperAnchor_jobSteps :
    (solvePreparedUpperAnchor F hG fallback test builder vertex rankVertex hVertex vectors geometry size).steps ≤
      (plan).steps + ((schedule 0 H).map (jobFee (leafFee prep size) (upperCutFee F hG fallback test builder size))).sum +
        finishFee prep + 8 := by
  apply runAnchor_jobFees H plan
  · intro v _ st
    exact updateLeaf_steps prep rankVertex size v st
  · intro b j hJob st
    obtain ⟨cut, hBase, hHeight⟩ := scheduled_cut_index hJob
    rw [hBase, hHeight]
    exact updateUpperCut_prepared_steps F hG fallback test builder vertex rankVertex hVertex vectors geometry size cut st
  · intro st
    exact (finishTerrain_steps prep size st).le

end
end ConvexLean.AreaRecurrence
