import ConvexLean.AreaJobBudget
import ConvexLean.TerrainSparse

/-! The concrete prepared area program charges each cut's stored records
and each leaf's live ports, with no uniform-degree assumption. -/

noncomputable section

namespace ConvexLean.AreaRecurrence

open AreaBuckets (SupportBatch)
open AreaTraversal (schedule jobFee scheduledSlot scheduledSlot_base scheduled_cut_index)
open CutSchedule.SparseCutRuns (Result)
open CutSchedule.SparseLiveAssembly (Prepared)
open CutSchedule.SparsePortOffsets (slot)
open DyadicCuts (CutIndex base side)

variable {n H : Nat}

def leafFee (prep : Prepared H) (size : Option Nat) (rank : Nat) : Nat :=
  layerCount size * (88 * (prep.ports.rightPorts.getD rank []).length +
    84 * (prep.ports.leftPorts.getD rank []).length + 52) + 10

def cutFeeWithFactor (factor : Nat) (prep : Prepared H) (size : Option Nat) (b j : Nat) : Nat :=
  let r := (runCache prep).out.getD (scheduledSlot H b j) none
  let store := (r.map fun run => run.runtime.store.size).getD 0
  layerCount size * ((8 * factor + 2400) * ((2 ^ (j + 3) + 1) * (j + 4) ^ 3) + 4 * store + 16) + 14

abbrev cutFee (B : SupportBatch) := cutFeeWithFactor (H := H) B.factor

def finishFee (prep : Prepared H) : Nat :=
  24 * prep.ports.rightPorts.toList.flatten.length + 18 * prep.ports.rightPorts.size + 12

def CoversAreaCuts (prep : Prepared H) : Prop :=
  ∀ i : CutIndex H, ∃ r ∈ prep.runs, r.cut = i ∧
    (∀ s ∈ prep.runs, s.cut = r.cut → s = r) ∧ r.runtime.records.length ≤ 6 * side i

theorem solvePreparedAnchor_jobSteps (B : SupportBatch) (prep : Prepared H) (vertex : RankMap n)
    (vectors : Fin n → Point) (size : Option Nat) (hCover : CoversAreaCuts prep) :
    (solvePreparedAnchor B prep vertex vectors size).steps ≤
      (terrainPlan B prep vertex vectors size).steps +
        ((schedule 0 H).map (jobFee (leafFee prep size) (cutFee B prep size))).sum + finishFee prep + 8 := by
  apply runAnchor_jobFees H (terrainPlan B prep vertex vectors size)
  · intro v _ st
    exact updateLeaf_steps prep vertex size v st
  · intro b j hJob st
    obtain ⟨i, hBase, hHeight⟩ := scheduled_cut_index hJob
    obtain ⟨r, hr, hCut, hSame, hLen⟩ := hCover i
    rw [hBase, hHeight, ← hCut]
    have h := updateCut_prepared_steps B prep vertex vectors size r st hr hSame (hCut.symm ▸ hLen)
    change (updateCut B prep (runCache prep).out vertex vectors size (base r.cut) r.cut.1.val st).steps ≤ _
    simpa only [cutFee, cutFeeWithFactor, scheduledSlot_base, runCache_hit prep r hr hSame, Option.map_some, Option.getD_some] using h
  · intro st
    exact (finishTerrain_steps prep size st).le

theorem CoversAreaCuts.prepared {k : Nat} {G : OrderedGraph (Fin k)} (F : DyadicCuts.CutFamily G H)
    (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (fallback : Fin k) (test : Fin k → Fin k → Bool) :
    CoversAreaCuts (CutSchedule.SparseLiveAssembly.prepare F hG fallback test).out := by
  let cuts := CutSchedule.VisibleHierarchy.cutList H
  let runs := (CutSchedule.SparseCutRuns.run F.arrays cuts).out
  intro i
  let r : Result H := ⟨i, (CutSchedule.OfflineTimeTree.runCut (F.arrays i)).out⟩
  have hr : r ∈ runs := (CutSchedule.SparseCutRuns.run_mem F.arrays).mpr
    ⟨CutSchedule.VisibleHierarchy.cutList_mem i, rfl⟩
  refine ⟨r, hr, rfl, ?_, ?_⟩
  · intro s hs h
    change s ∈ runs at hs
    obtain ⟨_, he⟩ := (CutSchedule.SparseCutRuns.run_mem F.arrays).mp hs
    cases s with
    | mk j rt =>
      change j = i at h
      subst j
      exact congrArg (Result.mk i) he
  · exact (CutSchedule.SparseCutRuns.record_count F.arrays hG hr).trans_eq
      (congrArg (fun s => 6 * s) (F.side_eq i))

theorem CoversAreaCuts.terrain {k : Nat} {T : RaySearch.Terrain (Fin k)} {fallback : Fin k}
    (prep : CutSchedule.TerrainSparse.Prepared T fallback) : CoversAreaCuts prep.graph := by
  rw [prep.graph_eq]
  exact CoversAreaCuts.prepared prep.setup.family prep.setup.lastBound fallback fun a b => (prep.setup.test a b).out

end ConvexLean.AreaRecurrence
