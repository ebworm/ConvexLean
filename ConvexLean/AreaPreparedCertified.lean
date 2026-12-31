import ConvexLean.AreaScheduledCut
import ConvexLean.AreaRankedFinish

/-! Concrete history laws for the recorded sparse area plan. -/

noncomputable section

namespace ConvexLean.AreaRecurrence

open AreaBuckets (SupportBatch)
open CutSchedule.SparseCutRuns (Layout)
open DyadicCuts (CutFamily)
open EmptyDagSolve (MatchesScores)
open Projection (RightVertex TerrainClique)

variable {H k n : Nat} {G : OrderedGraph (Fin k)}

section Prepared

variable (B : SupportBatch) (F : CutFamily G H) (hPad : k ≤ 2 ^ H) (hX : G.Capped)
    (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (fallback : Fin k) (test : Fin k → Fin k → Bool) (hTest : ∀ a b, test a b = true ↔ G.edge a b)

local notation "prep" => Cost.Counted.out (CutSchedule.SparseLiveAssembly.prepare F hG fallback test)
local notation "terrain" => preparedAssembly F hG fallback test

def prepared_history_laws (vertex : Fin k → Fin n) (rankVertex : RankMap n)
    (hVertex : ∀ v : Fin k, rankVertex v.val = some (vertex v))
    (hNoVertex : ∀ rank, k ≤ rank → rankVertex rank = none) (vectors : Fin n → Point)
    (size : Option Nat) (hSize : ∀ t, size = some t → 3 ≤ t) :
    PreparedHistoryLaws B terrain prep vertex rankVertex hPad vectors size where
  depends := fun u v => u.RequiredBefore v
  dependencies := fun _ _ h => h
  storageInvariant := ExactZeroArrivals F hG fallback test size
  initialShape := terrainPlan_shape B prep rankVertex vectors size
  keepShape := by
    intro job _ s hShape
    cases job with
    | leaf rank => exact updateLeaf_shape prep rankVertex size rank s hShape
    | cut base height => exact updateCut_shape B prep _ rankVertex vectors size base height s hShape
  initialInvariant := exactZeroArrivals_initial B F hG fallback test rankVertex vectors size
  keepInvariant := fun job _ s hShape hOld =>
    exactZeroArrivals_preserved B F hG fallback test rankVertex hNoVertex vectors size hSize job s hShape hOld
  update := by
    intro job _ s v hShape hZero hJob hBefore
    cases job with
    | leaf rank =>
      exact prepared_history_leaf_update B F hPad hX hG fallback test hTest vertex rankVertex hVertex vectors size
        rank s v hShape hJob hBefore
    | cut base height =>
      exact prepared_history_cut_update B F hPad hX hG fallback test hTest vertex rankVertex hVertex vectors size
        base height s v hShape hZero hJob hBefore
  preserve := fun job hJob s v hShape _ hOther hOld =>
    prepared_history_preserve B F hPad hG fallback test vertex rankVertex hNoVertex vectors size job hJob s v hShape hOther hOld

include hPad hX hTest in
theorem solvePreparedAnchor_matches (P : Input n) (p : Fin n)
    (verts : Fin k ≃ RightVertex (sheared P) p) (hClique : ∀ word, G.Clique word ↔ TerrainClique (word.map verts))
    (rankVertex : RankMap n) (hVertex : ∀ v : Fin k, rankVertex v.val = some (verts v).val)
    (hNoVertex : ∀ rank, k ≤ rank → rankVertex rank = none) (size : Option Nat) (hSize : ∀ t, size = some t → 3 ≤ t) :
    MatchesScores ((solvePreparedAnchor B prep rankVertex (fun v => (sheared P).pt v - (sheared P).pt p) size).out.map
      fun z => (p :: z.word, z.score)) (AreaExhaustive.Represented P (sheared P) size [p]) := by
  let layout : Layout F hPad (prep).ports (prep).entry := CutSchedule.SparseLiveAssembly.layout F hPad hX hG fallback test hTest
  let model := CutSchedule.SparseCutRuns.connection_language F hPad hX hG false layout
  have hRows : (preparedAssembly F hG fallback test).ports.rightPorts.size = k := by
    simp [preparedAssembly, CutSchedule.SparseCutRuns.forFamily, CutSchedule.SparseLiveAssembly.prepare,
      CutSchedule.SparseLiveAssembly.prune]
  have hUnique (u v : Fin k) (a : CutSchedule.SparseCutRuns.AtVertex H)
      (hu : a ∈ (prep).ports.inputs u.val) (hv : a ∈ (prep).ports.inputs v.val) : u = v :=
    (prepared_input_unique F hG fallback test (v := u) (w := v) hu hv rfl).1
  exact solvePreparedAnchor_history_laws B P p terrain verts size hSize hUnique hX rfl model hClique prep rfl hRows rankVertex hPad
    (prepared_history_laws B F hPad hX hG fallback test hTest (fun v => (verts v).val) rankVertex hVertex hNoVertex _ size hSize)

include hPad hX hTest in
theorem solvePreparedAnchor_ranked_matches
    (vertex : Fin k → Fin n) (anchor : Fin n) (vectors : Fin n → Point)
    (rankVertex : RankMap n) (hVertex : ∀ v : Fin k, rankVertex v.val = some (vertex v))
    (hNoVertex : ∀ rank, k ≤ rank → rankVertex rank = none)
    (size : Option Nat) (hSize : ∀ t, size = some t → 3 ≤ t) :
    MatchesScores ((solvePreparedAnchor B prep rankVertex vectors size).out.map
      fun z => (anchor :: z.word, z.score)) (RankedCandidate G vertex anchor vectors size) := by
  let layout : Layout F hPad (prep).ports (prep).entry := CutSchedule.SparseLiveAssembly.layout F hPad hX hG fallback test hTest
  let model := CutSchedule.SparseCutRuns.connection_language F hPad hX hG false layout
  have hRows : (preparedAssembly F hG fallback test).ports.rightPorts.size = k := by
    simp [preparedAssembly, CutSchedule.SparseCutRuns.forFamily, CutSchedule.SparseLiveAssembly.prepare,
      CutSchedule.SparseLiveAssembly.prune]
  let laws := prepared_history_laws B F hPad hX hG fallback test hTest vertex rankVertex hVertex hNoVertex vectors size hSize
  let plan := (terrainPlan B prep rankVertex vectors size).out
  let states := (AreaTraversal.run plan.leaf plan.cut 0 H plan.initial).out
  have hValid := terrainRun_history_valid B terrain prep vertex rankVertex hPad vectors size laws
  have hPositive : 0 < layerCount size := by
    cases size with
    | none => decide
    | some t =>
      have ht := hSize t rfl
      simp only [layerCount]
      omega
  exact finishTerrain_ranked terrain vertex anchor vectors size hSize hX rfl model prep rfl hRows states
    (fun i => HistoryCell.valid_input vertex hPad vectors prep size states i (by omega)
      (hValid (i.scoreTag hPad (layerCount size - 1))))

end Prepared

end ConvexLean.AreaRecurrence
