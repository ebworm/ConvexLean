import ConvexLean.AreaUpperScheduled
import ConvexLean.AreaRankedFinish

/-! Assemble the ranked geometric area solver and certify its final score. -/
namespace ConvexLean.AreaRecurrence

open AreaBuckets (UpperHullBuilder)
open AreaTraversal (Job TerrainScore execute schedule)
open CutSchedule.SparseCutRuns (Layout Port)
open CutSchedule.SparsePortOffsets (address)
open DyadicCuts (CutFamily base)
open EmptyDagSolve (MatchesScores)

noncomputable section

variable {H n k : ℕ} {G : OrderedGraph (Fin k)}
variable (F : CutFamily G H) (hPad : k ≤ 2 ^ H) (hX : G.Capped)
    (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (fallback : Fin k) (test : Fin k → Fin k → Bool) (hTest : ∀ a b, test a b = true ↔ G.edge a b)
variable (builder : UpperHullBuilder) (vertex : Fin k → Fin n) (rankVertex : RankMap n)
    (hVertex : ∀ v : Fin k, rankVertex v.val = some (vertex v)) (vectors : Fin n → Point)
    (geometry : RankedGeometry vertex vectors) (size : Option Nat)

local notation "prep" => Cost.Counted.out (CutSchedule.SparseLiveAssembly.prepare F hG fallback test)
local notation "terrain" => preparedAssembly F hG fallback test
local notation "plan" => terrainUpperPlan F hG fallback test builder vertex rankVertex hVertex vectors geometry size

private theorem upper_initial_port_none (j : ℕ) (p : Port H) :
    getPort prep ((plan).out.initial.getD j #[]) p = none := by
  let st := (plan).out.initial
  change getPort prep (st.getD j #[]) p = none
  unfold getPort
  cases hp : address (prep).offsets p with
  | none => rfl
  | some a =>
    change (st.getD j #[]).getD a none = none
    by_cases hj : j < st.size
    · rw [← Array.getElem_eq_getD (h := hj)]
      simp only [st, terrainUpperPlan, terrainUpperPlanWithGraph, Array.getElem_ofFn, Array.getD_eq_getD_getElem?,
        Array.getElem?_replicate]
      split <;> rfl
    · simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_gt hj)]

private theorem upper_exactZero_kept (hNoVertex : ∀ rank, k ≤ rank → rankVertex rank = none)
    (hSize : ∀ t, size = some t → 3 ≤ t) (job : Job) (s : AreaState n)
    (hShape : s.HasShape (layerCount size) (prep).offsets.total) (hOld : ExactZeroArrivals F hG fallback test size s) :
    ExactZeroArrivals F hG fallback test size (execute (plan).out.leaf (plan).out.cut job s) := by
  intro hSome i
  cases size with
  | none => simp at hSome
  | some t =>
    cases job with
    | leaf rank =>
      change getPort prep ((updateLeaf prep rankVertex (some t) rank s).out.getD 0 #[]) i.physical.port = none
      by_cases hr : rank < k
      · have hj : 0 < layerCount (some t) := by have h := hSize t rfl; simp only [layerCount]; omega
        rw [scheduledLeaf_port_frame _ _ _ _ _ hj hShape (prepared_address_injective F hG fallback test)
          (prepared_address_within F hG fallback test _) (fun o ho =>
            Ne.symm (prepared_input_output_distinct F hG fallback test (v := i.rank) (w := ⟨rank, hr⟩) i.retained ho))]
        exact hOld hSome i
      · simpa only [updateLeaf, hNoVertex rank (Nat.le_of_not_gt hr)] using hOld hSome i
    | cut b h =>
      change getPort prep ((updateUpperCut F hG fallback test builder vertex rankVertex hVertex vectors geometry (some t)
        (runCache prep) rfl b h s).out.getD 0 #[]) i.physical.port = none
      rw [updateUpperCut_exact_zero]
      exact hOld hSome i

private theorem upper_history_preserve (hNoVertex : ∀ rank, k ≤ rank → rankVertex rank = none)
    (job : Job) (hJob : job ∈ schedule 0 H) (s : AreaState n) (tag : TerrainScore H)
    (hShape : s.HasShape (layerCount size) (prep).offsets.total) (hNot : tag.producer ≠ job)
    (hOld : HistoryCell.valid (C := terrain) vertex hPad vectors prep size s tag) :
    HistoryCell.valid (C := terrain) vertex hPad vectors prep size (execute (plan).out.leaf (plan).out.cut job s) tag := by
  let next := execute (plan).out.leaf (plan).out.cut job s
  have hAddr := prepared_address_injective F hG fallback test
  have hBound (p : Port H) := prepared_address_within F hG fallback test p
  cases tag with
  | input owner id j rank =>
    intro hj p hTag
    have hProducer : (p.scoreTag hPad j).producer ≠ job := by rwa [hTag]
    have hFrame : getPort prep (next.getD j #[]) p.physical.port = getPort prep (s.getD j #[]) p.physical.port := by
      cases job with
      | leaf r =>
        by_cases hr : r < k
        · apply scheduledLeaf_port_frame _ _ _ _ _ hj hShape hAddr (hBound _)
          intro o hO
          exact Ne.symm (prepared_input_output_distinct F hG fallback test (v := p.rank) (w := ⟨r, hr⟩) p.retained hO)
        · change getPort prep ((updateLeaf prep rankVertex size r s).out.getD j #[]) p.physical.port = _
          simp only [updateLeaf, hNoVertex r (Nat.le_of_not_gt hr)]
      | cut b height =>
        apply scheduledUpperCut_port_frame F hG fallback test builder vertex rankVertex hVertex vectors geometry size
          s p.physical.port hj hShape hJob
        intro r _ hB hHeight
        left
        intro hCut
        apply hProducer
        change Job.cut (base p.physical.port.cut) p.physical.port.cut.1.val = Job.cut b height
        rw [hCut, ← hB, ← hHeight]
    rw [hFrame]
    exact hOld hj p hTag
  | output owner id j rank =>
    intro hj p hTag
    have hProducer : (p.scoreTag hPad j).producer ≠ job := by rwa [hTag]
    have hFrame : getPort prep (next.getD j #[]) p.physical.port = getPort prep (s.getD j #[]) p.physical.port := by
      cases job with
      | leaf r =>
        by_cases hr : r < k
        · apply scheduledLeaf_port_frame _ _ _ _ _ hj hShape hAddr (hBound _)
          intro o hO hPort
          have he := (prepared_output_unique F hG fallback test (v := ⟨r, hr⟩) (w := p.rank)
            hO (List.mem_of_getElem? p.atIndex) hPort).1
          apply hProducer
          exact congrArg (fun a : Fin k => Job.leaf a.val) he.symm
        · change getPort prep ((updateLeaf prep rankVertex size r s).out.getD j #[]) p.physical.port = _
          simp only [updateLeaf, hNoVertex r (Nat.le_of_not_gt hr)]
      | cut b height =>
        apply scheduledUpperCut_port_frame F hG fallback test builder vertex rankVertex hVertex vectors geometry size
          s p.physical.port hj hShape hJob
        intro r hr _ _
        exact prepared_output_cannot_query F hG fallback test (v := p.rank) (List.mem_of_getElem? p.atIndex) r hr
    rw [hFrame]
    exact hOld hj p hTag

def upper_history_laws (hNoVertex : ∀ rank, k ≤ rank → rankVertex rank = none)
    (hSize : ∀ t, size = some t → 3 ≤ t) : HistoryProgramLaws terrain prep vertex hPad vectors size (plan).out where
  depends := fun u v => u.RequiredBefore v
  dependencies := fun _ _ h => h
  storageInvariant := ExactZeroArrivals F hG fallback test size
  initialShape := terrainUpperPlan_shape F hG fallback test builder vertex rankVertex hVertex vectors geometry size
  keepShape := by
    intro job _ s hShape
    cases job with
    | leaf rank => exact updateLeaf_shape prep rankVertex size rank s hShape
    | cut b height => exact updateUpperCut_shape F hG fallback test builder vertex rankVertex hVertex vectors geometry size b height s hShape
  initialInvariant := fun _ i => upper_initial_port_none F hG fallback test builder vertex rankVertex hVertex vectors geometry size 0 i.physical.port
  keepInvariant := fun job _ s hShape hOld =>
    upper_exactZero_kept F hG fallback test builder vertex rankVertex hVertex vectors geometry size hNoVertex hSize job s hShape hOld
  update := by
    intro job _ s v hShape hZero hJob hBefore
    cases job with
    | leaf rank =>
      exact prepared_leaf_history_update F hPad hX hG fallback test hTest vertex rankVertex hVertex vectors size
        rank s v hShape hJob hBefore
    | cut b height =>
      exact upper_history_cut_update F hPad hX hG fallback test hTest builder vertex rankVertex hVertex vectors geometry
        size b height s v hShape hZero hJob hBefore
  preserve := fun job hj s v hShape _ hOther hOld =>
    upper_history_preserve F hPad hG fallback test builder vertex rankVertex hVertex vectors geometry size hNoVertex job hj s v hShape hOther hOld

include hPad hX hTest in
theorem solvePreparedUpperAnchor_ranked_matches (anchor : Fin n)
    (hNoVertex : ∀ rank, k ≤ rank → rankVertex rank = none) (hSize : ∀ t, size = some t → 3 ≤ t) :
    MatchesScores ((solvePreparedUpperAnchor F hG fallback test builder vertex rankVertex hVertex vectors geometry size).out.map
      fun z => (anchor :: z.word, z.score)) (RankedCandidate G vertex anchor vectors size) := by
  let layout : Layout F hPad (prep).ports (prep).entry := CutSchedule.SparseLiveAssembly.layout F hPad hX hG fallback test hTest
  let model := CutSchedule.SparseCutRuns.connection_language F hPad hX hG false layout
  have hRows : (preparedAssembly F hG fallback test).ports.rightPorts.size = k := by
    simp [preparedAssembly, CutSchedule.SparseCutRuns.forFamily, CutSchedule.SparseLiveAssembly.prepare,
      CutSchedule.SparseLiveAssembly.prune]
  let laws := upper_history_laws F hPad hX hG fallback test hTest builder vertex rankVertex hVertex vectors geometry size hNoVertex hSize
  let states := (AreaTraversal.run (plan).out.leaf (plan).out.cut 0 H (plan).out.initial).out
  have hValid := terrainProgram_history_valid terrain prep vertex hPad vectors size (plan).out laws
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

end
end ConvexLean.AreaRecurrence
