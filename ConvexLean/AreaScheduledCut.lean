import ConvexLean.AreaPreparedCutLocal
import ConvexLean.AreaScheduledLeaf

/-! The scheduled cut discharges its live arrival update using the
finalized departures on its left side. -/

noncomputable section

namespace ConvexLean.AreaRecurrence

open AreaBuckets (SupportBatch)
open AreaTraversal (Job TerrainScore execute)
open CutSchedule.SparseCutRuns (Layout Result run_mem)
open CutSchedule.OfflineTimeTree (runCut)
open CutSchedule.SparsePortOffsets (address)
open DyadicCuts (CutFamily base)

variable {H n k : Nat} {G : OrderedGraph (Fin k)}

section Prepared

variable (B : SupportBatch) (F : CutFamily G H) (hPad : k ≤ 2 ^ H) (hX : G.Capped)
    (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (fallback : Fin k) (test : Fin k → Fin k → Bool) (hTest : ∀ a b, test a b = true ↔ G.edge a b)

local notation "planPrep" => Cost.Counted.out (CutSchedule.SparseLiveAssembly.prepare F hG fallback test)
local notation "terrain" => preparedAssembly F hG fallback test

include hX hTest in
theorem prepared_history_cut_update (vertex : Fin k → Fin n) (rankVertex : RankMap n)
    (hVertex : ∀ v : Fin k, rankVertex v.val = some (vertex v)) (vectors : Fin n → Point) (size : Option Nat)
    (b height : Nat) (s : AreaState n) (tag : TerrainScore H)
    (hShape : s.HasShape (layerCount size) (planPrep).offsets.total)
    (hZero : ExactZeroArrivals F hG fallback test size s) (hJob : tag.producer = .cut b height)
    (hBefore : ∀ u, u.RequiredBefore tag → HistoryCell.valid (C := terrain) vertex hPad vectors planPrep size s u) :
    HistoryCell.valid (C := terrain) vertex hPad vectors planPrep size
      (execute (terrainPlan B planPrep rankVertex vectors size).out.leaf
        (terrainPlan B planPrep rankVertex vectors size).out.cut (.cut b height) s) tag := by
  let P := physicalPorts terrain vertex
  let layout : Layout F hPad (planPrep).ports (planPrep).entry :=
    CutSchedule.SparseLiveAssembly.layout F hPad hX hG fallback test hTest
  cases tag with
  | output => cases hJob
  | input owner id j rank =>
    intro hj i hTag
    have hProducer := congrArg TerrainScore.producer hTag
    rw [hJob] at hProducer
    let cut := i.physical.port.cut
    let r : Result H := ⟨cut, (runCut (F.arrays cut)).out⟩
    have ⟨hBase, hHeight⟩ : base cut = b ∧ cut.1.val = height := Job.cut.inj hProducer
    by_cases hActive : (size.isSome && j == 0) = false
    · have hr : r ∈ (planPrep).runs := CutSchedule.SparseCutRuns.actual_run_mem hG fallback test cut
      have hSame : ∀ other ∈ (planPrep).runs, other.cut = r.cut → other = r := by
        intro other hOther he
        have hRuntime := (run_mem F.arrays |>.mp hOther).2
        cases other with
        | mk index stored =>
          change index = cut at he
          subst index
          change stored = (runCut (F.arrays cut)).out at hRuntime
          subst stored
          rfl
      let source := if size.isNone then j else j - 1
      have hSource : source < layerCount size := by
        by_cases hs : size.isNone = true
        · simpa only [source, if_pos hs] using hj
        · simp only [source, if_neg hs]
          omega
      let earlier := (runLayers (updateCutLayer B planPrep r rankVertex vectors size) j s).out
      let read := earlier.getD source #[]
      let write := s.getD j #[]
      let outputs := P.runtimeOutput size source
      have hTail (o : DepartingPort terrain) (vs : List (Fin n)) (ho : P.cross o i) (h : outputs o vs) :
          ∃ before, vs = before ++ [vertex o.rank] := by
        apply outputHistory_tail terrain vertex o vs
        cases size with
        | none => exact (outputHistory_any_iff terrain vertex o vs).mp h
        | some t => exact ((outputHistory_layer_iff terrain vertex source o vs).mp h).1
      have hStates (o : DepartingPort terrain) (ho : P.cross o i) :
          Best vectors (vertex o.rank) (outputs o) (getPort planPrep read o.physical.port) := by
        have hKeep := runCutLayers_port_unchanged B planPrep r rankVertex vectors size s j source o.physical.port hSource hShape
          (prepared_address_injective F hG fallback test) (prepared_address_within F hG fallback test _)
          (prepared_output_cannot_query F hG fallback test (v := o.rank) (List.mem_of_getElem? o.atIndex) r hr)
        have hOrder := prepared_cross_before F hPad hG fallback test layout vertex o i source j ho
        have hOld := hBefore (o.scoreTag hPad source) (hTag ▸ hOrder)
        change getPort planPrep read o.physical.port = getPort planPrep (s.getD source #[]) o.physical.port at hKeep
        rw [hKeep]
        exact HistoryCell.valid_output vertex hPad vectors planPrep size s o hSource hOld
      obtain ⟨a, hAddr⟩ := Option.isSome_iff_exists.mp (prepared_input_address F hG fallback test (v := i.rank) i.retained)
      have hWithin : a < write.size := (hShape.getD_size hj).symm ▸ prepared_address_within F hG fallback test _ a hAddr
      have hBest := applyPreparedCut_optimal B F hPad hX hG fallback test hTest vertex rankVertex hVertex vectors read write i outputs
        hAddr hWithin hTail hStates
      have hWords : P.runtimeInput size j i = P.InputWords outputs i := by
        funext vs
        exact propext (P.runtimeInput_step size j hActive i vs)
      change Best vectors (vertex i.rank) (P.runtimeInput size j i)
        (getPort planPrep ((updateCut B planPrep (runCache planPrep).out rankVertex vectors size b height s).out.getD j #[]) i.physical.port)
      rw [← hBase, ← hHeight, updateCut_getD B planPrep r rankVertex vectors size s hj hShape hActive hr hSame, hWords]
      exact hBest
    · cases size with
      | none => simp at hActive
      | some size =>
        have hj0 : j = 0 := by simpa using hActive
        subst j
        change Best vectors (vertex i.rank) (P.runtimeInput (some size) 0 i)
          (getPort planPrep ((updateCut B planPrep (runCache planPrep).out rankVertex vectors (some size) b height s).out.getD 0 #[])
            i.physical.port)
        rw [updateCut_exact_zero, hZero rfl i]
        simp [Best, Ports.runtimeInput]

end Prepared

end ConvexLean.AreaRecurrence
