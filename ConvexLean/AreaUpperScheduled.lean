import ConvexLean.AreaUpperPlan
import ConvexLean.AreaScheduledLeaf

/-! The ranked geometric cut consumes exactly the finalized departure histories. -/
namespace ConvexLean.AreaRecurrence

open AreaBuckets (UpperHullBuilder)
open AreaTraversal (Job TerrainScore schedule scheduled_cut_index)
open CutSchedule.SparseCutRuns (Layout Port Result actual_run_mem)
open CutSchedule.OfflineTimeTree (runCut)
open CutSchedule.SparsePortOffsets (address)
open DyadicCuts (CutFamily base)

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
local notation "upperUpdate" => updateUpperCut F hG fallback test builder vertex rankVertex hVertex vectors geometry size (runCache prep) rfl

include hX hTest in
theorem upper_history_cut_update (b height : ℕ) (s : AreaState n) (tag : TerrainScore H)
    (hShape : s.HasShape (layerCount size) (prep).offsets.total)
    (hZero : ExactZeroArrivals F hG fallback test size s) (hJob : tag.producer = .cut b height)
    (hBefore : ∀ u, u.RequiredBefore tag → HistoryCell.valid (C := terrain) vertex hPad vectors prep size s u) :
    HistoryCell.valid (C := terrain) vertex hPad vectors prep size (upperUpdate b height s).out tag := by
  let P := physicalPorts terrain vertex
  let layout : Layout F hPad (prep).ports (prep).entry := CutSchedule.SparseLiveAssembly.layout F hPad hX hG fallback test hTest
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
    · have hr : r ∈ (prep).runs := actual_run_mem hG fallback test cut
      let source := if size.isNone then j else j - 1
      have hSource : source < layerCount size := by
        by_cases hs : size.isNone = true
        · simpa only [source, ite_eq_left hs] using hj
        · simp only [source, ite_eq_right hs]
          omega
      let earlier := (runLayers (updateUpperCutLayer F hG fallback test builder vertex rankVertex hVertex vectors geometry
        size r rfl) j s).out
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
          Best vectors (vertex o.rank) (outputs o) (getPort prep read o.physical.port) := by
        have hKeep := runUpperCutLayers_port_unchanged F hG fallback test builder vertex rankVertex hVertex vectors geometry
          size r rfl s j source o.physical.port hSource hShape
          (prepared_output_cannot_query F hG fallback test (v := o.rank) (List.mem_of_getElem? o.atIndex) r hr)
        have hOrder := prepared_cross_before F hPad hG fallback test layout vertex o i source j ho
        have hOld := hBefore (o.scoreTag hPad source) (hTag ▸ hOrder)
        change getPort prep read o.physical.port = getPort prep (s.getD source #[]) o.physical.port at hKeep
        rw [hKeep]
        exact HistoryCell.valid_output vertex hPad vectors prep size s o hSource hOld
      obtain ⟨a, hAddr⟩ := Option.isSome_iff_exists.mp (prepared_input_address F hG fallback test (v := i.rank) i.retained)
      have hWithin : a < write.size := (hShape.getD_size hj).symm ▸ prepared_address_within F hG fallback test _ a hAddr
      have hBest := applyPreparedUpperCut_optimal F hPad hX hG fallback test hTest builder vertex rankVertex hVertex vectors
        geometry read write i outputs hAddr hWithin hTail hStates
      have hWords : P.runtimeInput size j i = P.InputWords outputs i := by
        funext vs
        exact propext (P.runtimeInput_step size j hActive i vs)
      change Best vectors (vertex i.rank) (P.runtimeInput size j i)
        (getPort prep ((upperUpdate b height s).out.getD j #[]) i.physical.port)
      rw [← hBase, ← hHeight, updateUpperCut_getD F hG fallback test builder vertex rankVertex hVertex vectors geometry size
        cut s hj hShape hActive, hWords]
      exact hBest
    · cases size with
      | none => simp at hActive
      | some t =>
        have hj0 : j = 0 := by simpa using hActive
        subst j
        change Best vectors (vertex i.rank) (P.runtimeInput (some t) 0 i)
          (getPort prep ((updateUpperCut F hG fallback test builder vertex rankVertex hVertex vectors geometry (some t)
            (runCache prep) rfl b height s).out.getD 0 #[]) i.physical.port)
        rw [updateUpperCut_exact_zero, hZero rfl i]
        simp [Best, Ports.runtimeInput]

theorem scheduledUpperCut_port_frame (s : AreaState n) (p : Port H) {j b height : ℕ}
    (hj : j < layerCount size) (hShape : s.HasShape (layerCount size) (prep).offsets.total)
    (hJob : Job.cut b height ∈ schedule 0 H)
    (hOther : ∀ r ∈ (prep).runs, b = base r.cut → height = r.cut.1.val →
      p.cut ≠ r.cut ∨ ∀ y lo hi, (.query y lo hi, some p.id) ∉ r.runtime.records) :
    getPort prep ((upperUpdate b height s).out.getD j #[]) p = getPort prep (s.getD j #[]) p := by
  obtain ⟨cut, hb, hHeight⟩ := scheduled_cut_index hJob
  let r : Result H := ⟨cut, (runCut (F.arrays cut)).out⟩
  have hR := hOther r (actual_run_mem hG fallback test cut) hb hHeight
  rw [hb, hHeight, updateUpperCut_prepared F hG fallback test builder vertex rankVertex hVertex vectors geometry size cut s]
  exact runUpperCutLayers_port_unchanged F hG fallback test builder vertex rankVertex hVertex vectors geometry size
    r rfl s _ j p hj hShape hR

end
end ConvexLean.AreaRecurrence
