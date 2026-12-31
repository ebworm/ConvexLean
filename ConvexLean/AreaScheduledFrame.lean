import ConvexLean.AreaLocalCertificate
import ConvexLean.AreaPreparedBudget

/-! Off-target cells persist across the actual traversal jobs. Cut-index
routing and physical record types make the frame conditions explicit. -/

namespace ConvexLean.AreaRecurrence

open AreaBuckets (SupportBatch)
open AreaTraversal (Job TerrainScore execute schedule scheduled_cut_index)
open CutSchedule.SparseCutRuns (Port Result)
open CutSchedule.SparseLiveAssembly (Prepared)
open CutSchedule.SparsePortOffsets (address)
open DyadicCuts (CutFamily base side)

variable {H n k : Nat} {G : OrderedGraph (Fin k)}

theorem scheduledCut_port_frame (B : SupportBatch) (prep : Prepared H) (rankVertex : RankMap n)
    (vectors : Fin n → Point) (size : Option Nat) (s : AreaState n) (p : Port H) {j b height : Nat}
    (hj : j < layerCount size) (hShape : s.HasShape (layerCount size) prep.offsets.total)
    (hCover : CoversAreaCuts prep) (hJob : Job.cut b height ∈ schedule 0 H)
    (hAddress : ∀ (p q : Port H) a, address prep.offsets p = some a → address prep.offsets q = some a → p = q)
    (hWithin : ∀ a, address prep.offsets p = some a → a < prep.offsets.total)
    (hOther : ∀ r ∈ prep.runs, b = base r.cut → height = r.cut.1.val →
      p.cut ≠ r.cut ∨ ∀ y lo hi, (.query y lo hi, some p.id) ∉ r.runtime.records) :
    getPort prep ((updateCut B prep (runCache prep).out rankVertex vectors size b height s).out.getD j #[]) p =
      getPort prep (s.getD j #[]) p := by
  obtain ⟨cut, hb, hHeight⟩ := scheduled_cut_index hJob
  obtain ⟨r, hr, hCut, hSame, _⟩ := hCover cut
  have hR := hOther r hr (hb.trans (congrArg base hCut).symm)
    (hHeight.trans (congrArg (fun c : DyadicCuts.CutIndex H => c.1.val) hCut).symm)
  rw [hb, hHeight, ← hCut, updateCut_prepared B prep rankVertex vectors size r s hr hSame]
  exact runCutLayers_port_unchanged B prep r rankVertex vectors size s _ j p hj hShape hAddress hWithin hR

theorem scheduledLeaf_port_frame (prep : Prepared H) (rankVertex : RankMap n) (size : Option Nat)
    (s : AreaState n) (p : Port H) {j rank : Nat} (hj : j < layerCount size)
    (hShape : s.HasShape (layerCount size) prep.offsets.total)
    (hAddress : ∀ (p q : Port H) a, address prep.offsets p = some a → address prep.offsets q = some a → p = q)
    (hWithin : ∀ a, address prep.offsets p = some a → a < prep.offsets.total)
    (hAbsent : ∀ o ∈ prep.ports.leftPorts.getD rank [], o.port ≠ p) :
    getPort prep ((updateLeaf prep rankVertex size rank s).out.getD j #[]) p = getPort prep (s.getD j #[]) p := by
  cases hRank : rankVertex rank with
  | none => simp only [updateLeaf, hRank]
  | some v =>
    simp only [updateLeaf, hRank]
    exact runLeafLayers_port_unchanged prep rank v size s _ j p hj hShape hAddress hWithin hAbsent

section Prepared

variable (B : SupportBatch) (F : CutFamily G H) (hPad : k ≤ 2 ^ H)
    (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (fallback : Fin k) (test : Fin k → Fin k → Bool)

local notation "planPrep" => Cost.Counted.out (CutSchedule.SparseLiveAssembly.prepare F hG fallback test)
local notation "terrain" => preparedAssembly F hG fallback test

def ExactZeroArrivals (size : Option Nat) (s : AreaState n) : Prop :=
  size.isSome = true → ∀ i : ArrivingPort terrain, getPort planPrep (s.getD 0 #[]) i.physical.port = none

theorem exactZeroArrivals_initial (rankVertex : RankMap n) (vectors : Fin n → Point) (size : Option Nat) :
    ExactZeroArrivals F hG fallback test size (terrainPlan B planPrep rankVertex vectors size).out.initial :=
  fun _ i => initial_port_none B planPrep rankVertex vectors size 0 i.physical.port

theorem exactZeroArrivals_preserved (rankVertex : RankMap n) (hNoVertex : ∀ rank, k ≤ rank → rankVertex rank = none)
    (vectors : Fin n → Point) (size : Option Nat) (hSize : ∀ t, size = some t → 3 ≤ t)
    (job : Job) (s : AreaState n) (hShape : s.HasShape (layerCount size) (planPrep).offsets.total)
    (hOld : ExactZeroArrivals F hG fallback test size s) :
    ExactZeroArrivals F hG fallback test size
      (execute (terrainPlan B planPrep rankVertex vectors size).out.leaf
        (terrainPlan B planPrep rankVertex vectors size).out.cut job s) := by
  intro hSome i
  cases size with
  | none => simp at hSome
  | some size =>
    cases job with
    | leaf rank =>
      change getPort planPrep ((updateLeaf planPrep rankVertex (some size) rank s).out.getD 0 #[]) i.physical.port = none
      by_cases hr : rank < k
      · have hj : 0 < layerCount (some size) := by have h := hSize size rfl; simp only [layerCount]; omega
        rw [scheduledLeaf_port_frame _ _ _ _ _ hj hShape (prepared_address_injective F hG fallback test)
          (prepared_address_within F hG fallback test _) (fun o ho =>
            Ne.symm (prepared_input_output_distinct F hG fallback test (v := i.rank) (w := ⟨rank, hr⟩) i.retained ho))]
        exact hOld hSome i
      · simpa only [updateLeaf, hNoVertex rank (Nat.le_of_not_gt hr)] using hOld hSome i
    | cut b h =>
      change getPort planPrep ((updateCut B planPrep (runCache planPrep).out rankVertex vectors (some size) b h s).out.getD 0 #[])
        i.physical.port = none
      rw [updateCut_exact_zero]
      exact hOld hSome i

theorem prepared_history_preserve (vertex : Fin k → Fin n) (rankVertex : RankMap n)
    (hNoVertex : ∀ rank, k ≤ rank → rankVertex rank = none) (vectors : Fin n → Point) (size : Option Nat)
    (job : Job) (hJob : job ∈ schedule 0 H) (s : AreaState n) (tag : TerrainScore H)
    (hShape : s.HasShape (layerCount size) (planPrep).offsets.total) (hNot : tag.producer ≠ job)
    (hOld : HistoryCell.valid (C := terrain) vertex hPad vectors planPrep size s tag) :
    HistoryCell.valid (C := terrain) vertex hPad vectors planPrep size
      (execute (terrainPlan B planPrep rankVertex vectors size).out.leaf
        (terrainPlan B planPrep rankVertex vectors size).out.cut job s) tag := by
  let next := execute (terrainPlan B planPrep rankVertex vectors size).out.leaf
    (terrainPlan B planPrep rankVertex vectors size).out.cut job s
  have hCover := CoversAreaCuts.prepared F hG fallback test
  have hAddr := prepared_address_injective F hG fallback test
  have hBound (p : Port H) := prepared_address_within F hG fallback test p
  cases tag with
  | input owner id j rank =>
    intro hj p hTag
    have hProducer : (p.scoreTag hPad j).producer ≠ job := by rwa [hTag]
    have hFrame : getPort planPrep (next.getD j #[]) p.physical.port = getPort planPrep (s.getD j #[]) p.physical.port := by
      cases job with
      | leaf r =>
        by_cases hr : r < k
        · apply scheduledLeaf_port_frame _ _ _ _ _ hj hShape hAddr (hBound _)
          intro o hO
          exact Ne.symm (prepared_input_output_distinct F hG fallback test (v := p.rank) (w := ⟨r, hr⟩) p.retained hO)
        · change getPort planPrep ((updateLeaf planPrep rankVertex size r s).out.getD j #[]) p.physical.port = _
          simp only [updateLeaf, hNoVertex r (Nat.le_of_not_gt hr)]
      | cut b height =>
        apply scheduledCut_port_frame _ _ _ _ _ _ _ hj hShape hCover hJob hAddr (hBound _)
        intro r hr hB hHeight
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
    have hFrame : getPort planPrep (next.getD j #[]) p.physical.port = getPort planPrep (s.getD j #[]) p.physical.port := by
      cases job with
      | leaf r =>
        by_cases hr : r < k
        · apply scheduledLeaf_port_frame _ _ _ _ _ hj hShape hAddr (hBound _)
          intro o hO hPort
          have he := (prepared_output_unique F hG fallback test (v := ⟨r, hr⟩) (w := p.rank)
            hO (List.mem_of_getElem? p.atIndex) hPort).1
          apply hProducer
          exact congrArg (fun a : Fin k => Job.leaf a.val) he.symm
        · change getPort planPrep ((updateLeaf planPrep rankVertex size r s).out.getD j #[]) p.physical.port = _
          simp only [updateLeaf, hNoVertex r (Nat.le_of_not_gt hr)]
      | cut b height =>
        apply scheduledCut_port_frame _ _ _ _ _ _ _ hj hShape hCover hJob hAddr (hBound _)
        intro r hr _ _
        exact prepared_output_cannot_query F hG fallback test (v := p.rank) (List.mem_of_getElem? p.atIndex) r hr
    rw [hFrame]
    exact hOld hj p hTag

end Prepared

end ConvexLean.AreaRecurrence
