import ConvexLean.AreaScheduledFrame

/-! The scheduled leaf discharges its score-cell update from finalized
compatible input histories. -/

noncomputable section

namespace ConvexLean.AreaRecurrence

open AreaBuckets (SupportBatch)
open AreaTraversal (Job TerrainScore execute)
open CutSchedule.SparseCutRuns (Layout)
open CutSchedule.SparsePortOffsets (address)
open DyadicCuts (CutFamily)

variable {H n k : Nat} {G : OrderedGraph (Fin k)}

section Prepared

variable (B : SupportBatch) (F : CutFamily G H) (hPad : k ≤ 2 ^ H) (hX : G.Capped)
    (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (fallback : Fin k) (test : Fin k → Fin k → Bool) (hTest : ∀ a b, test a b = true ↔ G.edge a b)

local notation "planPrep" => Cost.Counted.out (CutSchedule.SparseLiveAssembly.prepare F hG fallback test)
local notation "terrain" => preparedAssembly F hG fallback test

include hX hTest in
theorem prepared_leaf_history_update (vertex : Fin k → Fin n) (rankVertex : RankMap n)
    (hVertex : ∀ v : Fin k, rankVertex v.val = some (vertex v)) (vectors : Fin n → Point) (size : Option Nat)
    (rank : Nat) (s : AreaState n) (tag : TerrainScore H)
    (hShape : s.HasShape (layerCount size) (planPrep).offsets.total) (hJob : tag.producer = .leaf rank)
    (hBefore : ∀ u, u.RequiredBefore tag → HistoryCell.valid (C := terrain) vertex hPad vectors planPrep size s u) :
    HistoryCell.valid (C := terrain) vertex hPad vectors planPrep size
      (updateLeaf planPrep rankVertex size rank s).out tag := by
  let P := physicalPorts terrain vertex
  let mates := (CutSchedule.SparseLivePorts.makeAll F.arrays hG).out
  let layout : Layout F hPad (planPrep).ports (planPrep).entry :=
    CutSchedule.SparseLiveAssembly.layout F hPad hX hG fallback test hTest
  cases tag with
  | input => cases hJob
  | output owner id j atRank =>
    intro hj o hTag
    have hRank : o.rank.val = rank := by
      have hProducer := congrArg TerrainScore.producer hTag
      rw [hJob] at hProducer
      exact Job.leaf.inj hProducer
    let compatible := fun p => p ∈ (planPrep).ports.rightPorts.getD o.rank.val [] ∧
      G.edge (CutSchedule.SparseLiveAssembly.inputRank fallback mates p)
        (CutSchedule.SparseLiveAssembly.outputRank fallback mates o.physical)
    let words := fun p vs => ∃ i : ArrivingPort terrain, i.physical = p ∧ i.rank = o.rank ∧ P.runtimeInput size j i vs
    have hCompat (p : CutSchedule.SparseCutRuns.AtVertex H) (hp : p ∈ (planPrep).ports.rightPorts.getD o.rank.val []) :
        compatible p ↔ ∃ entry ≤ o.index.val, (planPrep).entry o.rank.val p.port = some entry := by
      obtain ⟨entry, hEntry, hCorrect⟩ := CutSchedule.SparseLiveAssembly.entry_is_first F hPad hX hG fallback test hTest o.rank hp
      have hEdge := (hCorrect.2 o.index.val o.physical o.atIndex).symm.trans (hTest _ _)
      constructor
      · intro he
        exact ⟨entry, hEdge.mpr he.2, hEntry⟩
      · rintro ⟨e, he, hE⟩
        obtain rfl : entry = e := Option.some.inj (hEntry.symm.trans hE)
        exact ⟨hp, hEdge.mp he⟩
    have hStates : ∀ p, compatible p → Best vectors (vertex o.rank) (words p) (getPort planPrep (s.getD j #[]) p.port) := by
      intro p hp
      let i : ArrivingPort terrain := ⟨o.rank, p, hp.1⟩
      have hMatch : P.localMatch i o := ⟨rfl, (hCompat p hp.1).mp hp⟩
      have hOrder := prepared_local_before F hPad hG fallback test layout vertex i o j j hMatch
      have hValid := hBefore (i.scoreTag hPad j) (hTag ▸ hOrder)
      have hI := HistoryCell.valid_input vertex hPad vectors planPrep size s i hj hValid
      suffices he : words p = P.runtimeInput size j i by simpa only [he, i] using hI
      funext vs
      apply propext
      constructor
      · rintro ⟨⟨atRank, port, hp'⟩, he, hr, hVs⟩
        change port = p at he
        change atRank = o.rank at hr
        subst port atRank
        exact hVs
      · intro hVs
        exact ⟨i, rfl, rfl, hVs⟩
    have hPort := List.mem_of_getElem? o.atIndex
    have hAddress := prepared_output_address F hG fallback test (v := o.rank) hPort
    obtain ⟨a, hAddr⟩ := Option.isSome_iff_exists.mp hAddress
    have hWithin : a < (s.getD j #[]).size := (hShape.getD_size hj).symm ▸
      prepared_address_within F hG fallback test o.physical.port a hAddr
    have hLeaf := applyLeaf_prepared_optimal F hPad hX hG fallback test hTest o.rank (vertex o.rank) vectors
      (s.getD j #[]) (size.isNone || j == 0) words o.physical hPort hStates a hAddr hWithin
    have hLocalWords : P.runtimeOutput size j o =
        (fun vs => ((size.isNone || j == 0) = true ∧ vs = [vertex o.rank]) ∨ ∃ p, compatible p ∧ words p vs) := by
      funext vs
      apply propext
      rw [P.runtimeOutput_step size j o vs]
      constructor
      · rintro (h | ⟨i, ⟨hRank, hEntry⟩, hVs⟩)
        · exact Or.inl h
        · have hr := congrArg Fin.val hRank
          have hi : i.physical ∈ (planPrep).ports.rightPorts.getD i.rank.val [] := i.retained
          rw [hr] at hi
          change (∃ entry ≤ o.index.val, (planPrep).entry i.rank.val i.physical.port = some entry) at hEntry
          rw [hr] at hEntry
          exact Or.inr ⟨i.physical, (hCompat i.physical hi).mpr hEntry, i, rfl, hRank, hVs⟩
      · rintro (h | ⟨p, hp, i, hp', hRank, hVs⟩)
        · exact Or.inl h
        · have hEntry := (hCompat p hp.1).mp hp
          refine Or.inr ⟨i, ⟨hRank, ?_⟩, hVs⟩
          change ∃ entry ≤ o.index.val, (planPrep).entry i.rank.val i.physical.port = some entry
          rw [hRank, hp']
          exact hEntry
    change Best vectors (vertex o.rank) (P.runtimeOutput size j o)
      (getPort planPrep ((updateLeaf planPrep rankVertex size rank s).out.getD j #[]) o.physical.port)
    rw [← hRank, updateLeaf_getD planPrep rankVertex size (hVertex o.rank) s hj hShape, hLocalWords]
    exact hLeaf

include hX hTest in
theorem prepared_history_leaf_update (vertex : Fin k → Fin n) (rankVertex : RankMap n)
    (hVertex : ∀ v : Fin k, rankVertex v.val = some (vertex v)) (vectors : Fin n → Point) (size : Option Nat)
    (rank : Nat) (s : AreaState n) (tag : TerrainScore H)
    (hShape : s.HasShape (layerCount size) (planPrep).offsets.total) (hJob : tag.producer = .leaf rank)
    (hBefore : ∀ u, u.RequiredBefore tag → HistoryCell.valid (C := terrain) vertex hPad vectors planPrep size s u) :
    HistoryCell.valid (C := terrain) vertex hPad vectors planPrep size
      (execute (terrainPlan B planPrep rankVertex vectors size).out.leaf
        (terrainPlan B planPrep rankVertex vectors size).out.cut (.leaf rank) s) tag :=
  prepared_leaf_history_update F hPad hX hG fallback test hTest vertex rankVertex hVertex vectors size rank s tag hShape hJob hBefore

end Prepared

end ConvexLean.AreaRecurrence
