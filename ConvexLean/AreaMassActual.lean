import ConvexLean.AreaMass
import ConvexLean.AreaPortOrder

/-! Bound the nonuniform job charges by the retained masses of the
actual prepared sparse terrain representation. -/

noncomputable section

namespace ConvexLean.AreaRecurrence

open scoped BigOperators
open AreaTraversal (Job schedule schedule_nodup scheduledSlot_base scheduled_cut_index prepared_cut_mem_schedule
  leaf_mem_schedule)
open CutSchedule (Arrays)
open CutSchedule.OfflineTimeTree (runCut)
open CutSchedule.SparseCutRuns (Result run_mem runCut_shape)
open CutSchedule.SparsePortOffsets (slot)
open DyadicCuts (CutIndex base side CutFamily)

private def cutJob {H : Nat} (i : CutIndex H) : Job := .cut (base i) i.1.val

private theorem cutJob_injective {H : Nat} : Function.Injective (cutJob (H := H)) := by
  intro i j h
  obtain ⟨hBase, hHeight⟩ := Job.cut.inj h
  rcases i with ⟨a, i⟩
  rcases j with ⟨b, j⟩
  have he : a = b := Fin.ext hHeight
  subst b
  have hPos : 0 < 2 * (2 : Nat) ^ a.val := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  have hProd : i.val * (2 * 2 ^ a.val) = j.val * (2 * 2 ^ a.val) := by
    change 2 * i.val * 2 ^ a.val = 2 * j.val * 2 ^ a.val at hBase
    calc
      _ = 2 * i.val * 2 ^ a.val := by ring
      _ = 2 * j.val * 2 ^ a.val := hBase
      _ = _ := by ring
  have hk : i = j := Fin.ext (Nat.eq_of_mul_eq_mul_right hPos hProd)
  subst j
  rfl

private theorem terrain_cache_hit {k : Nat} {T : RaySearch.Terrain (Fin k)} {first : Fin k}
    (prep : CutSchedule.TerrainSparse.Prepared T first) (i : CutIndex (k.log2 + 1)) :
    (runCache prep.graph).out.getD (slot i) none = some ⟨i, (runCut (prep.setup.family.arrays i)).out⟩ := by
  rw [prep.graph_eq]
  let F := prep.setup.family
  let r : Result (k.log2 + 1) := ⟨i, (runCut (F.arrays i)).out⟩
  let runs := (CutSchedule.SparseCutRuns.run F.arrays (CutSchedule.VisibleHierarchy.cutList (k.log2 + 1))).out
  have hr : r ∈ runs := (run_mem F.arrays).mpr ⟨CutSchedule.VisibleHierarchy.cutList_mem i, rfl⟩
  apply runCache_hit _ r hr
  intro s hs he
  change s ∈ runs at hs
  have h := (run_mem F.arrays).mp hs
  cases s with
  | mk j rt =>
    change j = i at he
    subst j
    exact congrArg (Result.mk i) h.2

theorem terrain_storeMass_eq {k : Nat} {T : RaySearch.Terrain (Fin k)} {first : Fin k}
    (prep : CutSchedule.TerrainSparse.Prepared T first) :
    storeMass prep.graph = ∑ i : CutIndex (k.log2 + 1), (runCut (prep.setup.family.arrays i)).out.store.size := by
  classical
  let H := k.log2 + 1
  let jobs := schedule 0 H
  let cuts : Finset Job := Finset.univ.image (cutJob (H := H))
  have hSubset : cuts ⊆ jobs.toFinset := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact List.mem_toFinset.mpr (prepared_cut_mem_schedule i)
  have hOutside : ∀ a ∈ jobs.toFinset, a ∉ cuts → jobStore prep.graph a = 0 := by
    intro a ha hNo
    cases a with
    | leaf => rfl
    | cut b j =>
      obtain ⟨i, hb, hj⟩ := scheduled_cut_index (List.mem_toFinset.mp ha)
      exact (hNo (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by simp [cutJob, hb, hj]⟩)).elim
  calc
    _ = ∑ a ∈ jobs.toFinset, jobStore prep.graph a := by
      change (jobs.map (jobStore prep.graph)).sum = _
      exact (List.sum_toFinset _ (schedule_nodup 0 H)).symm
    _ = ∑ a ∈ cuts, jobStore prep.graph a := (Finset.sum_subset hSubset hOutside).symm
    _ = ∑ i : CutIndex H, (runCut (prep.setup.family.arrays i)).out.store.size := by
      unfold cuts
      rw [Finset.sum_image (cutJob_injective.injOn)]
      apply Finset.sum_congr rfl
      intro i _
      simp only [cutJob, jobStore, scheduledSlot_base, terrain_cache_hit prep i, Option.map_some, Option.getD_some]

theorem terrain_storeMass {k : Nat} {T : RaySearch.Terrain (Fin k)} {first : Fin k}
    (prep : CutSchedule.TerrainSparse.Prepared T first) (hX : T.visibilityGraph.Capped) :
    storeMass prep.graph ≤ 280000 * ((k.log2 + 1) * 2 ^ (k.log2 + 1)) := by
  have hSteps := CutSchedule.CutGridCosts.all_runCut_steps (n := k) (Nat.zero_lt_of_lt first.isLt) hX
    (Nat.lt_log2_self.le) prep.setup.family.arrays prep.setup.family.side_eq prep.setup.family.models
    prep.setup.internalBound prep.setup.lastBound
  calc
    _ = ∑ i : CutIndex (k.log2 + 1), (runCut (prep.setup.family.arrays i)).out.store.size := terrain_storeMass_eq prep
    _ ≤ ∑ i : CutIndex (k.log2 + 1), (runCut (prep.setup.family.arrays i)).steps :=
      Finset.sum_le_sum fun i _ => (runCut_shape _).2
    _ ≤ _ := hSteps

private theorem runStoreList_sum {H : Nat} (F : CutIndex H → Arrays) (cuts : List (CutIndex H)) :
    ((CutSchedule.SparseCutRuns.run F cuts).out.map fun r => r.runtime.store.size).sum =
      (cuts.map fun i => (runCut (F i)).out.store.size).sum := by
  induction cuts with
  | nil => rfl
  | cons i is ih => simp only [CutSchedule.SparseCutRuns.run, List.map_cons, List.sum_cons, ih]

theorem terrain_offsets_eq_storeMass {k : Nat} {T : RaySearch.Terrain (Fin k)} {first : Fin k}
    (prep : CutSchedule.TerrainSparse.Prepared T first) : prep.graph.offsets.total = storeMass prep.graph := by
  rw [terrain_storeMass_eq, prep.graph_eq]
  let F := prep.setup.family.arrays
  let cuts := CutSchedule.VisibleHierarchy.cutList (k.log2 + 1)
  let runs := (CutSchedule.SparseCutRuns.run F cuts).out
  change (CutSchedule.SparsePortOffsets.fill runs 0 _).out.total = ∑ i, (runCut (F i)).out.store.size
  rw [CutSchedule.SparsePortOffsets.fill_total, Nat.zero_add, runStoreList_sum]
  unfold cuts
  rw [← List.sum_toFinset _ (CutSchedule.VisibleHierarchy.cutList_nodup _)]
  congr 1
  ext i
  simp [CutSchedule.VisibleHierarchy.cutList_mem]

private theorem runList_length {H : Nat} (F : CutIndex H → Arrays) (cuts : List (CutIndex H)) :
    (CutSchedule.SparseCutRuns.run F cuts).out.length = cuts.length := by
  induction cuts with
  | nil => rfl
  | cons i is ih => simp [CutSchedule.SparseCutRuns.run, ih]

theorem terrain_runs_length {k : Nat} {T : RaySearch.Terrain (Fin k)} {first : Fin k}
    (prep : CutSchedule.TerrainSparse.Prepared T first) : prep.graph.runs.length ≤ (k.log2 + 1) * 2 ^ (k.log2 + 1) := by
  rw [prep.graph_eq]
  let H := k.log2 + 1
  let cuts := CutSchedule.VisibleHierarchy.cutList H
  change (CutSchedule.SparseCutRuns.run prep.setup.family.arrays cuts).out.length ≤ H * 2 ^ H
  rw [runList_length]
  have hBudget := CutSchedule.VisibleHierarchyCosts.cutList_side_budget H
  have hEq : (cuts.map side).sum = ∑ i : CutIndex H, side i := by
    unfold cuts
    rw [← List.sum_toFinset _ (CutSchedule.VisibleHierarchy.cutList_nodup H)]
    congr 1
    ext i
    simp [CutSchedule.VisibleHierarchy.cutList_mem]
  have hPositive (items : List (CutIndex H)) : items.length ≤ (items.map side).sum := by
    induction items with
    | nil => simp
    | cons i is ih =>
      have h : 0 < side i := Nat.two_pow_pos _
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have hTotal : (cuts.map side).sum ≤ H * 2 ^ H := by rwa [hEq]
  exact (hPositive cuts).trans hTotal

private def leafJob {k : Nat} (i : Fin k) : Job := .leaf i.val

private theorem leafJob_injective {k : Nat} : Function.Injective (leafJob (k := k)) := by
  intro i j h
  exact Fin.ext (Job.leaf.inj h)

theorem terrain_portMass {k : Nat} {T : RaySearch.Terrain (Fin k)} {first : Fin k}
    (prep : CutSchedule.TerrainSparse.Prepared T first) :
    portMass prep.graph ≤ 12 * ((k.log2 + 1) * 2 ^ (k.log2 + 1)) := by
  classical
  let H := k.log2 + 1
  let jobs := schedule 0 H
  let leaves : Finset Job := Finset.univ.image (leafJob (k := k))
  let F := prep.setup.family
  let raw := CutSchedule.SparseCutRuns.prepare k F.arrays
  let mates := (CutSchedule.SparseLivePorts.makeAll F.arrays prep.setup.lastBound).out
  have hInSize : prep.graph.ports.rightPorts.size = k := by rw [prep.graph_eq]; simp [CutSchedule.SparseLiveAssembly.prepare, CutSchedule.SparseLiveAssembly.prune]
  have hOutSize : prep.graph.ports.leftPorts.size = k := by rw [prep.graph_eq]; simp [CutSchedule.SparseLiveAssembly.prepare, CutSchedule.SparseLiveAssembly.prune]
  have hIn (i : Fin k) : (prep.graph.ports.rightPorts.getD i.val []).length ≤ (raw.out.2.rightPorts.getD i.val []).length := by
    rw [prep.graph_eq]
    change ((CutSchedule.SparseLiveAssembly.prune k raw.out.2 mates).out.rightPorts.getD i.val []).length ≤ _
    rw [CutSchedule.SparseLiveAssembly.prune_in]
    exact List.length_filter_le _ _
  have hOut (i : Fin k) : (prep.graph.ports.leftPorts.getD i.val []).length ≤ (raw.out.2.leftPorts.getD i.val []).length := by
    rw [prep.graph_eq]
    change ((CutSchedule.SparseLiveAssembly.prune k raw.out.2 mates).out.leftPorts.getD i.val []).length ≤ _
    rw [CutSchedule.SparseLiveAssembly.prune_out]
    exact List.length_filter_le _ _
  have hSubset : leaves ⊆ jobs.toFinset := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact List.mem_toFinset.mpr (leaf_mem_schedule 0 H i.val (Nat.zero_le _)
      (by simpa using i.isLt.trans_le (Nat.lt_log2_self.le : k ≤ 2 ^ H)))
  have hOutside : ∀ a ∈ jobs.toFinset, a ∉ leaves → jobPorts prep.graph a = 0 := by
    intro a ha hNo
    cases a with
    | cut => rfl
    | leaf v =>
      have hv : ¬ v < k := fun hv => hNo (Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩)
      simp [jobPorts, Array.getD_eq_getD_getElem?, hInSize, hOutSize, hv]
  have hRaw := CutSchedule.SparseEntryTable.prepared_volumes k F.arrays
  have hSide := CutSchedule.VisibleHierarchyCosts.cutList_side_budget H
  have hRec := CutSchedule.SparseCutRuns.totalRecords_run F.arrays (CutSchedule.VisibleHierarchy.cutList H) prep.setup.lastBound
  have hSum (f : CutIndex H → Nat) : ((CutSchedule.VisibleHierarchy.cutList H).map f).sum = ∑ i, f i := by
    rw [← List.sum_toFinset _ (CutSchedule.VisibleHierarchy.cutList_nodup H)]
    congr 1
    ext i
    simp [CutSchedule.VisibleHierarchy.cutList_mem]
  rw [hSum] at hRec
  simp only [F.side_eq] at hRec
  change CutSchedule.SparseCutRuns.totalRecords raw.out.1 ≤ _ at hRec
  calc
    _ = ∑ a ∈ jobs.toFinset, jobPorts prep.graph a := by
      change (jobs.map (jobPorts prep.graph)).sum = _
      exact (List.sum_toFinset _ (schedule_nodup 0 H)).symm
    _ = ∑ a ∈ leaves, jobPorts prep.graph a := (Finset.sum_subset hSubset hOutside).symm
    _ ≤ ∑ i : Fin k, ((raw.out.2.rightPorts.getD i.val []).length + (raw.out.2.leftPorts.getD i.val []).length) := by
      unfold leaves
      rw [Finset.sum_image leafJob_injective.injOn]
      exact Finset.sum_le_sum (fun i _ => Nat.add_le_add (hIn i) (hOut i))
    _ = CutSchedule.SparseEntryTable.volume k raw.out.2.rightPorts + CutSchedule.SparseEntryTable.volume k raw.out.2.leftPorts := by
      rw [Finset.sum_add_distrib]
      rfl
    _ ≤ 6 * (H * 2 ^ H) + 6 * (H * 2 ^ H) := Nat.add_le_add
      (hRaw.2.trans (hRec.trans (Nat.mul_le_mul_left _ hSide)))
      (hRaw.1.trans (hRec.trans (Nat.mul_le_mul_left _ hSide)))
    _ = _ := by unfold H; ring

theorem terrain_finish_ports {k : Nat} {T : RaySearch.Terrain (Fin k)} {first : Fin k}
    (prep : CutSchedule.TerrainSparse.Prepared T first) :
    prep.graph.ports.rightPorts.size = k ∧ prep.graph.ports.rightPorts.toList.flatten.length ≤ portMass prep.graph := by
  have hSize : prep.graph.ports.rightPorts.size = k := by
    rw [prep.graph_eq]
    simp [CutSchedule.SparseLiveAssembly.prepare, CutSchedule.SparseLiveAssembly.prune]
  refine ⟨hSize, ?_⟩
  classical
  let H := k.log2 + 1
  let jobs := schedule 0 H
  let leaves : Finset Job := Finset.univ.image (leafJob (k := k))
  have hSubset : leaves ⊆ jobs.toFinset := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact List.mem_toFinset.mpr (leaf_mem_schedule 0 H i.val (Nat.zero_le _)
      (by simpa using i.isLt.trans_le (Nat.lt_log2_self.le : k ≤ 2 ^ H)))
  have hFlat : prep.graph.ports.rightPorts.toList.flatten.length =
      ∑ i : Fin k, (prep.graph.ports.rightPorts.getD i.val []).length := by
    rw [prep.graph_eq]
    simp [CutSchedule.SparseLiveAssembly.prepare, CutSchedule.SparseLiveAssembly.prune,
      List.length_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_def]
  calc
    _ = ∑ i : Fin k, (prep.graph.ports.rightPorts.getD i.val []).length := hFlat
    _ ≤ ∑ i : Fin k, jobPorts prep.graph (leafJob i) := Finset.sum_le_sum fun i _ => Nat.le_add_right _ _
    _ = ∑ a ∈ leaves, jobPorts prep.graph a := (Finset.sum_image leafJob_injective.injOn).symm
    _ ≤ ∑ a ∈ jobs.toFinset, jobPorts prep.graph a := Finset.sum_le_sum_of_subset hSubset
    _ = _ := List.sum_toFinset _ (schedule_nodup 0 H)

end ConvexLean.AreaRecurrence
