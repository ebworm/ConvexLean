import ConvexLean.CutGridCosts
import ConvexLean.SparseLiveAssembly

/-! Measured costs of the live per-vertex entry table and the sparse graph. -/
namespace ConvexLean.CutSchedule.SparseLiveCosts

open CutGridCosts SparseCutRuns OfflineTimeTree SparseEntryTable DyadicCuts
open scoped BigOperators

variable {n H : ℕ} {G : OrderedGraph (Fin n)}

private theorem cutSum (f : CutIndex H → ℕ) :
    ((VisibleHierarchy.cutList H).map f).sum = ∑ i, f i := by
  rw [← List.sum_toFinset _ (VisibleHierarchy.cutList_nodup H)]
  congr 1
  ext i
  simp [VisibleHierarchy.cutList_mem]

private theorem run_count (tables : CutIndex H → Arrays) (cuts : List (CutIndex H)) :
    (run tables cuts).out.length = cuts.length := by
  induction cuts with
  | nil => rfl
  | cons i is ih => simp [run,ih]

private theorem cut_count (H : ℕ) : (VisibleHierarchy.cutList H).length ≤ H*2^H := by
  have h := VisibleHierarchyCosts.cutList_side_budget H
  rw [← cutSum] at h
  apply Nat.le_trans _ h
  induction (VisibleHierarchy.cutList H) with
  | nil => simp
  | cons i is ih =>
    have hp : 0 < side i := Nat.pow_pos (by decide)
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

private theorem store_mass (tables : CutIndex H → Arrays) (cuts : List (CutIndex H)) :
    (((run tables cuts).out).map fun r => r.runtime.store.size).sum ≤
      (cuts.map fun i => (runCut (tables i)).steps).sum := by
  induction cuts with
  | nil => rfl
  | cons i is ih =>
    have hi := (runCut_shape (tables i)).2
    simp only [run,List.map_cons,List.sum_cons]
    omega

private theorem all_arcs_size (tables : CutIndex H → Arrays) (cuts : List (CutIndex H)) :
    (allArcs (run tables cuts).out).out.length ≤
      2*(cuts.map fun i => (runCut (tables i)).steps).sum := by
  induction cuts with
  | nil => rfl
  | cons i is ih =>
    have hi := runCut_shape (tables i)
    have ha := arcs_length i hi.1
    simp only [run,allArcs,List.length_append,List.map_cons,List.sum_cons]
    omega

private theorem raw_volumes (F : CutFamily G H)
    (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side) :
    let raw := SparseCutRuns.prepare n F.arrays
    volume n raw.out.2.leftPorts ≤ 6*(H*2^H) ∧ volume n raw.out.2.rightPorts ≤ 6*(H*2^H) := by
  intro raw
  have hv := prepared_volumes n F.arrays
  have hSide := VisibleHierarchyCosts.cutList_side_budget H
  have hRec := totalRecords_run F.arrays (VisibleHierarchy.cutList H) hG
  rw [cutSum] at hRec
  simp only [F.side_eq] at hRec
  change totalRecords raw.out.1 ≤ _ at hRec
  exact ⟨hv.1.trans (hRec.trans (Nat.mul_le_mul_left _ hSide)),
    hv.2.trans (hRec.trans (Nat.mul_le_mul_left _ hSide))⟩

theorem prepare_steps (F : CutFamily G H) (hPad : n ≤ 2^H) (hX : G.Capped)
    (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (hR : ∀ i x r, x < (F.arrays i).side → (F.arrays i).r x = some r → r < (F.arrays i).side)
    (fallback : Fin n) (test : Fin n → Fin n → Bool) :
    (SparseLiveAssembly.prepare F hG fallback test).steps ≤ 57000000*((H+1)*2^H) := by
  let raw := SparseCutRuns.prepare n F.arrays
  let mates := SparseLivePorts.makeAll F.arrays hG
  let offsets := SparsePortOffsets.build raw.out.1
  have hn : 0 < n := (Nat.zero_le _).trans_lt fallback.isLt
  have hVolumes := raw_volumes F hG
  change volume n raw.out.2.leftPorts ≤ _ ∧ volume n raw.out.2.rightPorts ≤ _ at hVolumes
  have hRaw : raw.steps ≤ 281000*(H*2^H)+8*n+28 :=
    sparse_registry_steps hn hX hPad F.arrays F.side_eq F.models hR hG
  have hRun := all_runCut_steps hn hX hPad F.arrays F.side_eq F.models hR hG
  have hMates := SparseLivePorts.makeAll_steps F.arrays hG F.side_eq
  have hOff := SparsePortOffsets.build_steps raw.out.1
  have hLen : raw.out.1.length ≤ H*2^H :=
    (run_count F.arrays (VisibleHierarchy.cutList H)).trans_le (cut_count H)
  have hOffSize : offsets.out.total ≤ ∑ i, (runCut (F.arrays i)).steps := by
    have h := store_mass F.arrays (VisibleHierarchy.cutList H)
    rw [cutSum] at h
    simpa [offsets,raw,SparseCutRuns.prepare,SparsePortOffsets.build,SparsePortOffsets.fill_total] using h
  have hTable := build_steps offsets.out raw.out.2 n (SparseLivePorts.keepInput mates.out)
    (SparseLivePorts.keepOutput mates.out) test (SparseLiveAssembly.inputRank fallback mates.out)
    (SparseLiveAssembly.outputRank fallback mates.out)
  have hPos : 0 < (2 : ℕ)^H := Nat.pow_pos (by decide)
  change raw.steps+mates.steps+(4*volume n raw.out.2.leftPorts+4*volume n raw.out.2.rightPorts+8*n+4)+
    offsets.steps+(build offsets.out raw.out.2 n (SparseLivePorts.keepInput mates.out)
      (SparseLivePorts.keepOutput mates.out) test (SparseLiveAssembly.inputRank fallback mates.out)
      (SparseLiveAssembly.outputRank fallback mates.out)).steps+8 ≤ _
  change mates.steps ≤ _ at hMates
  change offsets.steps = _ at hOff
  rw [Nat.add_mul]
  omega

private theorem retained_volumes (F : CutFamily G H)
    (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (fallback : Fin n) (test : Fin n → Fin n → Bool) :
    let built := SparseLiveAssembly.prepare F hG fallback test
    volume n built.out.ports.leftPorts ≤ 6*(H*2^H) ∧
      volume n built.out.ports.rightPorts ≤ 6*(H*2^H) := by
  intro built
  let raw := SparseCutRuns.prepare n F.arrays
  have hL : volume n built.out.ports.leftPorts ≤ volume n raw.out.2.leftPorts := by
    apply Finset.sum_le_sum
    intro v _
    simp only [built,SparseLiveAssembly.prepare,SparseLiveAssembly.prune_out]
    exact List.length_filter_le _ _
  have hI : volume n built.out.ports.rightPorts ≤ volume n raw.out.2.rightPorts := by
    apply Finset.sum_le_sum
    intro v _
    simp only [built,SparseLiveAssembly.prepare,SparseLiveAssembly.prune_in]
    exact List.length_filter_le _ _
  exact ⟨hL.trans (raw_volumes F hG).1,hI.trans (raw_volumes F hG).2⟩

private theorem local_edge_size (ports : Lists H) (entry : ℕ → Port H → Option ℕ) (allowShort : Bool) :
    ((List.range n).flatMap fun v =>
      vertexEdges allowShort v (entry v) (ports.leftPorts.getD v []) (ports.rightPorts.getD v [])).length ≤
      3*n+3*volume n ports.rightPorts+2*volume n ports.leftPorts := by
  have hRange : (List.ofFn (fun v : Fin n => v.val)) = List.range n := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [List.getElem_ofFn]
  rw [← hRange, List.flatMap_def,List.length_flatten,List.map_map,List.map_ofFn,List.sum_ofFn]
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun v _ =>
    vertexEdges_length allowShort v.val (entry v.val) (ports.leftPorts.getD v.val []) (ports.rightPorts.getD v.val []))
  simpa [volume, Function.comp_apply, Finset.sum_add_distrib,← Finset.mul_sum,Nat.mul_comm n 3] using h

theorem assemble_steps (F : CutFamily G H) (hPad : n ≤ 2^H) (hX : G.Capped)
    (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (hR : ∀ i x r, x < (F.arrays i).side → (F.arrays i).r x = some r → r < (F.arrays i).side)
    (fallback : Fin n) (test : Fin n → Fin n → Bool) (allowShort : Bool) :
    (SparseLiveAssembly.assemble F hG fallback test allowShort).steps ≤ 75000000*((H+1)*2^H) := by
  let built := SparseLiveAssembly.prepare F hG fallback test
  let cuts := VisibleHierarchy.cutList H
  have hPrep := prepare_steps F hPad hX hG hR fallback test
  have hn := fallback.isLt
  have hRun := all_runCut_steps (by omega : 0 < n) hX hPad F.arrays F.side_eq F.models hR hG
  have hA := allArcs_steps F.arrays cuts
  have hSize := all_arcs_size F.arrays cuts
  rw [cutSum] at hA hSize
  have hCount : cuts.length ≤ H*2^H := cut_count H
  have hVolumes := retained_volumes F hG fallback test
  change volume n built.out.ports.leftPorts ≤ _ ∧ volume n built.out.ports.rightPorts ≤ _ at hVolumes
  have hLocal := local_edge_size (n := n) built.out.ports built.out.entry allowShort
  have hPos : 0 < (2 : ℕ)^H := Nat.pow_pos (by decide)
  change built.steps ≤ _ at hPrep
  change (allArcs built.out.runs).steps ≤ _ at hA
  change (allArcs built.out.runs).out.length ≤ _ at hSize
  change built.steps + ((allArcs built.out.runs).steps+8*(allArcs built.out.runs).out.length+
    24*(((List.range n).flatMap fun v => vertexEdges allowShort v (built.out.entry v)
      (built.out.ports.leftPorts.getD v []) (built.out.ports.rightPorts.getD v [])).length)+16*n+8)+4 ≤ _
  rw [Nat.add_mul] at hPrep ⊢
  omega

theorem offset_total_bound (F : CutFamily G H) (hPad : n ≤ 2^H) (hX : G.Capped)
    (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (hR : ∀ i x r, x < (F.arrays i).side → (F.arrays i).r x = some r → r < (F.arrays i).side)
    (fallback : Fin n) (test : Fin n → Fin n → Bool) :
    (SparseLiveAssembly.prepare F hG fallback test).out.offsets.total ≤ 280000*(H*2^H) := by
  have hn := fallback.isLt
  have hRun := all_runCut_steps (by omega : 0 < n) hX hPad F.arrays F.side_eq F.models hR hG
  have h := store_mass F.arrays (VisibleHierarchy.cutList H)
  rw [cutSum] at h
  unfold SparseLiveAssembly.prepare SparsePortOffsets.build
  rw [SparsePortOffsets.fill_total,Nat.zero_add]
  exact h.trans hRun

theorem assemble_length_le_steps (F : CutFamily G H)
    (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (fallback : Fin n) (test : Fin n → Fin n → Bool) (allowShort : Bool) :
    (SparseLiveAssembly.assemble F hG fallback test allowShort).out.length ≤
      (SparseLiveAssembly.assemble F hG fallback test allowShort).steps := by
  let built := SparseLiveAssembly.prepare F hG fallback test
  let arcs := allArcs built.out.runs
  let locals := (List.range n).flatMap fun v =>
    vertexEdges allowShort v (built.out.entry v) (built.out.ports.leftPorts.getD v [])
      (built.out.ports.rightPorts.getD v [])
  let first : List (Edge H) := if allowShort then [(Node.source,Node.sink)] else []
  have hFirst : first.length ≤ 1 := by cases allowShort <;> simp [first]
  change (first ++ (arcs.out.map fun e => (Node.auxiliary e.1,Node.auxiliary e.2)) ++ locals).length ≤
    built.steps + (arcs.steps+8*arcs.out.length+24*locals.length+16*n+8)+4
  simp only [List.length_append,List.length_map]
  omega

/-- Array slots and list entries of the retained records, index tables,
    auxiliary store and per-vertex port lists. -/
def footprint (n : ℕ) (p : SparseLiveAssembly.Prepared H) : ℕ :=
  p.runs.length + totalRecords p.runs + p.offsets.total + p.offsets.segments.size + p.entries.size +
    p.ports.leftPorts.size + p.ports.rightPorts.size +
    volume n p.ports.leftPorts + volume n p.ports.rightPorts

theorem footprint_bound (F : CutFamily G H) (hPad : n ≤ 2^H) (hX : G.Capped)
    (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (hR : ∀ i x r, x < (F.arrays i).side → (F.arrays i).r x = some r → r < (F.arrays i).side)
    (fallback : Fin n) (test : Fin n → Fin n → Bool) :
    footprint n (SparseLiveAssembly.prepare F hG fallback test).out ≤
      561000*((H+1)*2^H) := by
  let p := (SparseLiveAssembly.prepare F hG fallback test).out
  have hCount : p.runs.length ≤ H*2^H :=
    (run_count F.arrays (VisibleHierarchy.cutList H)).trans_le (cut_count H)
  have hRec := totalRecords_run F.arrays (VisibleHierarchy.cutList H) hG
  rw [cutSum] at hRec
  simp only [F.side_eq] at hRec
  change totalRecords p.runs ≤ _ at hRec
  have hSide := VisibleHierarchyCosts.cutList_side_budget H
  have hPorts := retained_volumes F hG fallback test
  change volume n p.ports.leftPorts ≤ _ ∧ volume n p.ports.rightPorts ≤ _ at hPorts
  have hStore := offset_total_bound F hPad hX hG hR fallback test
  change p.offsets.total ≤ _ at hStore
  have hSeg : p.offsets.segments.size = 2^H := by
    simp [p,SparseLiveAssembly.prepare,SparsePortOffsets.build,SparsePortOffsets.fill_size]
  have hEntry : p.entries.size = p.offsets.total := by
    simp [p,SparseLiveAssembly.prepare,SparseEntryTable.build,SparseEntryTable.scatter_size]
  have hL : p.ports.leftPorts.size = n := by simp [p,SparseLiveAssembly.prepare,SparseLiveAssembly.prune]
  have hI : p.ports.rightPorts.size = n := by simp [p,SparseLiveAssembly.prepare,SparseLiveAssembly.prune]
  change footprint n p ≤ _
  rw [footprint,hSeg,hEntry,hL,hI,Nat.add_mul]
  omega

theorem assemble_steps_input_size (F : CutFamily G (n.log2+1)) (hX : G.Capped)
    (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (hR : ∀ i x r, x < (F.arrays i).side → (F.arrays i).r x = some r → r < (F.arrays i).side)
    (fallback : Fin n) (test : Fin n → Fin n → Bool) (allowShort : Bool) :
    (SparseLiveAssembly.assemble F hG fallback test allowShort).steps ≤ 150000000*(n*(n.log2+2)) := by
  have hn : 0 < n := (Nat.zero_le _).trans_lt fallback.isLt
  have hPad : n ≤ 2^(n.log2+1) := Nat.lt_log2_self.le
  have hGrid : (2 : ℕ)^(n.log2+1) ≤ 2*n := by
    rw [Nat.pow_succ,Nat.mul_comm 2 n]
    exact Nat.mul_le_mul_right _ (Nat.log2_self_le hn.ne')
  exact (assemble_steps F hPad hX hG hR fallback test allowShort).trans (by
    calc
      _ ≤ 75000000*((n.log2+2)*(2*n)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hGrid)
      _ = (75000000*2)*(n*(n.log2+2)) := by ac_rfl
      _ = _ := by rw [show 75000000*2 = (150000000 : ℕ) by decide])

end ConvexLean.CutSchedule.SparseLiveCosts
