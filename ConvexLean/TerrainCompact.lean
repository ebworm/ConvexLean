import ConvexLean.SparseFastAnchor
import ConvexLean.TerrainSparse

/-! The sparse terrain constructor and numerical longest-path index share
    the same prepared cut records and retained port groups. -/
namespace ConvexLean.CutSchedule.TerrainSparse

open Cost (Counted)
open DyadicCuts PathRepresentation SparseCutRuns SparseEntryTable
open scoped BigOperators

variable {m n : ℕ} {P : Input m} {p : Fin m}
variable {T : RaySearch.Terrain (Fin n)} (hX : T.visibilityGraph.Capped) {fallback : Fin n}

def Prepared.compactPhase (q : Prepared T fallback) (short : Bool := false) :
    let test := fun a b => (q.setup.test a b).out
    let layout := SparseLiveAssembly.layout q.setup.family Nat.lt_log2_self.le hX q.setup.lastBound
      fallback test (q.setup.test_spec hX)
    ArcList.PhaseOrder (indexedArcs q.setup.lastBound fallback test q.graph q.graph_eq short layout) :=
  indexedPhase q.setup.lastBound fallback _ q.graph q.graph_eq short _

def Prepared.compactCost (q : Prepared T fallback) (short : Bool := false) : ℕ :=
  let R := q.compactPhase hX short
  let B := R.order
  (q.edges short).steps+R.run.steps+B.rows.steps+2*B.addresses.steps+
    32*(R.nodes.length+q.graph.runs.length+n)+24

def Prepared.anchor (q : Prepared T fallback) (verts : Fin n ≃ Projection.RightVertex P p)
    (hLanguage : ∀ word : List (Fin n), T.visibilityGraph.Clique word ↔ Projection.TerrainClique (word.map verts)) :
    EmptyDagSolve.AnchorDAG P p :=
  compactAnchor q.setup.family Nat.lt_log2_self.le hX q.setup.lastBound fallback _
    (q.setup.test_spec hX) q.graph q.graph_eq verts hLanguage

theorem Prepared.anchor_unambiguous (q : Prepared T fallback) (verts : Fin n ≃ Projection.RightVertex P p)
    (hLanguage : ∀ word : List (Fin n), T.visibilityGraph.Clique word ↔ Projection.TerrainClique (word.map verts)) :
    (q.anchor hX verts hLanguage).Unambiguous :=
  compactAnchor_unambiguous q.setup.family Nat.lt_log2_self.le hX q.setup.lastBound fallback _
    (q.setup.test_spec hX) q.graph q.graph_eq verts hLanguage

theorem Prepared.anchor_emit_endpoints (q : Prepared T fallback) (verts : Fin n ≃ Projection.RightVertex P p)
    (hLanguage : ∀ word : List (Fin n), T.visibilityGraph.Clique word ↔ Projection.TerrainClique (word.map verts)) :
    let a := q.anchor hX verts hLanguage
    a.emit a.source = none ∧ a.emit a.target = none :=
  compactAnchor_emit_endpoints q.setup.family Nat.lt_log2_self.le hX q.setup.lastBound fallback _
    (q.setup.test_spec hX) q.graph q.graph_eq verts hLanguage

noncomputable def prepareAnchor (fallback : Fin n) (verts : Fin n ≃ Projection.RightVertex P p)
    (hLanguage : ∀ word : List (Fin n), T.visibilityGraph.Clique word ↔ Projection.TerrainClique (word.map verts)) :
    Counted (EmptyDagSolve.AnchorDAG P p) :=
  let q := prepare T hX fallback
  ⟨q.out.anchor hX verts hLanguage,q.steps+q.out.compactCost hX+4⟩

theorem prepareAnchor_unambiguous (fallback : Fin n) (verts : Fin n ≃ Projection.RightVertex P p)
    (hLanguage : ∀ word : List (Fin n), T.visibilityGraph.Clique word ↔ Projection.TerrainClique (word.map verts)) :
    (prepareAnchor hX fallback verts hLanguage).out.Unambiguous :=
  (prepare T hX fallback).out.anchor_unambiguous hX verts hLanguage

theorem prepareAnchor_emit_endpoints (fallback : Fin n) (verts : Fin n ≃ Projection.RightVertex P p)
    (hLanguage : ∀ word : List (Fin n), T.visibilityGraph.Clique word ↔ Projection.TerrainClique (word.map verts)) :
    let a := (prepareAnchor hX fallback verts hLanguage).out
    a.emit a.source = none ∧ a.emit a.target = none :=
  (prepare T hX fallback).out.anchor_emit_endpoints hX verts hLanguage

theorem arena_size (q : Prepared T fallback) :
    (arenaNodes n q.graph).length = 2+q.graph.offsets.total+n+
      volume n q.graph.ports.rightPorts+volume n q.graph.ports.leftPorts := by
  have hTotal : q.graph.offsets.total = (q.graph.runs.map fun r => r.runtime.store.size).sum := by
    rw [q.graph_eq]
    unfold SparseLiveAssembly.prepare SparsePortOffsets.build
    rw [SparsePortOffsets.fill_total,Nat.zero_add]
  have hL : (q.graph.runs.flatMap auxNodes).length = q.graph.offsets.total := by
    rw [List.flatMap_def,List.length_flatten,List.map_map, hTotal]
    simp [Function.comp_def,auxNodes]
  have hR : ((List.range n).flatMap (localNodes q.graph.ports)).length = n+
      volume n q.graph.ports.rightPorts+volume n q.graph.ports.leftPorts := by
    have hRange : List.ofFn (fun v : Fin n => v.val) = List.range n := by
      apply List.ext_getElem
      · simp
      · intro i hi hj
        simp [List.getElem_ofFn]
    rw [← hRange,List.flatMap_def,List.length_flatten,List.map_map,List.map_ofFn,List.sum_ofFn]
    simp only [Function.comp_apply,localNodes,List.length_append,List.length_singleton,List.length_map,
      List.length_range,Lists.inputs,Lists.outputs,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.mul_one,volume]
    rfl
  simp only [arenaNodes,List.length_append,List.length_cons,List.length_nil,hL,hR]
  omega

theorem Prepared.arena_bound (q : Prepared T fallback)
    (hMass : SparseLiveCosts.footprint n q.graph ≤ c) (short : Bool := false) : (q.compactPhase hX short).nodes.length ≤ 2+n+c := by
  have h := arena_size q
  change (arenaNodes n q.graph).length ≤ _
  unfold SparseLiveCosts.footprint at hMass
  omega

theorem Prepared.raw_bound (q : Prepared T fallback)
    (hMass : SparseLiveCosts.footprint n q.graph ≤ c) (short : Bool := false) : (q.compactPhase hX short).capacity ≤ 2+n+3*c := by
  unfold SparseLiveCosts.footprint at hMass
  change 2+n+3*q.graph.offsets.total ≤ _
  omega

theorem Prepared.compactCost_bound (q : Prepared T fallback)
    (hMass : SparseLiveCosts.footprint n q.graph ≤ c) (short : Bool := false) :
    q.compactCost hX short ≤ (q.edges short).steps+52*(q.edges short).out.length+
      160*n+180*c+16*2^(n.log2+1)+352 := by
  let R := q.compactPhase hX short
  let B := R.order
  have hSize : B.nodes.size = R.nodes.length := by
    change R.run.out.toArray.size = R.nodes.length
    simpa only [List.size_toArray] using R.perm.length_eq
  have hAddr : B.addresses.steps = 12*B.nodes.size+4+4*B.capacity := by
    simp [ArcList.BoundedOrder.addresses,bucket,scatter_steps]
  have hB : B.capacity = R.capacity := rfl
  have hPhase : R.phaseCapacity = 2*2^(n.log2+1)+3 := rfl
  have hA := q.arena_bound hX hMass short
  have hRaw := q.raw_bound hX hMass short
  change R.nodes.length ≤ _ at hA
  change R.capacity ≤ _ at hRaw
  have hRun := R.steps
  have hCuts : q.graph.runs.length ≤ c := by
    unfold SparseLiveCosts.footprint at hMass
    omega
  change R.run.steps+B.rows.steps ≤ 52*(q.edges short).out.length+48*R.nodes.length+
      8*R.phaseCapacity+4*R.capacity+40 at hRun
  change (q.edges short).steps+R.run.steps+B.rows.steps+2*B.addresses.steps+
    32*(R.nodes.length+q.graph.runs.length+n)+24 ≤ _
  rw [hAddr]
  rw [hPhase] at hRun
  omega

set_option maxHeartbeats 700000 in
theorem Prepared.anchor_bounds (q : Prepared T fallback) (verts : Fin n ≃ Projection.RightVertex P p)
    (hLanguage : ∀ word : List (Fin n), T.visibilityGraph.Clique word ↔ Projection.TerrainClique (word.map verts))
    (hMass : SparseLiveCosts.footprint n q.graph ≤ c) :
    (q.anchor hX verts hLanguage).size ≤ 2+n+c ∧
      (q.anchor hX verts hLanguage).dag.arcCount ≤ (q.edges false).out.length := by
  let R := q.compactPhase hX
  have hSize : R.order.nodes.size = R.nodes.length := by
    change R.run.out.toArray.size = R.nodes.length
    simpa only [List.size_toArray] using R.perm.length_eq
  change R.order.nodes.size ≤ 2+n+c ∧ R.order.indexed.arcCount ≤ (q.edges false).out.length
  exact ⟨hSize.symm ▸ q.arena_bound hX hMass,R.order.arcCount_le⟩

theorem prepareAnchor_steps (fallback : Fin n) (verts : Fin n ≃ Projection.RightVertex P p)
    (hLanguage : ∀ word : List (Fin n), T.visibilityGraph.Clique word ↔ Projection.TerrainClique (word.map verts)) :
    (prepareAnchor hX fallback verts hLanguage).steps ≤ 14000000000*(n*(n.log2+2)) := by
  let q := (prepare T hX fallback).out
  have hP := prepare_steps T hX fallback
  have hQ := graph_footprint T hX fallback
  have hS := q.compactCost_bound hX hQ
  have hE := assemble_length_bound T hX fallback false
  change (q.edges false).out.length ≤ _ at hE
  have hC := assemble_steps T hX fallback false
  change (prepare T hX fallback).steps+(q.edges false).steps+4 ≤ _ at hC
  have hn := fallback.isLt
  have hPad : (2 : ℕ)^(n.log2+1) ≤ 2*n := by
    rw [Nat.pow_succ,Nat.mul_comm 2 n]
    exact Nat.mul_le_mul_right _ (Nat.log2_self_le (by omega))
  have hN : n ≤ n*(n.log2+2) := Nat.le_mul_of_pos_right _ (by omega)
  change (prepare T hX fallback).steps+q.compactCost hX+4 ≤ _
  omega

theorem prepareAnchor_bounds (fallback : Fin n) (verts : Fin n ≃ Projection.RightVertex P p)
    (hLanguage : ∀ word : List (Fin n), T.visibilityGraph.Clique word ↔ Projection.TerrainClique (word.map verts)) :
    let q := (prepareAnchor hX fallback verts hLanguage).out
    q.size ≤ 1122004*(n*(n.log2+2)) ∧ q.dag.arcCount ≤ 150000000*(n*(n.log2+2)) := by
  let q := (prepare T hX fallback).out
  have hMass := graph_footprint T hX fallback
  have h := q.anchor_bounds hX verts hLanguage hMass
  have hArcs := assemble_length_bound T hX fallback false
  change (q.edges false).out.length ≤ _ at hArcs
  have hn : 0 < n := (Nat.zero_le _).trans_lt fallback.isLt
  have hN : n ≤ n*(n.log2+2) := Nat.le_mul_of_pos_right _ (by omega)
  change (q.anchor hX verts hLanguage).size ≤ _ ∧ (q.anchor hX verts hLanguage).dag.arcCount ≤ _
  exact ⟨by omega,h.2.trans hArcs⟩

end ConvexLean.CutSchedule.TerrainSparse
