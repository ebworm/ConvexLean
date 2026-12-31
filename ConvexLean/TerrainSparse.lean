import ConvexLean.RayHierarchyCosts
import ConvexLean.SparseCutAdjacency
import ConvexLean.SparseMeasuredEntry
import ConvexLean.SparseLiveCosts
import ConvexLean.SparseLiveAnchor

/-! The checked terrain cut construction feeds the measured sparse graph
    with a constant-time adjacency test at every cursor comparison. -/
namespace ConvexLean.CutSchedule.TerrainSparse

open Cost (Counted)
open DyadicCuts SparseCutRuns OrderedGraph
open PathRepresentation

variable {n : ℕ}

structure Setup (T : RaySearch.Terrain (Fin n)) where
  family : CutFamily T.visibilityGraph (n.log2+1)
  bounded : ∀ i, CutValuesBounded (family.arrays i)
  logs : Array ℕ
  logs_eq : logs = (SparseCutAdjacency.logarithms (2^(n.log2+1))).out

theorem Setup.lastBound {T : RaySearch.Terrain (Fin n)} (s : Setup T) :
    ∀ i y x, (s.family.arrays i).g y = some x → x < (s.family.arrays i).side :=
  fun i _ _ h => (s.bounded i).lastTotal h

theorem Setup.internalBound {T : RaySearch.Terrain (Fin n)} (s : Setup T) :
    ∀ i x r, x < (s.family.arrays i).side → (s.family.arrays i).r x = some r → r < (s.family.arrays i).side :=
  fun i _ _ h => (s.bounded i).internalLeft h

def Setup.test {T : RaySearch.Terrain (Fin n)} (s : Setup T) (a b : Fin n) : Counted Bool :=
  SparseCutAdjacency.testMeasured s.family s.logs a b

theorem Setup.test_steps {T : RaySearch.Terrain (Fin n)} (s : Setup T) (a b : Fin n) :
    (s.test a b).steps = 42 := rfl

theorem Setup.test_spec {T : RaySearch.Terrain (Fin n)} (s : Setup T)
    (hX : T.visibilityGraph.Capped) (a b : Fin n) :
    (s.test a b).out = true ↔ T.visibilityGraph.edge a b := by
  unfold Setup.test SparseCutAdjacency.testMeasured
  rw [s.logs_eq]
  exact SparseCutAdjacency.test_iff s.family Nat.lt_log2_self.le hX a b

noncomputable def setup (T : RaySearch.Terrain (Fin n)) (hX : T.visibilityGraph.Capped) : Counted (Setup T) :=
  let family := prepareFlatCrossing T hX (n.log2+1)
  let logs := SparseCutAdjacency.logarithms (2^(n.log2+1))
  ⟨⟨family.out,prepareFlatCrossing_bounds T hX _,logs.out,rfl⟩,family.steps+logs.steps+8⟩

private theorem pad_size (hn : 0 < n) : (2 : ℕ)^(n.log2+1) ≤ 2*n := by
  rw [Nat.pow_succ,Nat.mul_comm 2 n]
  exact Nat.mul_le_mul_right _ (Nat.log2_self_le hn.ne')

private theorem pad_cost (hn : 0 < n) : (n.log2+2)*2^(n.log2+1) ≤ 2*(n*(n.log2+2)) := by
  calc
    _ ≤ (n.log2+2)*(2*n) := Nat.mul_le_mul_left _ (pad_size hn)
    _ = _ := by ac_rfl

theorem setup_steps (T : RaySearch.Terrain (Fin n)) (hX : T.visibilityGraph.Capped) (hn : 0 < n) :
    (setup T hX).steps ≤ 22300*(n*(n.log2+2)) := by
  have hF := prepareFlatCrossing_steps_input T hX hn
  have hL := SparseCutAdjacency.logarithms_steps (2^(n.log2+1))
  have hPos : 0 < n*(n.log2+2) := Nat.mul_pos hn (by omega)
  have hPad := pad_size hn
  have hn' : n ≤ n*(n.log2+2) := Nat.le_mul_of_pos_right _ (by omega)
  change (prepareFlatCrossing T hX (n.log2+1)).steps +
    (SparseCutAdjacency.logarithms (2^(n.log2+1))).steps + 8 ≤ _
  omega

structure Prepared (T : RaySearch.Terrain (Fin n)) (fallback : Fin n) where
  setup : Setup T
  graph : SparseLiveAssembly.Prepared (n.log2+1)
  graph_eq : graph =
    (SparseLiveAssembly.prepare setup.family setup.lastBound fallback (fun a b => (setup.test a b).out)).out

noncomputable def prepare (T : RaySearch.Terrain (Fin n)) (hX : T.visibilityGraph.Capped)
    (fallback : Fin n) : Counted (Prepared T fallback) :=
  let s := setup T hX
  let g := SparseMeasuredEntry.prepare s.out.family s.out.lastBound fallback s.out.test
  ⟨⟨s.out,g.out,SparseMeasuredEntry.prepare_out _ _ _ _⟩,s.steps+g.steps+4⟩

theorem Prepared.layout {T : RaySearch.Terrain (Fin n)} {fallback : Fin n}
    (p : Prepared T fallback) (hX : T.visibilityGraph.Capped) :
    Layout p.setup.family Nat.lt_log2_self.le p.graph.ports p.graph.entry := by
  rw [p.graph_eq]
  exact SparseLiveAssembly.layout p.setup.family Nat.lt_log2_self.le hX p.setup.lastBound fallback _
    (p.setup.test_spec hX)

theorem prepare_steps (T : RaySearch.Terrain (Fin n)) (hX : T.visibilityGraph.Capped) (fallback : Fin n) :
    (prepare T hX fallback).steps ≤ 4910000000*(n*(n.log2+2)) := by
  let s := (setup T hX).out
  have hn : 0 < n := (Nat.zero_le _).trans_lt fallback.isLt
  have hSetup := setup_steps T hX hn
  have hMeter := SparseMeasuredEntry.prepare_steps s.family s.lastBound fallback s.test 42
    (fun a b => (s.test_steps a b).le)
  have hBase := SparseLiveCosts.prepare_steps s.family Nat.lt_log2_self.le hX s.lastBound s.internalBound
    fallback (fun a b => (s.test a b).out)
  change (SparseLiveAssembly.prepare s.family s.lastBound fallback (fun a b => (s.test a b).out)).steps ≤
    57000000*((n.log2+2)*2^(n.log2+1)) at hBase
  have hConv := pad_cost hn
  have hPos : 0 < n*(n.log2+2) := Nat.mul_pos hn (by omega)
  change (setup T hX).steps+(SparseMeasuredEntry.prepare s.family s.lastBound fallback s.test).steps+4 ≤ _
  omega

def Prepared.edges {T : RaySearch.Terrain (Fin n)} {fallback : Fin n} (p : Prepared T fallback)
    (allowShort : Bool) : Counted (List (Edge (n.log2+1))) :=
  SparseCutRuns.assemble n allowShort p.graph.runs p.graph.ports p.graph.entry

noncomputable def assemble (T : RaySearch.Terrain (Fin n)) (hX : T.visibilityGraph.Capped)
    (fallback : Fin n) (allowShort : Bool) : Counted (List (Edge (n.log2+1))) :=
  let g := prepare T hX fallback
  let edges := g.out.edges allowShort
  ⟨edges.out,g.steps+edges.steps+4⟩

theorem Prepared.edges_out {T : RaySearch.Terrain (Fin n)} {fallback : Fin n}
    (p : Prepared T fallback) (allowShort : Bool) :
    (p.edges allowShort).out = familyEdges p.setup.family allowShort p.graph.ports p.graph.entry := by
  simp [Prepared.edges,p.graph_eq,familyEdges,SparseLiveAssembly.prepare]

theorem assemble_steps (T : RaySearch.Terrain (Fin n)) (hX : T.visibilityGraph.Capped)
    (fallback : Fin n) (allowShort : Bool) :
    (assemble T hX fallback allowShort).steps ≤ 5070000000*(n*(n.log2+2)) := by
  let p := (prepare T hX fallback).out
  have hP := prepare_steps T hX fallback
  have hA := SparseLiveCosts.assemble_steps_input_size p.setup.family hX p.setup.lastBound p.setup.internalBound
    fallback (fun a b => (p.setup.test a b).out) allowShort
  have hArc : (p.edges allowShort).steps ≤ 150000000*(n*(n.log2+2)) := by
    simp only [Prepared.edges,p.graph_eq]
    unfold SparseLiveAssembly.assemble at hA
    dsimp only at hA
    omega
  have hPos : 0 < n*(n.log2+2) := Nat.mul_pos ((Nat.zero_le _).trans_lt fallback.isLt) (by omega)
  change (prepare T hX fallback).steps+(p.edges allowShort).steps+4 ≤ _
  omega

theorem assemble_length_bound (T : RaySearch.Terrain (Fin n)) (hX : T.visibilityGraph.Capped)
    (fallback : Fin n) (allowShort : Bool) :
    (assemble T hX fallback allowShort).out.length ≤ 150000000*(n*(n.log2+2)) := by
  let p := (prepare T hX fallback).out
  change (p.edges allowShort).out.length ≤ _
  rw [Prepared.edges,p.graph_eq]
  exact (SparseLiveCosts.assemble_length_le_steps p.setup.family p.setup.lastBound fallback
    (fun a b => (p.setup.test a b).out) allowShort).trans
    (SparseLiveCosts.assemble_steps_input_size p.setup.family hX p.setup.lastBound p.setup.internalBound
      fallback (fun a b => (p.setup.test a b).out) allowShort)

theorem graph_footprint (T : RaySearch.Terrain (Fin n)) (hX : T.visibilityGraph.Capped) (fallback : Fin n) :
    SparseLiveCosts.footprint n (prepare T hX fallback).out.graph ≤ 1122000*(n*(n.log2+2)) := by
  let p := (prepare T hX fallback).out
  have hn : 0 < n := (Nat.zero_le _).trans_lt fallback.isLt
  change SparseLiveCosts.footprint n p.graph ≤ _
  rw [p.graph_eq]
  have h := SparseLiveCosts.footprint_bound p.setup.family Nat.lt_log2_self.le hX p.setup.lastBound
    p.setup.internalBound fallback (fun a b => (p.setup.test a b).out)
  change SparseLiveCosts.footprint n (SparseLiveAssembly.prepare p.setup.family p.setup.lastBound fallback
    (fun a b => (p.setup.test a b).out)).out ≤ 561000*((n.log2+2)*2^(n.log2+1)) at h
  have hPad := pad_cost hn
  omega

theorem symbolic_footprint (T : RaySearch.Terrain (Fin n)) (hX : T.visibilityGraph.Capped)
    (fallback : Fin n) (allowShort : Bool) :
    let p := (prepare T hX fallback).out
    SparseLiveCosts.footprint n p.graph + p.setup.logs.size +
      (assemble T hX fallback allowShort).out.length ≤ 152000000*(n*(n.log2+2)) := by
  intro p
  have hn : 0 < n := (Nat.zero_le _).trans_lt fallback.isLt
  have hG := graph_footprint T hX fallback
  change SparseLiveCosts.footprint n p.graph ≤ _ at hG
  have hL := assemble_length_bound T hX fallback allowShort
  have hPad := pad_size hn
  have hn' : n ≤ n*(n.log2+2) := Nat.le_mul_of_pos_right _ (by omega)
  rw [p.setup.logs_eq,SparseCutAdjacency.logarithms_size]
  omega

theorem language (T : RaySearch.Terrain (Fin n)) (hX : T.visibilityGraph.Capped)
    (fallback : Fin n) (allowShort : Bool) (word : List (Fin n)) :
    let actual := (assemble T hX fallback allowShort).out
    (∃ path, Walk (fun a b => (a,b) ∈ actual) .source .sink path ∧
      path.filterMap (boundedLabel n) = word) ↔ Accepts T.visibilityGraph allowShort word := by
  intro actual
  let p := (prepare T hX fallback).out
  have h : actual = familyEdges p.setup.family allowShort p.graph.ports p.graph.entry :=
    p.edges_out allowShort
  rw [h]
  exact familyDAG_language p.setup.family Nat.lt_log2_self.le hX p.setup.lastBound
    allowShort (p.layout hX) word

end ConvexLean.CutSchedule.TerrainSparse
