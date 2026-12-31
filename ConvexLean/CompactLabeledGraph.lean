import ConvexLean.LinearArcIndex
import ConvexLean.TerrainCompact

/-! Expose the measured compact index as a labeled graph, independently of its geometry. -/
namespace ConvexLean.PathRepresentation.ArcList

variable {N A : Type*} [DecidableEq N] {D : LabeledDAG N A} {L : ArcList D}

def BoundedOrder.labeled (B : BoundedOrder L) : LabeledDAG (Fin B.nodes.size) A where
  arc := B.indexed.Arc
  rank := Fin.val
  advances h := B.indexed.advances h
  label := D.label ∘ B.value
  source := B.code D.source
  sink := B.code D.sink
  source_ne_sink := by
    intro he
    exact D.source_ne_sink (by simpa only [B.value_code B.source_mem, B.value_code B.sink_mem] using congrArg B.value he)
  source_empty := by simp only [Function.comp_apply, B.value_code B.source_mem, D.source_empty]
  sink_empty := by simp only [Function.comp_apply, B.value_code B.sink_mem, D.sink_empty]

theorem BoundedOrder.labeled_spells (B : BoundedOrder L) (word : List A) : B.labeled.Spells word ↔ D.Spells word :=
  B.spells_iff word

theorem BoundedOrder.labeled_direct (B : BoundedOrder L) (h : D.arc D.source D.sink) :
    B.labeled.arc B.labeled.source B.labeled.sink := by
  apply (B.row_spec (B.code D.source) (B.code D.sink)).mpr
  simpa only [B.value_code B.source_mem, B.value_code B.sink_mem] using h

theorem BoundedOrder.labeled_unambiguous (B : BoundedOrder L) (hD : D.Unambiguous) : B.labeled.Unambiguous := by
  intro xs ys hx hy he
  change Walk B.indexed.Arc (B.code D.source) (B.code D.sink) xs at hx
  change Walk B.indexed.Arc (B.code D.source) (B.code D.sink) ys at hy
  have hX := B.walk_decode hx
  have hY := B.walk_decode hy
  rw [B.value_code B.source_mem, B.value_code B.sink_mem] at hX hY
  have hRead : D.read (xs.map B.value) = D.read (ys.map B.value) := by
    change (xs.map B.value).filterMap D.label = (ys.map B.value).filterMap D.label
    simpa only [List.filterMap_map, LabeledDAG.read, BoundedOrder.labeled] using he
  have hInj : Function.Injective B.value := by
    intro a b hab
    simpa only [B.code_value] using congrArg B.code hab
  exact (List.map_injective_iff.mpr hInj) (hD _ _ hX hY hRead)

end ConvexLean.PathRepresentation.ArcList

namespace ConvexLean.CutSchedule.TerrainSparse

open Cost (Counted)
open DyadicCuts PathRepresentation SparseCutRuns

noncomputable section

variable {n : ℕ} {T : RaySearch.Terrain (Fin n)} {fallback : Fin n}

def Prepared.cliqueGraph (q : Prepared T fallback) (hX : T.visibilityGraph.Capped) := (q.compactPhase hX true).order.labeled

theorem Prepared.cliqueGraph_spells (q : Prepared T fallback) (hX : T.visibilityGraph.Capped) (w : List (Fin n)) :
    (q.cliqueGraph hX).Spells w ↔ T.visibilityGraph.Clique w := by
  let test := fun a b => (q.setup.test a b).out
  let layout := SparseLiveAssembly.layout q.setup.family Nat.lt_log2_self.le hX q.setup.lastBound fallback test (q.setup.test_spec hX)
  have h := indexedGraph_spells q.setup.lastBound fallback test q.graph q.graph_eq true layout hX w
  exact ((q.compactPhase hX true).order.labeled_spells w).trans (h.trans (by simp [Accepts]))

theorem Prepared.cliqueGraph_unambiguous (q : Prepared T fallback) (hX : T.visibilityGraph.Capped) : (q.cliqueGraph hX).Unambiguous := by
  apply (q.compactPhase hX true).order.labeled_unambiguous
  intro xs ys hx hy he
  exact indexedGraph_unambiguous _ _ _ _ _ _ _ hX hx hy he

theorem Prepared.cliqueGraph_direct (q : Prepared T fallback) (hX : T.visibilityGraph.Capped) :
    (q.cliqueGraph hX).arc (q.cliqueGraph hX).source (q.cliqueGraph hX).sink := by
  apply (q.compactPhase hX true).order.labeled_direct
  change (Node.source, Node.sink) ∈ (SparseCutRuns.assemble n true q.graph.runs q.graph.ports q.graph.entry).out
  simp [SparseCutRuns.assemble]

theorem Prepared.cliqueGraph_size (q : Prepared T fallback) (hX : T.visibilityGraph.Capped)
    (hMass : SparseLiveCosts.footprint n q.graph ≤ c) :
    let F := q.compactPhase hX true
    F.order.nodes.size ≤ 2 + n + c ∧ F.order.indexed.arcCount ≤ (q.edges true).out.length := by
  let F := q.compactPhase hX true
  have he : F.order.nodes.size = F.nodes.length := by
    change F.run.out.toArray.size = F.nodes.length
    simpa only [List.size_toArray] using F.perm.length_eq
  exact ⟨he.symm ▸ q.arena_bound hX hMass true, F.order.arcCount_le⟩

theorem prepare_clique_bounds (T : RaySearch.Terrain (Fin n)) (hX : T.visibilityGraph.Capped) (fallback : Fin n) :
    let q := (prepare T hX fallback).out
    let F := q.compactPhase hX true
    let K := n * (n.log2 + 2)
    (prepare T hX fallback).steps + q.compactCost hX true + 4 ≤ 14000000000 * K ∧
    F.order.nodes.size ≤ 1122004 * K ∧ F.order.indexed.arcCount ≤ 150000000 * K := by
  let q := (prepare T hX fallback).out
  have hP := prepare_steps T hX fallback
  have hQ := graph_footprint T hX fallback
  have hS := q.compactCost_bound hX hQ true
  have hB := q.cliqueGraph_size hX hQ
  have hE := assemble_length_bound T hX fallback true
  have hC := assemble_steps T hX fallback true
  change (q.edges true).out.length ≤ _ at hE
  change (prepare T hX fallback).steps + (q.edges true).steps + 4 ≤ _ at hC
  have hn := fallback.isLt
  have hPad : (2 : ℕ) ^ (n.log2 + 1) ≤ 2 * n := by
    rw [Nat.pow_succ, Nat.mul_comm 2 n]
    exact Nat.mul_le_mul_right _ (Nat.log2_self_le (by omega))
  have hN : n ≤ n * (n.log2 + 2) := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨?_, ?_, hB.2.trans hE⟩
  · change (prepare T hX fallback).steps + q.compactCost hX true + 4 ≤ _
    omega
  · have hNodes := hB.1
    have hPos : 0 < n * (n.log2 + 2) := Nat.mul_pos (by omega) (by omega)
    change (q.compactPhase hX true).order.nodes.size ≤ _
    omega

end
end ConvexLean.CutSchedule.TerrainSparse
