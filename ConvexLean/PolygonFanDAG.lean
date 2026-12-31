import ConvexLean.PolygonFanWords
import ConvexLean.CompactLabeledGraph
import ConvexLean.PathDirect
import ConvexLean.OrdinaryUnion
import ConvexLean.EmptySparseUnion

/-! Compact sparse clique graphs for both angular parts of each anchor. -/
namespace ConvexLean.PolygonVisibility

open PathRepresentation AnchorUnion Projection RaySearch
open Cost (Counted)
open scoped Classical BigOperators

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

structure TerrainGraphResult (T : Terrain (Fin n)) where
  size : ℕ
  graph : LabeledDAG (Fin size) (Fin n)
  index : DagDP.Indexed size
  agrees : index.Arc = graph.arc
  ranked : ∀ u, graph.rank u = u.val
  language : graph.Represents T.visibilityGraph.Clique
  unambiguous : graph.Unambiguous
  direct : graph.arc graph.source graph.sink
  size_le : size ≤ 1122004 * ((n + 1) * (n.log2 + 2))
  arcs_le : (Finset.univ.filter (fun e : Fin size × Fin size => graph.arc e.1 e.2)).card ≤
    150000000 * ((n + 1) * (n.log2 + 2))
  index_arcs_le : index.arcCount ≤ 150000000 * ((n + 1) * (n.log2 + 2))

private def emptyTerrainGraph : LabeledDAG (Fin 2) (Fin n) where
  arc a b := a = 0 ∧ b = 1
  rank := Fin.val
  advances := by rintro _ _ ⟨rfl, rfl⟩; decide
  label := fun _ => none
  source := 0
  sink := 1
  source_ne_sink := by decide
  source_empty := rfl
  sink_empty := rfl

private theorem emptyTerrainGraph_path {path : List (Fin 2)}
    (h : (emptyTerrainGraph (n := n)).Path path) : path = [1] := by
  have hWalk {a b : Fin 2} {xs : List (Fin 2)} (h : Walk (emptyTerrainGraph (n := n)).arc a b xs) :
      (a = b ∧ xs = []) ∨ (a = 0 ∧ b = 1 ∧ xs = [1]) := by
    induction h with
    | nil => exact Or.inl ⟨rfl, rfl⟩
    | cons h _ ih =>
      obtain ⟨rfl, rfl⟩ := h
      rcases ih with ⟨rfl, rfl⟩ | ⟨he, _, _⟩
      · exact Or.inr ⟨rfl, rfl, rfl⟩
      · exact ((by decide : (1 : Fin 2) ≠ 0) he).elim
  rcases hWalk h with ⟨he, _⟩ | ⟨_, _, he⟩
  · exact ((by decide : (0 : Fin 2) ≠ 1) he).elim
  · exact he

private def emptyTerrainResult (T : Terrain (Fin n)) (hn : n = 0) : TerrainGraphResult T where
  size := 2
  graph := emptyTerrainGraph
  index := ⟨fun a => if a = 0 then [1] else [], by
    intro a b h
    by_cases ha : a = 0
    · have hb : b = 1 := by simpa [ha] using h
      subst a; subst b; decide
    · simp [ha] at h,
    by intro a; by_cases ha : a = 0 <;> simp [ha]⟩
  agrees := by
    funext a b
    apply propext
    change (b ∈ if a = 0 then [1] else []) ↔ a = 0 ∧ b = 1
    by_cases ha : a = 0 <;> simp [ha]
  ranked := fun _ => rfl
  language w := by
    have hw : w = [] := by
      cases w with
      | nil => rfl
      | cons v tail => exact (Nat.not_lt_zero _ (v.isLt.trans_le hn.le)).elim
    subst w
    exact ⟨fun _ => .nil, fun _ => ⟨[1], .cons ⟨rfl, rfl⟩ (.nil _), rfl⟩⟩
  unambiguous := fun _ _ hx hy _ => (emptyTerrainGraph_path hx).trans (emptyTerrainGraph_path hy).symm
  direct := ⟨rfl, rfl⟩
  size_le := by
    rw [hn]
    decide
  arcs_le := by
    apply (Finset.card_le_univ _).trans
    rw [Fintype.card_prod, Fintype.card_fin, hn]
    decide
  index_arcs_le := by
    have h : ((List.finRange 2).map (fun a => (if a = 0 then [1] else ([] : List (Fin 2))).length)).sum ≤ 4 := by decide
    exact h.trans (by rw [hn]; decide)

private def retainedOrder {V A : Type*} [DecidableEq V] {D : LabeledDAG V A} {L : ArcList D}
    (phase : ArcList.PhaseOrder L) (arcs : List (V × V)) (hArcs : arcs = L.edges)
    (sorted : List V) (hSorted : sorted = phase.run.out) :
    ArcList.BoundedOrder (⟨arcs,by rw [hArcs]; exact L.membership⟩ : ArcList D) where
  nodes := sorted.toArray
  raw := phase.raw
  capacity := phase.capacity
  raw_bound := by rw [hSorted]; exact phase.order.raw_bound
  raw_injective := by rw [hSorted]; exact phase.order.raw_injective
  distinct := by rw [hSorted]; exact phase.order.distinct
  sorted := by rw [hSorted]; exact phase.order.sorted
  endpoints := by rw [hSorted]; exact phase.order.endpoints
  source_mem := by rw [hSorted]; exact phase.order.source_mem
  sink_mem := by rw [hSorted]; exact phase.order.sink_mem

private def indexFromRows {V A : Type*} [DecidableEq V] {D : LabeledDAG V A} {L : ArcList D}
    (B : ArcList.BoundedOrder L) (rows : Array (List (Fin B.nodes.size))) (hRows : rows = B.rows.out) :
    DagDP.Indexed B.nodes.size where
  successors v := rows.getD v.val []
  advances := by intro u v h; rw [hRows] at h; exact B.indexed.advances h
  successors_nodup := by rw [hRows]; exact B.indexed.successors_nodup

private def graphFromIndex {V A : Type*} [DecidableEq V] {D : LabeledDAG V A} {L : ArcList D}
    (B : ArcList.BoundedOrder L) (index : DagDP.Indexed B.nodes.size)
    (addresses : Array (List (Fin B.nodes.size))) (hAddresses : addresses = B.addresses.out) :
    LabeledDAG (Fin B.nodes.size) A := by
  let code (u : V) := ((addresses.getD (B.raw u) []).head?).getD
    ⟨0,by simpa using List.length_pos_of_mem B.source_mem⟩
  have hCode (u : V) : code u = B.code u := by simp only [code,hAddresses,ArcList.BoundedOrder.code,ArcList.BoundedOrder.address]
  exact {
    arc := index.Arc
    rank := Fin.val
    advances := index.advances
    label := D.label ∘ B.value
    source := code D.source
    sink := code D.sink
    source_ne_sink := by rw [hCode,hCode]; exact B.labeled.source_ne_sink
    source_empty := by rw [hCode]; exact B.labeled.source_empty
    sink_empty := by rw [hCode]; exact B.labeled.sink_empty }

set_option maxHeartbeats 800000 in
private def verifiedTerrainGraph (T : Terrain (Fin n)) :
    {q : Counted (TerrainGraphResult T) // q.steps ≤ 14000000000 * ((n + 1) * (n.log2 + 2))} := by
  if hn : n = 0 then
    exact ⟨⟨emptyTerrainResult T hn, 8⟩, by change 8 ≤ _; rw [hn]; decide⟩
  else
    let fallback : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    let hX := Terrain_capped T
    let q := CutSchedule.TerrainSparse.prepare T hX fallback
    let edges := q.out.edges true
    let phase := q.out.compactPhase hX true
    let phaseRun := phase.run
    let B := retainedOrder phase edges.out rfl phaseRun.out rfl
    let addresses := B.addresses
    let rows := B.rows
    let index := indexFromRows B rows.out rfl
    let D := graphFromIndex B index addresses.out rfl
    have ⟨hT, hN, hE⟩ := CutSchedule.TerrainSparse.prepare_clique_bounds T hX fallback
    have hK : n * (n.log2 + 2) ≤ (n + 1) * (n.log2 + 2) := Nat.mul_le_mul_right _ (Nat.le_succ _)
    have hCard := EmptySparseMeasured.indexed_arc_count (q.out.compactPhase hX true).order.indexed
    refine ⟨⟨⟨_, D, index, rfl, fun _ => rfl,
      q.out.cliqueGraph_spells hX, q.out.cliqueGraph_unambiguous hX,
      q.out.cliqueGraph_direct hX, hN.trans (Nat.mul_le_mul_left _ hK), ?_, hE.trans (Nat.mul_le_mul_left _ hK)⟩,
      q.steps + (edges.steps+phaseRun.steps+rows.steps+2*addresses.steps+
        32*(phase.nodes.length+q.out.graph.runs.length+n)+24) + 4⟩, hT.trans (Nat.mul_le_mul_left _ hK)⟩
    exact hCard.trans (hE.trans (Nat.mul_le_mul_left _ hK))

def terrainGraphResult (T : Terrain (Fin n)) : Counted (TerrainGraphResult T) := (verifiedTerrainGraph T).val

theorem terrainGraphResult_steps (T : Terrain (Fin n)) : (terrainGraphResult T).steps ≤ 14000000000 * ((n + 1) * (n.log2 + 2)) :=
  (verifiedTerrainGraph T).property

variable {p : Fin n}

structure PartGraphResult (F : FanModel P R) (p : Fin n) (j : Bool) where
  size : ℕ
  graph : LabeledDAG (Fin size) (Fin n)
  ranked : ∀ u, graph.rank u = u.val
  language : graph.Represents (fun word => F.fanWord p j word ∧ (j = true → word ≠ []))
  unambiguous : graph.Unambiguous
  unfiltered : LabeledDAG (Fin size) (Fin n)
  index : DagDP.Indexed size
  agrees : index.Arc = unfiltered.arc
  unfiltered_language : unfiltered.Represents (F.fanWord p j)
  unfiltered_unambiguous : unfiltered.Unambiguous

private theorem relabel_arc_count {V A B : Type*} [Fintype V] (D : LabeledDAG V A) (f : A → B) :
    (Finset.univ.filter (fun e : V × V => (OrdinaryDAG.relabel D f).arc e.1 e.2)).card =
      (Finset.univ.filter (fun e : V × V => D.arc e.1 e.2)).card := rfl

def partGraphResult (F : FanModel P R) (p : Fin n) (j : Bool) (U : RankedPart (F.part p j)) :
    Counted (PartGraphResult F p j) := by
  let q := terrainGraphResult U.terrain
  let G := q.out.graph
  let D := OrdinaryDAG.relabel G U.labels
  have hLanguage (word : List (Fin n)) : D.Spells word ↔ F.fanWord p j word := by
    rw [show D = OrdinaryDAG.relabel G U.labels from rfl, OrdinaryDAG.relabel_spells, U.fanWord_iff]
    exact exists_congr (fun ranks => and_congr Iff.rfl (q.out.language ranks))
  have hU : D.Unambiguous := OrdinaryDAG.relabel_unambiguous _ U.labels_injective q.out.unambiguous
  have hDirect : D.arc D.source D.sink := q.out.direct
  cases j
  · exact ⟨⟨q.out.size, D, q.out.ranked, fun w => by simpa using hLanguage w, hU,
      D, q.out.index, q.out.agrees, hLanguage, hU⟩, q.steps + 4⟩
  · refine ⟨⟨q.out.size, D.withoutDirect, q.out.ranked, fun w => ?_, D.withoutDirect_unambiguous hU,
      D, q.out.index, q.out.agrees, hLanguage, hU⟩, q.steps + 4⟩
    simpa only [true_implies] using (D.withoutDirect_spells hU hDirect w).trans (and_congr (hLanguage w) Iff.rfl)

theorem partGraphResult_steps (F : FanModel P R) (p : Fin n) (j : Bool) (U : RankedPart (F.part p j)) :
    (partGraphResult F p j U).steps ≤ 14000000000 * ((U.size + 1) * (U.size.log2 + 2)) + 4 := by
  cases j <;> exact Nat.add_le_add_right (terrainGraphResult_steps U.terrain) 4

theorem partGraphResult_size (F : FanModel P R) (p : Fin n) (j : Bool) (U : RankedPart (F.part p j)) :
    (partGraphResult F p j U).out.size ≤ 1122004 * ((U.size + 1) * (U.size.log2 + 2)) := by
  cases j <;> exact (terrainGraphResult U.terrain).out.size_le

theorem partGraphResult_arcs (F : FanModel P R) (p : Fin n) (j : Bool) (U : RankedPart (F.part p j)) :
    let q := (partGraphResult F p j U).out
    (Finset.univ.filter (fun e : Fin q.size × Fin q.size => q.graph.arc e.1 e.2)).card ≤
      150000000 * ((U.size + 1) * (U.size.log2 + 2)) := by
  let q := (terrainGraphResult U.terrain).out
  let D := OrdinaryDAG.relabel q.graph U.labels
  cases j
  · exact q.arcs_le
  · exact D.withoutDirect_arc_count.trans ((relabel_arc_count q.graph U.labels).trans_le q.arcs_le)

theorem partGraphResult_index_arcs (F : FanModel P R) (p : Fin n) (j : Bool) (U : RankedPart (F.part p j)) :
    (partGraphResult F p j U).out.index.arcCount ≤ 150000000 * ((U.size + 1) * (U.size.log2 + 2)) := by
  cases j <;> exact (terrainGraphResult U.terrain).out.index_arcs_le

def fanAddress (n : ℕ) : Fin (n * 2) ≃ Fin n × Bool :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finTwoEquiv)

variable (F : FanModel P R)
variable (parts : (p : Fin n) → (j : Bool) → PartGraphResult F p j)

abbrev vertexCount (i : Fin (n * 2)) : ℕ := (parts (fanAddress n i).1 (fanAddress n i).2).size

def fanBranch (i : Fin (n * 2)) : LabeledDAG (Fin (vertexCount F parts i)) (Fin n) :=
  (parts (fanAddress n i).1 (fanAddress n i).2).graph

private theorem fanBranch_rank {B : ℕ} (hB : ∀ p j, (parts p j).size ≤ B) (i : Fin (n * 2))
    (u : Fin (vertexCount F parts i)) : (fanBranch F parts i).rank u < B := by
  unfold fanBranch
  rw [(parts (fanAddress n i).1 (fanAddress n i).2).ranked]
  exact u.isLt.trans_le (hB _ _)

def fans (B : ℕ) (hB : ∀ p j, (parts p j).size ≤ B) :=
  graph (fanBranch F parts) (fun i => (fanAddress n i).1) (fun _ => inferInstance) B (fanBranch_rank F parts hB)

def allCliques (B : ℕ) (hB : ∀ p j, (parts p j).size ≤ B) :=
  (fans F parts B hB).withDirect (by simp [fans, graph, rank, start, stop])

theorem allCliques_represents (B : ℕ) (hB : ∀ p j, (parts p j).size ≤ B) :
    (allCliques F parts B hB).Represents (CanonicalVisibilityWord P R) := by
  intro w
  rw [allCliques, LabeledDAG.withDirect_spells, fans, AnchorUnion.spells]
  constructor
  · rintro (⟨i, tail, rfl, hTail⟩ | rfl)
    · exact F.fanWord_cons _ _ _ (((parts (fanAddress n i).1 (fanAddress n i).2).language tail).mp hTail).1
    · exact Or.inl rfl
  · rintro (rfl | ⟨p, qs, rfl, hSee, hPair⟩)
    · exact Or.inr rfl
    · obtain ⟨j, hLocal, hSize⟩ := F.routed p qs hSee hPair
      let i := (fanAddress n).symm (p, j)
      have hi : fanAddress n i = (p, j) := Equiv.apply_symm_apply _ _
      have hW : ∃ v, p :: indices qs = (fanAddress n i).1 :: v ∧ (fanBranch F parts i).Spells v := by
        refine ⟨indices qs, by rw [hi], ?_⟩
        apply ((parts (fanAddress n i).1 (fanAddress n i).2).language _).mpr
        rw [hi]
        refine ⟨hLocal, fun hj he => hSize hj ?_⟩
        have hLen : qs.length = 0 := by simpa only [indices, List.length_map, List.length_nil] using congrArg List.length he
        exact List.eq_nil_of_length_eq_zero hLen
      obtain ⟨v, he, hv⟩ := hW
      exact Or.inl ⟨i, v, he, hv⟩

theorem allCliques_unambiguous (B : ℕ) (hB : ∀ p j, (parts p j).size ≤ B) : (allCliques F parts B hB).Unambiguous := by
  apply LabeledDAG.withDirect_unambiguous
  · apply AnchorUnion.unambiguous_of_route
    · intro i j x y hi hj hRead
      obtain ⟨he, rfl⟩ := List.cons.inj hRead
      have hI := ((parts (fanAddress n i).1 (fanAddress n i).2).language x).mp hi
      have hJ := ((parts (fanAddress n j).1 (fanAddress n j).2).language x).mp hj
      apply (fanAddress n).injective
      exact Prod.ext he (F.route_unique _ hI.1 (he.symm ▸ hJ.1) hI.2 hJ.2)
    · intro i
      exact (parts (fanAddress n i).1 (fanAddress n i).2).unambiguous
  · rw [fans, AnchorUnion.spells]
    simp

theorem allCliques_size (B : ℕ) (hB : ∀ p j, (parts p j).size ≤ B) :
    let V := Vertex (fun i => Fin (vertexCount F parts i))
    Fintype.card V + (Finset.univ.filter (fun e : V × V => (allCliques F parts B hB).arc e.1 e.2)).card ≤
      3 + 2 * (n * 2) + ∑ i : Fin (n * 2),
        (vertexCount F parts i + (Finset.univ.filter (fun e : Fin (vertexCount F parts i) × Fin (vertexCount F parts i) =>
          (fanBranch F parts i).arc e.1 e.2)).card) := by
  let V := Vertex (fun i => Fin (vertexCount F parts i))
  let eCount (i : Fin (n * 2)) := (Finset.univ.filter (fun e : Fin (vertexCount F parts i) × Fin (vertexCount F parts i) =>
    (fanBranch F parts i).arc e.1 e.2)).card
  have hFan := AnchorUnion.arc_count (fanBranch F parts)
  have hArcs := (fans F parts B hB).withDirect_arc_count (hRank := by simp [fans, graph, rank, start, stop])
  have hTotal : (Finset.univ.filter (fun e : V × V => (allCliques F parts B hB).arc e.1 e.2)).card ≤
      (2 * (n * 2) + ∑ i, eCount i) + 1 := hArcs.trans (Nat.add_le_add_right hFan 1)
  have hNodes : Fintype.card V = 2 + ∑ i : Fin (n * 2), vertexCount F parts i := by
    simp [V, Vertex, Fintype.card_sigma]
  change Fintype.card V + _ ≤ _
  rw [hNodes]
  apply (Nat.add_le_add_left hTotal _).trans_eq
  rw [Finset.sum_add_distrib]
  dsimp only [eCount]
  omega

end
end ConvexLean.PolygonVisibility
