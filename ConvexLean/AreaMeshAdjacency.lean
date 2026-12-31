import ConvexLean.AreaPlanarDegree
import ConvexLean.CutBuckets

/-! Build the point-location deletion pass's adjacency arrays in linear time. -/
namespace ConvexLean.AreaPointLocation

open Cost (Counted)
open CutSchedule (bucket bucket_get scatter_steps)

variable {n : ℕ}

private def directedMeshEdges (edges : List (Fin n × Fin n)) : List (Fin n × Fin n) :=
  edges ++ edges.map Prod.swap

def prepareMeshNeighbors (edges : List (Fin n × Fin n)) : Counted (Vector (Array (Fin n)) n) :=
  let arcs := directedMeshEdges edges
  let grouped := bucket n (fun e => e.1.val) arcs
  ⟨Vector.ofFn (fun u => ((grouped.out.getD u.val []).map Prod.snd).toArray),
    grouped.steps + 8 * arcs.length + 8 * n + 8⟩

theorem prepareMeshNeighbors_steps (edges : List (Fin n × Fin n)) :
    (prepareMeshNeighbors edges).steps = 40 * edges.length + 12 * n + 12 := by
  simp only [prepareMeshNeighbors, bucket, scatter_steps, directedMeshEdges,
    List.length_append, List.length_map]
  ring

private theorem prepareMeshNeighbors_row (edges : List (Fin n × Fin n)) (u : Fin n) :
    ((prepareMeshNeighbors edges).out.get u).toList =
      ((directedMeshEdges edges).filter fun e => decide (e.1.val = u.val)).map Prod.snd := by
  let grouped := bucket n (fun e : Fin n × Fin n => e.1.val) (directedMeshEdges edges)
  change (Vector.ofFn (fun v : Fin n => ((grouped.out.getD v.val []).map Prod.snd).toArray))[u.val].toList = _
  rw [Vector.getElem_ofFn, List.toList_toArray]
  exact congrArg (List.map Prod.snd) (bucket_get _ _ _ u.isLt)

theorem prepareMeshNeighbors_correct (edges : List (Fin n × Fin n)) (u : Fin n) :
    ((prepareMeshNeighbors edges).out.get u).toList.toFinset = meshNeighbors edges.toFinset u := by
  ext v
  rw [List.mem_toFinset, prepareMeshNeighbors_row, mem_meshNeighbors]
  have hDirected (a b : Fin n) : (a, b) ∈ directedMeshEdges edges ↔ (a, b) ∈ edges ∨ (b, a) ∈ edges := by
    simp only [directedMeshEdges, List.mem_append, List.mem_map]
    constructor
    · rintro (he | ⟨e, hm, he⟩)
      · exact Or.inl he
      · have hSwap := congrArg Prod.swap he
        rw [Prod.swap_swap] at hSwap
        change e = (b, a) at hSwap
        exact Or.inr (hSwap ▸ hm)
    · rintro (he | he)
      · exact Or.inl he
      · exact Or.inr ⟨(b, a), he, rfl⟩
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, List.mem_toFinset]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨he, ha⟩, hb⟩
    have hA : a = u := Fin.ext ha
    change b = v at hb
    subst a
    subst b
    exact (hDirected u v).mp he
  · intro h
    exact ⟨(u, v), ⟨(hDirected u v).mpr h, rfl⟩, rfl⟩

theorem prepareMeshNeighbors_nodup (P : Input n) (edges : List (Fin n × Fin n))
    (hUnique : edges.Nodup) (hRight : ∀ e ∈ edges, (P.pt e.1).1 < (P.pt e.2).1) (u : Fin n) :
    ((prepareMeshNeighbors edges).out.get u).toList.Nodup := by
  have hArcs : (directedMeshEdges edges).Nodup := by
    unfold directedMeshEdges
    refine List.nodup_append.mpr ⟨hUnique, hUnique.map Prod.swap_injective, ?_⟩
    intro e he g he' heq
    subst g
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he'
    exact (hRight f hf).not_gt (hRight f.swap he)
  rw [prepareMeshNeighbors_row, List.nodup_iff_pairwise_ne, List.pairwise_map]
  have hN := List.nodup_iff_pairwise_ne.mp (hArcs.filter fun e => decide (e.1.val = u.val))
  apply hN.imp_of_mem
  intro a b ha hb hNe hEq
  have hA := Fin.ext (of_decide_eq_true (List.mem_filter.mp ha).2)
  have hB := Fin.ext (of_decide_eq_true (List.mem_filter.mp hb).2)
  exact hNe (Prod.ext (hA.trans hB.symm) hEq)

def chooseMeshDeletion (edges : List (Fin n × Fin n)) (active : Fin n → Bool) : Counted (List (Fin n)) :=
  let neighbors := prepareMeshNeighbors edges
  let result := selectLowDegree neighbors.out.get active
  ⟨result.out, neighbors.steps + result.steps + 4⟩

theorem chooseMeshDeletion_verified (P : Input n) (edges : List (Fin n × Fin n)) (active : Fin n → Bool)
    (hUnique : edges.Nodup) (hRight : ∀ e ∈ edges, (P.pt e.1).1 < (P.pt e.2).1)
    (hx : Function.Injective fun v => (P.pt v).1) (hEmbedded : Pilot.NoCrossing P edges.toFinset)
    (hProtected : n ≤ (Finset.univ.filter fun v => active v).card + 3)
    (hEnough : 18 ≤ (Finset.univ.filter fun v => active v).card) :
    let r := chooseMeshDeletion edges active
    let current := Finset.univ.filter fun v => active v
    let removed := r.out.toFinset
    removed ⊆ current ∧ Independent (meshNeighbors edges.toFinset) removed ∧
      32 * (current \ removed).card ≤ 31 * current.card ∧ r.steps ≤ 342 * n + 24 := by
  let neighbors := prepareMeshNeighbors edges
  have hOrder (e : Fin n × Fin n) (he : e ∈ edges.toFinset) := hRight e (List.mem_toFinset.mp he)
  obtain ⟨hSub, hIndependent, hShrink, hSelect⟩ := selectPlanarMesh_verified P edges.toFinset neighbors.out.get active
    (prepareMeshNeighbors_correct edges) (prepareMeshNeighbors_nodup P edges hUnique hRight)
    hx hOrder hEmbedded hProtected hEnough
  have hEdge := Pilot.edge_card_le_three_mul P edges.toFinset hx hOrder hEmbedded
  rw [List.toFinset_card_of_nodup hUnique] at hEdge
  have hPrepare := prepareMeshNeighbors_steps edges
  refine ⟨hSub, hIndependent, hShrink, ?_⟩
  change neighbors.steps + (selectLowDegree neighbors.out.get active).steps + 4 ≤ 342 * n + 24
  change neighbors.steps = _ at hPrepare
  omega

end ConvexLean.AreaPointLocation
