import ConvexLean.PolygonFunnelBoundaryTree
import ConvexLean.VisibilityTreeParents

/-! Materialize a traversed shortest-path tree as a constant-access parent row. -/
namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal

open Cost (Counted)

noncomputable section

variable {n faces : ℕ} {P : Input n} {R : Set Point} {root : Fin n}

private def applyParentWrites (parents : Vector (Option (Fin n)) n) : List (Fin n × Fin n) → Counted (Vector (Option (Fin n)) n)
  | [] => ⟨parents, 4⟩
  | (v, p) :: rest =>
    let out := applyParentWrites (parents.set v.val (some p) v.isLt) rest
    ⟨out.out, out.steps + 16⟩

private theorem applyParentWrites_steps (parents : Vector (Option (Fin n)) n) (rows : List (Fin n × Fin n)) :
    (applyParentWrites parents rows).steps = 16 * rows.length + 4 := by
  induction rows generalizing parents with
  | nil => rfl
  | cons row rest ih =>
    rcases row with ⟨v, p⟩
    simp only [applyParentWrites, ih, List.length_cons, Nat.mul_succ]

private theorem applyParentWrites_get (parents : Vector (Option (Fin n)) n) (rows : List (Fin n × Fin n))
    (expected : ParentMap n) (v : Fin n) (hRows : ∀ row ∈ rows, expected row.1 = some row.2)
    (hRead : v ∈ rows.map Prod.fst ∨ parents.get v = expected v) :
    (applyParentWrites parents rows).out.get v = expected v := by
  induction rows generalizing parents with
  | nil => exact hRead.resolve_left List.not_mem_nil
  | cons row rest ih =>
    rcases row with ⟨u, p⟩
    apply ih _ (fun r hr => hRows r (List.mem_cons_of_mem _ hr))
    by_cases h : u = v
    · subst u
      right
      change (parents.set v.val (some p) v.isLt)[v.val] = _
      rw [Vector.getElem_set_self]
      exact (hRows (v, p) List.mem_cons_self).symm
    · cases hRead with
      | inl hv => exact Or.inl ((List.mem_cons.mp hv).resolve_left (Ne.symm h))
      | inr hv =>
        right
        change (parents.set u.val (some p) u.isLt)[v.val] = _
        rw [Vector.getElem_set_ne u.isLt v.isLt (fun he => h (Fin.ext he))]
        exact hv

def indexedParents (rows : List (Fin n × Fin n)) : Counted (Vector (Option (Fin n)) n) :=
  let stored := applyParentWrites (Vector.replicate n none) rows
  ⟨stored.out, stored.steps + 4 * n + 8⟩

theorem indexedParents_verified (F : RootPaths P R root) (state : State n) (hRows : RowsCorrect F state)
    (hDistinct : (state.writes.map Prod.fst).Nodup)
    (hCover : ∀ v ≠ root, ∃ p, (v, p) ∈ state.writes) :
    ((indexedParents state.writes).out.get = chosenVertexParent F) ∧ (indexedParents state.writes).steps ≤ 20 * n + 12 := by
  constructor
  · funext v
    apply applyParentWrites_get _ _ _ _ hRows
    by_cases h : v = root
    · subst v
      right
      change (Vector.replicate n (none : Option (Fin n)))[root.val] = _
      simp [chosenVertexParent, F.root_path_nil]
    · obtain ⟨p, hp⟩ := hCover v h
      exact Or.inl (List.mem_map_of_mem hp)
  · have hLength := Finset.card_le_univ (s := (state.writes.map Prod.fst).toFinset)
    rw [List.toFinset_card_of_nodup hDistinct, List.length_map, Fintype.card_fin] at hLength
    simp only [indexedParents, applyParentWrites_steps]
    omega

structure IndexedTree (n : ℕ) where
  parent : Vector (Option (Fin n)) n
  distance : Vector ℝ n

def buildBoundaryIndexedTree (P : Input n) (triangles : RawTriangles n faces) (entry : Option (Entry faces))
    (root q : Fin n) : Counted (Option (IndexedTree n)) :=
  let tree := buildBoundaryParentTree P triangles entry root q
  match tree.out with
  | none => ⟨none, tree.steps + 8⟩
  | some state =>
    let stored := indexedParents state.writes
    ⟨some ⟨stored.out, state.distance⟩, tree.steps + stored.steps + 12⟩

theorem buildBoundaryIndexedTree_verified (trees : ∀ v : Fin n, RootPaths P R v) {q : Fin n}
    (hGP : Projection.GeneralPosition P) (hNe : root ≠ q) (hEdge : Sees R (P.pt root) (P.pt q))
    {triangles : RawTriangles n faces} {entry : Option (Entry faces)} {plan : Plan n} {visited : List (Fin faces)}
    (hVisit : DirectoryVisits (buildDirectory triangles).out entry plan visited) (hDistinctFaces : visited.Nodup)
    (hGeo : FrameGeometry P R root root q plan)
    (hFresh : ∀ x ∈ plan.labels, x ∉ [q,root]) (hDistinct : plan.labels.Nodup)
    (hCovers : ∀ x : Fin n, x ≠ root → x ≠ q → x ∈ plan.labels) :
    let result := buildBoundaryIndexedTree P triangles entry root q
    ∃ tree, result.out = some tree ∧ tree.parent.get = rootParents trees root ∧
      (∀ v, tree.distance.get v = walkDistance P root ((trees root).paths v)) ∧
      result.steps ≤ 110 * ((3 * faces).log2 + 2) * max 1 (3 * faces) + (3776 * n.log2 + 3931) * faces + 24 * n + 152 := by
  intro result
  obtain ⟨final, hOut, hCost, hDistances, hRows, _, hNo, hCover⟩ :=
    buildBoundaryParentTree_verified (trees root) hGP hNe hEdge hVisit hDistinctFaces hGeo hFresh hDistinct hCovers
  let parents := indexedParents final.writes
  obtain ⟨hParents, hCharge⟩ := indexedParents_verified (trees root) final hRows hNo
    (fun v hv => let ⟨p, h, _⟩ := hCover v hv; ⟨p, h⟩)
  have hReversed : chosenVertexParent (trees root) = rootParents trees root := by
    funext v
    exact (rootParents_reversed trees root v).symm
  refine ⟨⟨parents.out, final.distance⟩, by simp [result, buildBoundaryIndexedTree, hOut, parents],
    hParents.trans hReversed, hDistances, ?_⟩
  simp only [result, buildBoundaryIndexedTree, hOut]
  omega

end
end ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal
