import ConvexLean.AreaHullCells
import ConvexLean.AreaSlabSeparation
import ConvexLean.AreaHullIncidence

/-! The computed labelled cell triangles form the finest measured mesh
for the subdivision point-location hierarchy. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open AreaBuckets (HullIncidence Write liftedSites liftedSites_finite)
open AreaPointLocation (Mesh Node Triangle)
open Cost (Counted)
open scoped Classical

private theorem prepareHullCells_separated (r : ℝ) (rows : List HullCellInput) (S : Set Lift)
    (hSites : ∀ row ∈ rows, row.site.lift ∈ S)
    (hIncident : ∀ row ∈ rows, ∀ z ∈ row.incident, z ∈ S)
    (hCone : ∀ row ∈ rows, ConeGenerated S row.site.lift row.incident.toFinset)
    (hLabels : rows.Pairwise fun u v => u.site.lift.1 ≠ v.site.lift.1) :
    (prepareHullCells r rows).out.Pairwise fun a b => Disjoint (interior a.1.closed) (interior b.1.closed) := by
  induction rows with
  | nil => simp [prepareHullCells]
  | cons row rest ih =>
    obtain ⟨hAcross, hRest⟩ := List.pairwise_cons.mp hLabels
    rw [prepareHullCells_out, List.flatMap_cons, List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      exact prepareHullCellTriangles_separated r row.site.lift row.incident
    · rw [← prepareHullCells_out]
      exact ih (fun b hb => hSites b (List.mem_cons_of_mem row hb))
        (fun b hb => hIncident b (List.mem_cons_of_mem row hb))
        (fun b hb => hCone b (List.mem_cons_of_mem row hb)) hRest
    · intro a ha b hb
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
      obtain ⟨other, hOther, hb'⟩ := List.mem_flatMap.mp hb
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hb'
      have haAll : (t, row.site) ∈ (prepareHullCells r (row :: rest)).out := by
        rw [prepareHullCells_out]
        exact List.mem_flatMap.mpr ⟨row, List.mem_cons_self, List.mem_map.mpr ⟨t, ht, rfl⟩⟩
      have hbAll : (u, other.site) ∈ (prepareHullCells r (row :: rest)).out := by
        rw [prepareHullCells_out]
        exact List.mem_flatMap.mpr ⟨other, List.mem_cons_of_mem row hOther, List.mem_map.mpr ⟨u, hu, rfl⟩⟩
      exact (prepareHullCells_separated_labels r _ S hIncident hCone haAll hbAll (hAcross other hOther)
        (hSites row List.mem_cons_self) (hSites other (List.mem_cons_of_mem row hOther))).mono le_rfl interior_subset

private def meshNode (entry : Triangle × Write) : Node Write := ⟨entry.1, entry.2, []⟩

def prepareFinestAreaMesh (r : ℝ) (rows : List HullCellInput) : Counted (Array (Node Write)) :=
  let cells := prepareHullCells r rows
  ⟨(cells.out.map meshNode).toArray, cells.steps + 12 * cells.out.length + 8⟩

theorem prepareFinestAreaMesh_budget (r : ℝ) (rows : List HullCellInput) (a : Nat)
    (hVertices : rows.length ≤ a) (hDegrees : hullDegreeSum rows ≤ 12 * a) :
    (prepareFinestAreaMesh r rows).out.size ≤ 68 * a ∧
    (prepareFinestAreaMesh r rows).steps ≤ (31616 * ((12 * a + 2).log2 + 5) + 1464) * a + 12 := by
  obtain ⟨hCount, hTime⟩ := prepareHullCells_linear_budget r rows a hVertices hDegrees
  simp only [prepareFinestAreaMesh, List.size_toArray, List.length_map]
  refine ⟨hCount, ?_⟩
  have hCopy := Nat.mul_le_mul_left 12 hCount
  rw [Nat.add_mul] at hTime ⊢
  omega

theorem prepareFinestAreaMesh_correct {ws : List Write} (hull : HullIncidence ws) (hNonempty : ws ≠ [])
    (hSlope : Set.InjOn Prod.fst (liftedSites ws))
    (hTurn : ∀ a ∈ liftedSites ws, ∀ b ∈ liftedSites ws, b ≠ a →
      ∀ c ∈ liftedSites ws, c ≠ a → b ≠ c → orient a.1 b.1 c.1 ≠ 0)
    {r : ℝ} (hr : 0 < r) (rows : List HullCellInput)
    (hLabels : rows.map HullCellInput.site = hull.vertices)
    (hNeighbors : ∀ row ∈ rows, row.incident.toFinset = hull.incident row.site)
    (hDistinct : rows.Pairwise fun a b => a.site.lift.1 ≠ b.site.lift.1) :
    let mesh := (prepareFinestAreaMesh r rows).out
    Mesh (queryRectangle r) mesh ∧ ∀ (i : Nat) (c : Node Write), mesh[i]? = some c →
      c.triangle.closed ⊆ Cell (queryRectangle r) (liftedSites ws) c.label.lift := by
  let mesh := (prepareFinestAreaMesh r rows).out
  let entries := (prepareHullCells r rows).out
  let nodes := entries.map meshNode
  let concrete := hull.toLiftHull hTurn
  have hVertex (row : HullCellInput) (hm : row ∈ rows) : row.site ∈ hull.vertices :=
    hLabels ▸ List.mem_map_of_mem hm
  have hSites (row : HullCellInput) (hm : row ∈ rows) : row.site.lift ∈ liftedSites ws :=
    ⟨row.site, hull.fromInput row.site (hVertex row hm), rfl⟩
  have hIncident (row : HullCellInput) (hm : row ∈ rows) (z : Lift) (hz : z ∈ row.incident) : z ∈ liftedSites ws := by
    have hOwned : z ∈ hull.incident row.site := hNeighbors row hm ▸ List.mem_toFinset.mpr hz
    exact (hull.incidentSites row.site (hVertex row hm) hOwned).1
  have hCone (row : HullCellInput) (hm : row ∈ rows) : ConeGenerated (liftedSites ws) row.site.lift row.incident.toFinset := by
    rw [hNeighbors row hm]
    exact concrete.cone row.site (hVertex row hm)
  have hPair : nodes.Pairwise (fun a b => Disjoint (interior a.triangle.closed) (interior b.triangle.closed)) := by
    change (entries.map meshNode).Pairwise _
    rw [List.pairwise_map]
    exact prepareHullCells_separated r rows (liftedSites ws) hSites hIncident hCone hDistinct
  have hLookup (i : Nat) (c : Node Write) : mesh[i]? = some c ↔ nodes[i]? = some c := by
    change nodes.toArray[i]? = some c ↔ nodes[i]? = some c
    simp
  change Mesh (queryRectangle r) mesh ∧ _
  constructor
  · constructor
    · intro q hq
      have hUnion := hull.positive_cells_cover hNonempty (queryRectangle_compact r).isClosed
        (queryRectangle_closure hr) hSlope
      rw [hUnion] at hq
      obtain ⟨z, hz, hCell⟩ := Set.mem_iUnion₂.mp hq
      obtain ⟨hzVertex, hPositive⟩ := Finset.mem_filter.mp hz
      have hzSite : z ∈ liftedSites hull.vertices := (liftedSites_finite hull.vertices).mem_toFinset.mp hzVertex
      obtain ⟨w, hw, rfl⟩ := hzSite
      have hwRows : w ∈ rows.map HullCellInput.site := hLabels.symm ▸ hw
      obtain ⟨row, hRow, rfl⟩ := List.mem_map.mp hwRows
      obtain ⟨t, ht, hQ⟩ := prepareHullCells_cover r rows (liftedSites ws) hIncident hCone row hRow hPositive hCell
      have hNode : meshNode (t, row.site) ∈ nodes := List.mem_map_of_mem ht
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hNode
      exact ⟨i, meshNode (t, row.site), (hLookup _ _).mpr hi, hQ⟩
    · intro i j a b ha hb hOverlap
      obtain ⟨hi, hA⟩ := List.getElem?_eq_some_iff.mp ((hLookup i a).mp ha)
      obtain ⟨hj, hB⟩ := List.getElem?_eq_some_iff.mp ((hLookup j b).mp hb)
      obtain ⟨q, hqA, hqB⟩ := hOverlap
      rcases lt_trichotomy i j with hij | he | hji
      · have hNo := List.pairwise_iff_getElem.mp hPair i j hi hj hij
        rw [hA, hB] at hNo
        exact (Set.disjoint_left.mp hNo hqA hqB).elim
      · exact he
      · have hNo := List.pairwise_iff_getElem.mp hPair j i hj hi hji
        rw [hA, hB] at hNo
        exact (Set.disjoint_left.mp hNo hqB hqA).elim
  · intro i c hc
    have hMem : c ∈ nodes := List.mem_of_getElem? ((hLookup i c).mp hc)
    obtain ⟨⟨t, w⟩, hEntry, rfl⟩ := List.mem_map.mp hMem
    exact prepareHullCells_triangle_subset r rows (liftedSites ws) hIncident hCone hEntry

end ConvexLean.AreaEnvelope
