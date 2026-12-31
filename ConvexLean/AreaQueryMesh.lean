import ConvexLean.AreaFinestLabels

/-! Prepare the query rectangle and the measured finest optimizer mesh
with the label certificates required by point location. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open AreaBuckets (HullIncidence LiftHull SubdivisionLocator TaggedQuery Write liftedSites)
open AreaPointLocation (Hierarchy Mesh Node Verified)
open Cost (Counted)

structure QueryMesh {ws : List Write} (hull : LiftHull ws) (queries : List TaggedQuery) where
  radius : ℝ
  nodes : Array (Node Write)
  mesh : Mesh (queryRectangle radius) nodes
  owns : ∀ {i : Nat} {node : Node Write}, nodes[i]? = some node → node.label ∈ hull.vertices
  optimal : ∀ {i : Nat} {node : Node Write}, nodes[i]? = some node →
    node.triangle.closed ⊆ Cell (queryRectangle radius) (liftedSites ws) node.label.lift
  contains : ∀ q ∈ queries, q.query.point ∈ interior (queryRectangle radius)

def prepareQueryMesh {ws : List Write} (hull : HullIncidence ws) (hNonempty : ws ≠ [])
    (hSlope : Set.InjOn Prod.fst (liftedSites ws))
    (hTurn : ∀ a ∈ liftedSites ws, ∀ b ∈ liftedSites ws, b ≠ a →
      ∀ c ∈ liftedSites ws, c ≠ a → b ≠ c → orient a.1 b.1 c.1 ≠ 0)
    (queries : List TaggedQuery) (rows : List HullCellInput)
    (hLabels : rows.map HullCellInput.site = hull.vertices)
    (hNeighbors : ∀ row ∈ rows, row.incident.toFinset = hull.incident row.site)
    (hDistinct : rows.Pairwise fun a b => a.site.lift.1 ≠ b.site.lift.1) :
    Counted (QueryMesh (hull.toLiftHull hTurn) queries) := by
  let radius := queryRadius queries
  let plan := prepareFinestAreaMesh radius.out rows
  have hRadius := queryRadius_verified queries
  have hMesh := prepareFinestAreaMesh_correct hull hNonempty hSlope hTurn hRadius.1
    rows hLabels hNeighbors hDistinct
  refine ⟨⟨radius.out, plan.out, hMesh.1, ?_, ?_, hRadius.2.1⟩, radius.steps + plan.steps + 8⟩
  · intro i node hNode
    obtain ⟨row, hr, hEq⟩ := prepareFinestAreaMesh_label_source radius.out rows hNode
    rw [hEq]
    change row.site ∈ hull.vertices
    rw [← hLabels]
    exact List.mem_map_of_mem hr
  · exact fun {_ _} h => hMesh.2 _ _ h

theorem prepareQueryMesh_budget {ws : List Write} (hull : HullIncidence ws) (hNonempty : ws ≠ [])
    (hSlope : Set.InjOn Prod.fst (liftedSites ws))
    (hTurn : ∀ a ∈ liftedSites ws, ∀ b ∈ liftedSites ws, b ≠ a →
      ∀ c ∈ liftedSites ws, c ≠ a → b ≠ c → orient a.1 b.1 c.1 ≠ 0)
    (queries : List TaggedQuery) (rows : List HullCellInput)
    (hLabels : rows.map HullCellInput.site = hull.vertices)
    (hNeighbors : ∀ row ∈ rows, row.incident.toFinset = hull.incident row.site)
    (hDistinct : rows.Pairwise fun a b => a.site.lift.1 ≠ b.site.lift.1)
    (a : Nat) (hVertices : rows.length ≤ a) (hDegrees : hullDegreeSum rows ≤ 12 * a) :
    let result := prepareQueryMesh hull hNonempty hSlope hTurn queries rows hLabels hNeighbors hDistinct
    result.out.nodes.size ≤ 68 * a ∧
      result.steps ≤ (31616 * ((12 * a + 2).log2 + 5) + 1464) * a + 12 * queries.length + 26 := by
  let radius := queryRadius queries
  let plan := prepareFinestAreaMesh radius.out rows
  have hTime : radius.steps = 12 * queries.length + 6 := (queryRadius_verified queries).2.2
  have hPlan := prepareFinestAreaMesh_budget radius.out rows a hVertices hDegrees
  change plan.out.size ≤ 68 * a ∧ plan.steps ≤ _ at hPlan
  change plan.out.size ≤ 68 * a ∧ radius.steps + plan.steps + 8 ≤ _
  exact ⟨hPlan.1, by omega⟩

def QueryMesh.locator {ws : List Write} {hull : LiftHull ws} {queries : List TaggedQuery}
    (mesh : QueryMesh hull queries) (T : Hierarchy Write) (default : Write)
    (hV : Verified (queryRectangle mesh.radius) T.root T.rest) (hLast : T.last = mesh.nodes) :
    SubdivisionLocator hull queries :=
  AreaPointLocation.AreaBackend.subdivisionLocator hull queries T default hV mesh.contains
    (AreaPointLocation.AreaBackend.labels_of_cells hull T (queryRectangle mesh.radius)
      (fun h => mesh.owns (hLast ▸ h)) (fun h => mesh.optimal (hLast ▸ h)))

end ConvexLean.AreaEnvelope
