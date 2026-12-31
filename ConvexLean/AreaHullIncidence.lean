import ConvexLean.AreaExposedEdges
import ConvexLean.AreaLocationBackend

/-! Correct hull vertices and exposed incidences supply the support backend's
cone certificates and cover its query region with exposed optimizer cells. -/

noncomputable section

namespace ConvexLean.AreaBuckets

open AreaEnvelope (Cell ExposedIncident Lift)
open scoped Classical

theorem liftedSites_finite (ws : List Write) : (liftedSites ws).Finite := by
  have he : liftedSites ws = ((ws.map Write.lift).toFinset : Set Lift) := by
    ext z
    simp [liftedSites]
  rw [he]
  exact Finset.finite_toSet _

structure HullIncidence (ws : List Write) where
  vertices : List Write
  fromInput : ∀ w ∈ vertices, w ∈ ws
  extremes : liftedSites vertices = (convexHull ℝ (liftedSites ws)).extremePoints ℝ
  incident : Write → Finset Lift
  incidentSites : ∀ w ∈ vertices, (incident w : Set Lift) ⊆ liftedSites ws \ {w.lift}
  incidentComplete : ∀ w ∈ vertices, ∀ v ∈ liftedSites ws, v ≠ w.lift →
    ExposedIncident (liftedSites ws) w.lift v → v ∈ incident w

def HullIncidence.toLiftHull {ws : List Write} (hull : HullIncidence ws)
    (hTurn : ∀ a ∈ liftedSites ws, ∀ b ∈ liftedSites ws, b ≠ a →
      ∀ c ∈ liftedSites ws, c ≠ a → b ≠ c → orient a.1 b.1 c.1 ≠ 0) : LiftHull ws where
  vertices := hull.vertices
  fromInput := hull.fromInput
  incident := hull.incident
  incidentSites := fun w hw => (hull.incidentSites w hw).trans Set.sdiff_subset
  cone := by
    intro w hw
    have hSite : w.lift ∈ liftedSites ws := ⟨w, hull.fromInput w hw, rfl⟩
    have hVertex : w.lift ∈ (convexHull ℝ (liftedSites ws)).extremePoints ℝ := by
      rw [← hull.extremes]
      exact ⟨w, hw, rfl⟩
    exact AreaEnvelope.coneGenerated_of_hull_incident (liftedSites_finite ws) hVertex
      (hTurn w.lift hSite) (hull.incidentSites w hw) (hull.incidentComplete w hw)

theorem HullIncidence.vertex_cell_eq {ws : List Write} (hull : HullIncidence ws) (R : Set Point)
    (z : Lift) : Cell R (liftedSites hull.vertices) z = Cell R (liftedSites ws) z := by
  let S := liftedSites ws
  let E := liftedSites hull.vertices
  have hE : E ⊆ S := by
    change liftedSites hull.vertices ⊆ liftedSites ws
    rw [hull.extremes]
    exact extremePoints_convexHull_subset
  have hS := liftedSites_finite ws
  have hHull := closure_convexHull_extremePoints (hS.isCompact_convexHull (𝕜 := ℝ)) (convex_convexHull ℝ S)
  have hClosed : IsClosed (convexHull ℝ (liftedSites hull.vertices)) :=
    (liftedSites_finite hull.vertices).isClosed_convexHull (𝕜 := ℝ)
  change closure (convexHull ℝ ((convexHull ℝ (liftedSites ws)).extremePoints ℝ)) = convexHull ℝ S at hHull
  rw [← hull.extremes, hClosed.closure_eq] at hHull
  ext q
  constructor
  · intro h
    refine ⟨h.1, fun v hv => AreaEnvelope.optimum_extends_to_hull q E z h.2 v ?_⟩
    exact hHull.symm ▸ subset_convexHull ℝ S hv
  · exact fun h => ⟨h.1, fun v hv => h.2 v (hE hv)⟩

theorem HullIncidence.positive_cells_cover {ws : List Write} (hull : HullIncidence ws)
    (hNonempty : ws ≠ []) {R : Set Point} (hClosed : IsClosed R) (hClosure : closure (interior R) = R)
    (hSlope : Set.InjOn Prod.fst (liftedSites ws)) :
    let vertices := (liftedSites_finite hull.vertices).toFinset
    R = ⋃ z ∈ vertices.filter (fun z => (interior (Cell R (liftedSites ws) z)).Nonempty),
      Cell R (liftedSites ws) z := by
  let V := (liftedSites_finite hull.vertices).toFinset
  have hV : (V : Set Lift) = liftedSites hull.vertices := (liftedSites_finite hull.vertices).coe_toFinset
  have hSites : (liftedSites ws).Nonempty := by
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil ws hNonempty
    exact ⟨w.lift, ⟨w, hw, rfl⟩⟩
  have hHull : (convexHull ℝ (liftedSites ws)).Nonempty :=
    hSites.mono (subset_convexHull ℝ (liftedSites ws))
  have hExtreme := ((liftedSites_finite ws).isCompact_convexHull (𝕜 := ℝ)).extremePoints_nonempty hHull
  have hVNonempty : V.Nonempty := by
    rw [← Finset.coe_nonempty, hV, hull.extremes]
    exact hExtreme
  have hVSubset : (V : Set Lift) ⊆ liftedSites ws := by
    rw [hV, hull.extremes]
    exact extremePoints_convexHull_subset
  have hCover := AreaEnvelope.retained_cells_cover_closed_region hClosed hClosure V hVNonempty (hSlope.mono hVSubset)
  rw [hV] at hCover
  simpa only [hull.vertex_cell_eq R] using hCover

end ConvexLean.AreaBuckets
