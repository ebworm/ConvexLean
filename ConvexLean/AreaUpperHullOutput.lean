import ConvexLean.AreaUpperCellMesh
import ConvexLean.AreaHullIncidence
import ConvexLean.AreaFinestMesh

/-! The upper hull supplies one physical write and a strict optimizer
query per active row, together with its exact upper incidences. -/

noncomputable section

namespace ConvexLean.AreaBuckets

open AreaEnvelope (Cell Lift UpperHullEdge value queryRectangle queryRectangle_compact queryRectangle_closure HullCellInput)

def StrictSupport (sites : Set Lift) (w : Lift) (q : Point) : Prop :=
  ∀ v ∈ sites, v ≠ w → value q v < value q w

structure UpperWriteRow where
  site : Write
  strictQuery : Point
  neighbors : List Lift

def UpperWriteRow.cellInput (row : UpperWriteRow) : HullCellInput := ⟨row.site, row.neighbors⟩

structure UpperHullOutput (ws : List Write) where
  rows : List UpperWriteRow
  fromInput : ∀ row ∈ rows, row.site ∈ ws
  strict : ∀ row ∈ rows, StrictSupport (liftedSites ws) row.site.lift row.strictQuery
  completeSites : ∀ z ∈ liftedSites ws, (∃ q, StrictSupport (liftedSites ws) z q) →
    ∃ row ∈ rows, row.site.lift = z
  distinctRows : rows.Pairwise fun a b => a.site.lift.1 ≠ b.site.lift.1
  neighborsNodup : ∀ row ∈ rows, row.neighbors.Nodup
  neighborsExact : ∀ row ∈ rows, ∀ z, z ∈ row.neighbors ↔
    z ∈ liftedSites ws ∧ z ≠ row.site.lift ∧ UpperHullEdge (liftedSites ws) row.site.lift z

theorem UpperHullOutput.row_site {ws : List Write} (hull : UpperHullOutput ws)
    {row : UpperWriteRow} (hr : row ∈ hull.rows) : row.site.lift ∈ liftedSites ws :=
  ⟨row.site, hull.fromInput row hr, rfl⟩

theorem UpperHullOutput.positive_cells_cover {ws : List Write} (hull : UpperHullOutput ws) (hNonempty : ws ≠ [])
    (hSlope : Set.InjOn Prod.fst (liftedSites ws)) {R : Set Point}
    (hClosed : IsClosed R) (hClosure : closure (interior R) = R) {q : Point} (hq : q ∈ R) :
    ∃ row ∈ hull.rows, (interior (Cell R (liftedSites ws) row.site.lift)).Nonempty ∧
      q ∈ Cell R (liftedSites ws) row.site.lift := by
  classical
  let S := (liftedSites_finite ws).toFinset
  have hSites : (S : Set Lift) = liftedSites ws := (liftedSites_finite ws).coe_toFinset
  have hS : S.Nonempty := by
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil ws hNonempty
    exact ⟨w.lift, (liftedSites_finite ws).mem_toFinset.mpr ⟨w, hw, rfl⟩⟩
  have hSlo : Set.InjOn Prod.fst (S : Set Lift) := hSites.symm ▸ hSlope
  have hCover := AreaEnvelope.retained_cells_cover_closed_region hClosed hClosure S hS hSlo
  rw [hCover] at hq
  obtain ⟨u, hu, hIn⟩ := Set.mem_iUnion₂.mp hq
  obtain ⟨huS, hPositive⟩ := Finset.mem_filter.mp hu
  change u ∈ (S : Set Lift) at huS
  rw [hSites] at huS hPositive hIn
  obtain ⟨base, hBase⟩ := hPositive
  have hStrict : StrictSupport (liftedSites ws) u base := by
    intro v hv hNe
    have hDifferent : u.1 ≠ v.1 := fun he => hNe (hSlope huS hv he).symm
    exact AreaEnvelope.value_strict_inside_cell hDifferent hv hBase
  obtain ⟨row, hRow, he⟩ := hull.completeSites u huS ⟨base, hStrict⟩
  exact ⟨row, hRow, by rw [he]; exact ⟨base, hBase⟩, by rwa [he]⟩

theorem UpperHullOutput.rectangle_cells_cover {ws : List Write} (hull : UpperHullOutput ws) (hNonempty : ws ≠ [])
    (hSlope : Set.InjOn Prod.fst (liftedSites ws)) {r : ℝ} (hr : 0 < r) {q : Point}
    (hq : q ∈ queryRectangle r) :
    ∃ row ∈ hull.rows, (interior (Cell (queryRectangle r) (liftedSites ws) row.site.lift)).Nonempty ∧
      q ∈ Cell (queryRectangle r) (liftedSites ws) row.site.lift :=
  hull.positive_cells_cover hNonempty hSlope (queryRectangle_compact r).isClosed (queryRectangle_closure hr) hq

end ConvexLean.AreaBuckets
