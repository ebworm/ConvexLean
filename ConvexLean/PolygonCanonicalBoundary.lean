import ConvexLean.PolygonCutChildModels
import ConvexLean.PolygonBoundaryOrder

/-! Constant-time successor and predecessor for the boundary labels. -/

namespace ConvexLean.PolygonVisibility

open ParentJournal (advance advance_eq_add_one)

variable {n : ℕ} {P : Input n} {R : Set Point}

def polygonLabelCycle (n : ℕ) [NeZero n] : Equiv.Perm (Fin n) where
  toFun i := i + 1
  invFun i := i - 1
  left_inv i := by simp
  right_inv i := by simp

theorem LoopRegion.next_eq_polygonLabelCycle [NeZero n] (model : LoopRegion P R) (hn : 1 < n) :
    model.boundary.next = polygonLabelCycle n := by
  apply Equiv.ext
  intro i
  exact (congrFun model.order i).trans (advance_eq_add_one hn i)

def LoopRegion.withLabelCycle [NeZero n] (model : LoopRegion P R) (hn : 1 < n) : LoopRegion P R :=
  let h := model.next_eq_polygonLabelCycle hn
  { model with
    boundary := {
      next := polygonLabelCycle n
      incoming := h ▸ model.boundary.incoming
      outgoing := h ▸ model.boundary.outgoing
      distinctNeighbors := h ▸ model.boundary.distinctNeighbors
      incident := h ▸ model.boundary.incident }
    order := funext fun i => (advance_eq_add_one hn i).symm }

theorem LoopRegion.withLabelCycle_eq [NeZero n] (model : LoopRegion P R) (hn : 1 < n) :
    model.withLabelCycle hn = model := by
  cases model with
  | mk sides boundary hOrder hLeft hCompact hExterior =>
    have h := (LoopRegion.mk sides boundary hOrder hLeft hCompact hExterior).next_eq_polygonLabelCycle hn
    cases boundary
    cases h
    rfl

end ConvexLean.PolygonVisibility
