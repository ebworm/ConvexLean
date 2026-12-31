import ConvexLean.PolygonSpatialReportedProgram
import ConvexLean.PolygonFunnelBoundaryEntries

/-! A supplied, certified boundary triangulation yields an actual
visibility report and a concrete maximum-area solver. -/

noncomputable section

namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)
open FanPrepare FunnelTraversal

variable {n faces : ℕ} {P : Input n} {R : Set Point} {S : PolygonSides P R} [NeZero n]

def maximizeSpatialAreaFromBoundaryTriangles (F : FanModel P R) (order : Fin n ≃ Fin n) (hn : 1 < n)
    (trees : ∀ r : Fin n, RootPaths P R r) (hNo : BoundaryNoncrossing (BoundaryOrder.ofEnumeration order hn) trees)
    (triangles : RawTriangles n faces) (next : Vector (Fin n) n)
    (hExists : ∀ root, ∃ entry, (triangles.occurrence entry).first = root ∧ (triangles.occurrence entry).second = next.get root)
    (hGeometry : ∀ root entry, (triangles.occurrence entry).first = root → (triangles.occurrence entry).second = next.get root →
      IndexedTreeEntry.Certified P R triangles root ⟨next.get root, some entry⟩)
    (size : Option ℕ) : Counted (Option (EmptyDagSolve.WeightedCandidate n)) :=
  let reported := reportFromBoundaryTriangles order hn trees F.generalPosition hNo triangles next hExists hGeometry
  let complete : reported.out.Complete :=
    (reportFromBoundaryTriangles_verified order hn trees F.generalPosition hNo F.horizontal triangles next hExists hGeometry).1
  maximizeSpatialAreaFromReport F reported complete size

theorem maximizeSpatialAreaFromBoundaryTriangles_verified (B : S.CyclicBoundary) (F : FanModel P R) (hCompact : IsCompact R)
    (order : Fin n ≃ Fin n) (hn : 1 < n) (trees : ∀ r : Fin n, RootPaths P R r)
    (hNo : BoundaryNoncrossing (BoundaryOrder.ofEnumeration order hn) trees)
    (triangles : RawTriangles n faces) (next : Vector (Fin n) n) (hFaces : faces ≤ n)
    (hExists : ∀ root, ∃ entry, (triangles.occurrence entry).first = root ∧ (triangles.occurrence entry).second = next.get root)
    (hGeometry : ∀ root entry, (triangles.occurrence entry).first = root → (triangles.occurrence entry).second = next.get root →
      IndexedTreeEntry.Certified P R triangles root ⟨next.get root, some entry⟩)
    (size : Option ℕ) (hSize : ∀ t, size = some t → 3 ≤ t) :
    let result := maximizeSpatialAreaFromBoundaryTriangles F order hn trees hNo triangles next hExists hGeometry size
    let m := (visibleEdges P R).card
    ContainedBest P R size result.out ∧
      result.steps ≤ 7000 * ((n ^ 2 + m) * (n.log2 + 2)) +
        (432 * spatialFanFactor + 14743800964) * (m * ((AreaRecurrence.layerCount size + 1) * (n.log2 + 4) ^ 4)) + 2 := by
  let reported := reportFromBoundaryTriangles order hn trees F.generalPosition hNo triangles next hExists hGeometry
  let complete : reported.out.Complete :=
    (reportFromBoundaryTriangles_verified order hn trees F.generalPosition hNo F.horizontal triangles next hExists hGeometry).1
  have hReport := reportFromBoundaryTriangles_rate order hn trees F.generalPosition hNo F.horizontal triangles next hFaces hExists hGeometry
  obtain ⟨hCorrect, hWork⟩ := maximizeSpatialAreaFromReport_verified B F hCompact reported complete size hSize
  exact ⟨hCorrect, hWork.trans (Nat.add_le_add_right (Nat.add_le_add_right hReport _) _)⟩

end ConvexLean.PolygonVisibility.ParentJournal
