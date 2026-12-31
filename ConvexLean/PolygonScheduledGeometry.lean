import ConvexLean.PolygonCrosscutGeodesics
import ConvexLean.PolygonScheduledCounting

/-! Derive the reporter's noncrossing certificate from the polygon geometry. -/
namespace ConvexLean.PolygonVisibility.ParentJournal

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {S : PolygonSides P R}

def BoundarySchedule.ofPolygon (B : S.CyclicBoundary) (F : FanModel P R)
    (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    (trees : ∀ r : Fin n, RootPaths P R r) (C : BoundaryOrder n) (hNext : ∀ p, C.next p = B.next p)
    (order : Fin n ≃ Fin n) (previous : Fin n → Fin n) (first : List (Change n))
    (events : List (Event n)) (initial : ParentMap n)
    (diffs : ScheduleDiffs order first events initial (rootParents trees)) (hFirst : first.length ≤ n)
    (hNo : (events.map fun e => (previous (order e.1), e.2.child)).Nodup)
    (hChange : ∀ e ∈ events, rootParents trees (previous (order e.1)) e.2.child ≠
      rootParents trees (C.next (previous (order e.1))) e.2.child) : BoundarySchedule P R where
  trees := trees
  boundary := C
  noncrossing := boundary_noncrossing_of_polygon B hLeft F.generalPosition hCompact F.horizontal F.exterior C hNext trees
  order := order
  previous := previous
  first := first
  events := events
  initial := initial
  diffs := diffs
  first_le := hFirst
  changes_nodup := hNo
  changes_parent := hChange

theorem BoundarySchedule.report_verified_from_polygon (B : S.CyclicBoundary) (F : FanModel P R)
    (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    (trees : ∀ r : Fin n, RootPaths P R r) (C : BoundaryOrder n) (hNext : ∀ p, C.next p = B.next p)
    (order : Fin n ≃ Fin n) (previous : Fin n → Fin n) (first : List (Change n))
    (events : List (Event n)) (initial : ParentMap n)
    (diffs : ScheduleDiffs order first events initial (rootParents trees)) (hFirst : first.length ≤ n)
    (hNo : (events.map fun e => (previous (order e.1), e.2.child)).Nodup)
    (hChange : ∀ e ∈ events, rootParents trees (previous (order e.1)) e.2.child ≠
      rootParents trees (C.next (previous (order e.1))) e.2.child) :
    let r := (BoundarySchedule.ofPolygon B F hLeft hCompact trees C hNext order previous first events initial
      diffs hFirst hNo hChange).report F.generalPosition
    r.out.Complete ∧ r.out.edges.length = (visibleEdges P R).card ∧
      r.steps ≤ 252 * (n + (visibleEdges P R).card + 1) :=
  (BoundarySchedule.ofPolygon B F hLeft hCompact trees C hNext order previous first events initial
    diffs hFirst hNo hChange).report_verified F F.generalPosition

end
end ConvexLean.PolygonVisibility.ParentJournal
