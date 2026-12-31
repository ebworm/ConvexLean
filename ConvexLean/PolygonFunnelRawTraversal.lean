import ConvexLean.PolygonFunnelDirectoryGeometry

/-! Run the parent traversal from raw conforming face rows and account for
its directory preparation. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

/-- The opposite vertex of a far triangle is a frontier anchor away from
the shared portal. -/
theorem PortalSplit.anchor_of_opposite_vertex {p q t : Fin n} (S : PolygonSides P R)
    (split : PortalSplit R (P.pt p) (P.pt q))
    (hFar : P.pt t ∈ split.far) (hSide : orient (P.pt p) (P.pt q) (P.pt t) ≠ 0) :
    ∃ x ∈ split.far \ segment ℝ (P.pt p) (P.pt q), x ∈ frontier R := by
  refine ⟨P.pt t,⟨hFar,?_⟩,S.vertices t⟩
  exact fun h => hSide (segment_collinear h)

/-- The opposite vertex has not been introduced by any earlier triangle
on the near side of its entering portal. -/
theorem PortalSplit.opposite_vertex_not_seen {p q t : Fin n}
    (split : PortalSplit R (P.pt p) (P.pt q))
    (hFar : P.pt t ∈ split.far) (hSide : orient (P.pt p) (P.pt q) (P.pt t) ≠ 0)
    (seen : List (Fin n)) (hNear : ∀ v ∈ seen, P.pt v ∈ split.near) : t ∉ seen := by
  intro hSeen
  have hOn : P.pt t ∈ segment ℝ (P.pt p) (P.pt q) :=
    split.shared ▸ (show P.pt t ∈ split.near ∩ split.far from ⟨hNear t hSeen,hFar⟩)
  exact hSide (segment_collinear hOn)

end

end ConvexLean.PolygonVisibility.ParentJournal

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal

open Cost (Counted)
open MeetingTree (Tree)

noncomputable section

variable {n faces : ℕ}

/-- Build the directed triangle directory and execute its counted parent
traversal, starting at the supplied boundary face entry. -/
def runFromTriangles (P : Input n) (triangles : RawTriangles n faces) (entry : Option (Entry faces))
    (step : Step n) (chain : Tree n) (state : State n) : Counted (Option (State n)) :=
  let directory := buildDirectory triangles
  let visited := runFromDirectory P directory.out entry step chain state
  ⟨visited.out,directory.steps+visited.steps+8⟩

/-- The bound includes all raw edge preparation, directed face visits,
local funnel operations, and correct distinct writes. -/
theorem runFromTriangles_verified {P : Input n} {triangles : RawTriangles n faces}
    {entry : Option (Entry faces)} {step : Step n} {budget : ℕ} {parent : Fin n → Option (Fin n)}
    {plan : Plan n} {visited : List (Fin faces)} {chain : Tree n} {state final : State n}
    (hVisit : DirectoryVisits (buildDirectory triangles).out entry plan visited) (hDistinct : visited.Nodup)
    (hRun : CorrectRun P step budget parent plan chain state final)
    (hExisting : ∀ edge ∈ state.writes, parent edge.1 = some edge.2)
    (hInitial : (state.writes.map Prod.fst).Nodup) :
    (runFromTriangles P triangles entry step chain state).out = some final ∧
      (runFromTriangles P triangles entry step chain state).steps ≤
        110*((3*faces).log2+2)*max 1 (3*faces)+(budget+379)*faces+88 ∧
      final.writes.length = state.writes.length+plan.size ∧
      (∀ edge ∈ final.writes, parent edge.1 = some edge.2) ∧ (final.writes.map Prod.fst).Nodup := by
  obtain ⟨hOut,hTraverse,hLength,hRows,hLabels⟩ := runFromDirectory_verified hVisit hDistinct hRun hExisting hInitial
  have hBuild := buildDirectory_steps triangles
  refine ⟨hOut,?_,hLength,hRows,hLabels⟩
  change (buildDirectory triangles).steps +
    (runFromDirectory P (buildDirectory triangles).out entry step chain state).steps+8 ≤ _
  simp only [Nat.add_mul] at hTraverse ⊢
  omega

end

end ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal
