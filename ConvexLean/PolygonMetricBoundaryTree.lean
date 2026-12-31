import ConvexLean.PolygonMetricPaths
import ConvexLean.PolygonTriangulationShear

namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)
open FunnelTraversal (IndexedTree)

noncomputable section

variable {n : Nat} {P : Input n} {R : Set Point}

def buildMetricBoundaryShortestPathTree [NeZero n] (P : Input n) (root : Fin n) : Counted (Option (IndexedTree n)) :=
  let mesh := preparePolygonTriangulation P
  match mesh.out with
  | none => ⟨none,mesh.steps+4⟩
  | some T =>
    let tree := buildMetricMeshShortestPathTree P T root
    ⟨tree.out,mesh.steps+tree.steps+8⟩

theorem buildMetricBoundaryShortestPathTree_verified [NeZero n] (model : LoopRegion P R) (hn : 3 ≤ n)
    (hGP : Projection.GeneralPosition P) (root : Fin n) :
    let result := buildMetricBoundaryShortestPathTree P root
    let trees := meshRootPaths model hn hGP
    ∃ tree, result.out = some tree ∧ tree.parent.get = rootParents trees root ∧
      (∀ v, tree.distance.get v = walkDistance P root ((trees root).paths v)) ∧
      result.steps ≤ 1200*(n+1)^2+180*(n.log2+2)*(n+1)+indexedTreeSteps n (n-2)+40*n+108*(n-2)+44 := by
  obtain ⟨mesh,hMesh,hValid,hCover,hCW,hBuild⟩ := preparePolygonTriangulation_verified P hGP model hn
  obtain ⟨tree,hOut,hParent,hDist,hSteps⟩ := buildMetricMeshShortestPathTree_verified model hn mesh hGP hCW hValid hCover root
  refine ⟨tree,?_,hParent,hDist,?_⟩
  · simp only [buildMetricBoundaryShortestPathTree,hMesh,hOut]
  · simp only [buildMetricBoundaryShortestPathTree,hMesh]
    omega

end
end ConvexLean.PolygonVisibility.ParentJournal
