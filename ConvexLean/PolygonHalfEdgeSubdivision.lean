import ConvexLean.PolygonHalfEdgeCyclicOrder
import ConvexLean.PolygonMeshFromWinding
import ConvexLean.PolygonCutChildModels

namespace ConvexLean.PolygonVisibility.HalfEdge

open scoped Topology
open MonotoneTriangulation (polygon_regular_closed)

noncomputable section

variable {n m : Nat} {P : Input n} {R : Set Point}

private theorem cyclic_corner {size : Nat} {Q : Input size} {S : PolygonSides Q R}
    (B : S.CyclicBoundary) {a p b : Fin size} (hA : (a,p) ∈ S.sides) (hB : (p,b) ∈ S.sides) :
    a ≠ b ∧ ∀ e ∈ S.sides, (e.1 = p ∨ e.2 = p) → e = (a,p) ∨ e = (p,b) := by
  have hPrev : a = B.next.symm p := by
    rcases B.incident p (a,p) hA (Or.inr rfl) with h | h
    · exact congrArg Prod.fst h
    · exact (S.distinctEndpoints _ hA (congrArg Prod.fst h)).elim
  have hNext : b = B.next p := by
    rcases B.incident p (p,b) hB (Or.inl rfl) with h | h
    · exact (S.distinctEndpoints _ hB (congrArg Prod.snd h).symm).elim
    · exact congrArg Prod.snd h
  rw [hPrev,hNext]
  exact ⟨B.distinctNeighbors p,B.incident p⟩

private def subInput (P : Input n) {k : Nat} (labels : Fin k ↪ Fin n) : Input k :=
  ⟨fun i => P.pt (labels i),P.distinct.comp labels.injective⟩

/-- The boundary labels of one simple filled cell of a subdivision.
    The rotation algorithm does not take these certificates as inputs. -/
structure InteriorBoundary (P : Input n) (edges : Edges n m) where
  size : Nat
  labels : Fin size ↪ Fin n
  region : Set Point
  model : LoopRegion (subInput P labels) region
  darts : List (Dart m)
  nonempty : darts ≠ []
  simple : (darts.map (source edges)).Nodup
  onBoundary : ∀ d ∈ darts, ∃ i : Fin size, endpoints edges d = (labels i,labels (model.boundary.next i))
  joined : ∀ a b, (b,a) ∈ clockwisePairs darts → destination edges a = source edges b

structure ExteriorBoundary (S : PolygonSides P R) (edges : Edges n m) where
  darts : List (Dart m)
  nonempty : darts ≠ []
  simple : (darts.map (source edges)).Nodup
  reversed : ∀ d ∈ darts, (destination edges d,source edges d) ∈ S.sides
  joined : ∀ a b, (b,a) ∈ clockwisePairs darts → destination edges a = source edges b

private theorem clockwisePair_members {row : List (Dart m)} {u v : Dart m} (h : (v,u) ∈ clockwisePairs row) :
    u ∈ row ∧ v ∈ row := by
  have hMaps := clockwisePairs_maps row
  exact ⟨hMaps.2 ▸ List.mem_map_of_mem h,hMaps.1.mem_iff.mp (List.mem_map_of_mem h)⟩

private theorem InteriorBoundary.edge_frontier {edges : Edges n m} (f : InteriorBoundary P edges)
    (d : Dart m) (hd : d ∈ f.darts) : segment ℝ (P.pt (source edges d)) (P.pt (destination edges d)) ⊆ frontier f.region := by
  obtain ⟨i,hEdge⟩ := f.onBoundary d hd
  have hU : source edges d = f.labels i := congrArg Prod.fst hEdge
  have hV : destination edges d = f.labels (f.model.boundary.next i) := congrArg Prod.snd hEdge
  rw [hU,hV]
  exact f.model.sides.onFrontier _ (f.model.boundary.outgoing i)

private theorem ExteriorBoundary.edge_frontier {S : PolygonSides P R} {edges : Edges n m} (f : ExteriorBoundary S edges)
    (d : Dart m) (hd : d ∈ f.darts) : segment ℝ (P.pt (source edges d)) (P.pt (destination edges d)) ⊆ frontier R := by
  rw [segment_symm]
  exact S.onFrontier _ (f.reversed d hd)

private theorem InteriorBoundary.closed_interior {edges : Edges n m} (f : InteriorBoundary P edges)
    (hX : Function.Injective fun i => (P.pt i).1) : closure (interior f.region) = f.region :=
  polygon_regular_closed f.model.sides f.model.left (hX.comp f.labels.injective)

private theorem InteriorBoundary.successor {edges : Edges n m} (f : InteriorBoundary P edges)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hNo : edges.toList.Nodup) (hRight : ∀ e ∈ edges.toList, (P.pt e.1).1 < (P.pt e.2).1)
    (hAvoid : ∀ d, Disjoint (openSegment ℝ (P.pt (source edges d)) (P.pt (destination edges d))) (interior f.region))
    {a b : Dart m} (h : (b,a) ∈ clockwisePairs f.darts) : (faceNext P edges).out.get a = b := by
  obtain ⟨ha,hb⟩ := clockwisePair_members h
  obtain ⟨i,hI⟩ := f.onBoundary a ha
  obtain ⟨j,hJ⟩ := f.onBoundary b hb
  have hNext : f.model.boundary.next i = j := f.labels.injective
    ((congrArg Prod.snd hI).symm.trans ((f.joined a b h).trans (congrArg Prod.fst hJ)))
  subst j
  have hIn := f.model.boundary.outgoing i
  have hOut := f.model.boundary.outgoing (f.model.boundary.next i)
  obtain ⟨hNe,hCorner⟩ := cyclic_corner f.model.boundary hIn hOut
  exact faceNext_of_local_polygon_sector f.model.sides f.model.left f.labels (fun _ => rfl) hGP hX edges hNo hRight
    hI hJ hIn hOut hNe hCorner hAvoid

private theorem ExteriorBoundary.successor {S : PolygonSides P R} {edges : Edges n m} (f : ExteriorBoundary S edges)
    (B : S.CyclicBoundary) (hLeft : S.LeftNeighborhood) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) (hNo : edges.toList.Nodup)
    (hRight : ∀ e ∈ edges.toList, (P.pt e.1).1 < (P.pt e.2).1)
    (hInside : ∀ d, segment ℝ (P.pt (source edges d)) (P.pt (destination edges d)) ⊆ R)
    {a b : Dart m} (h : (b,a) ∈ clockwisePairs f.darts) : (faceNext P edges).out.get a = b := by
  obtain ⟨ha,hb⟩ := clockwisePair_members h
  have hIn := f.reversed b hb
  have hOut := f.reversed a ha
  rw [← f.joined a b h] at hIn
  obtain ⟨hNe,hCorner⟩ := cyclic_corner B hIn hOut
  exact faceNext_of_exterior_sector S hLeft hGP hX edges hNo hRight (f.joined a b h) hIn hOut hNe.symm hCorner hInside

/-- From a conforming subdivision certificate, identify every computed
    orbit with one simple interior boundary or the reversed exterior. -/
theorem extracted_cycles_identify_subdivision (P : Input n) (edges : Edges n m) (model : LoopRegion P R)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hNo : edges.toList.Nodup) (hRight : ∀ e ∈ edges.toList, (P.pt e.1).1 < (P.pt e.2).1)
    (faces : List (InteriorBoundary P edges)) (outside : ExteriorBoundary model.sides edges)
    (hSubset : ∀ f ∈ faces, f.region ⊆ R)
    (hDisjoint : ∀ f ∈ faces, ∀ g ∈ faces, f ≠ g → Disjoint (interior f.region) (interior g.region))
    (hCover : ∀ d : Dart m, d ∈ outside.darts ∨ ∃ f ∈ faces, d ∈ f.darts) :
    let output := (extractFaceCycles P edges).out
    (∀ row ∈ output, (row.map (source edges)).Nodup ∧
      (CyclicRotation row outside.darts ∨ ∃ f ∈ faces, CyclicRotation row f.darts)) ∧
    (∃! row, row ∈ output ∧ CyclicRotation row outside.darts) ∧
    (∀ f ∈ faces, ∃! row, row ∈ output ∧ CyclicRotation row f.darts) := by
  intro output
  have hGlobal (d : Dart m) : segment ℝ (P.pt (source edges d)) (P.pt (destination edges d)) ⊆ R := by
    intro y hy
    rcases hCover d with h | ⟨f,hf,hd⟩
    · have hClose := frontier_subset_closure (outside.edge_frontier d h hy)
      rwa [model.sides.closed.closure_eq] at hClose
    · have hClose := frontier_subset_closure (f.edge_frontier d hd hy)
      rw [f.model.sides.closed.closure_eq] at hClose
      exact hSubset f hf hClose
  have hAvoid (f : InteriorBoundary P edges) (hf : f ∈ faces) (d : Dart m) :
      Disjoint (openSegment ℝ (P.pt (source edges d)) (P.pt (destination edges d))) (interior f.region) := by
    apply Set.disjoint_left.mpr
    intro y hy hIn
    have hy' := openSegment_subset_segment ℝ _ _ hy
    rcases hCover d with h | ⟨g,hg,hd⟩
    · exact Set.disjoint_left.mp disjoint_interior_frontier (interior_mono (hSubset f hf) hIn) (outside.edge_frontier d h hy')
    · by_cases he : f = g
      · exact Set.disjoint_left.mp disjoint_interior_frontier hIn (he.symm ▸ g.edge_frontier d hd hy')
      · have hFront := g.edge_frontier d hd hy'
        have hClose : y ∈ closure (interior g.region) :=
          (g.closed_interior hX).symm ▸ (g.model.sides.closed.closure_eq ▸ frontier_subset_closure hFront)
        obtain ⟨z,hZ,hG⟩ := mem_closure_iff_nhds.mp hClose _ (isOpen_interior.mem_nhds hIn)
        exact Set.disjoint_left.mp (hDisjoint f hf g hg he) hZ hG
  have hNonempty (row : List (Dart m)) (hr : row ∈ outside.darts :: faces.map InteriorBoundary.darts) : row ≠ [] := by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact outside.nonempty
    · obtain ⟨f,_,rfl⟩ := List.mem_map.mp hr
      exact f.nonempty
  have hSteps (row : List (Dart m)) (hr : row ∈ outside.darts :: faces.map InteriorBoundary.darts)
      (a b : Dart m) (h : (b,a) ∈ clockwisePairs row) : (faceNext P edges).out.get a = b := by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact outside.successor model.boundary model.left hGP hX hNo hRight hGlobal h
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hr
      exact f.successor hGP hX hNo hRight (hAvoid f hf) h
  have hContains (d : Dart m) : ∃ row ∈ outside.darts :: faces.map InteriorBoundary.darts, d ∈ row := by
    rcases hCover d with h | ⟨f,hf,h⟩
    · exact ⟨outside.darts,List.mem_cons_self,h⟩
    · exact ⟨f.darts,List.mem_cons_of_mem _ (List.mem_map_of_mem hf),h⟩
  have hSimple (row : List (Dart m)) (hr : row ∈ outside.darts :: faces.map InteriorBoundary.darts) :
      (row.map (source edges)).Nodup := by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact outside.simple
    · obtain ⟨f,_,rfl⟩ := List.mem_map.mp hr
      exact f.simple
  obtain ⟨hOutput,hFaces⟩ := extracted_cycles_match_certified_order P edges (faces.map InteriorBoundary.darts)
    outside.darts hNonempty hSteps hContains hSimple
  refine ⟨?_,extracted_cycle_rotation_unique P edges outside.darts outside.nonempty (hFaces outside.darts List.mem_cons_self),?_⟩
  · intro row hr
    obtain ⟨hNo,which,hWhich,hEq⟩ := hOutput row hr
    rcases List.mem_cons.mp hWhich with rfl | hInside
    · exact ⟨hNo,Or.inl hEq⟩
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hInside
      exact ⟨hNo,Or.inr ⟨f,hf,hEq⟩⟩
  · intro f hf
    exact extracted_cycle_rotation_unique P edges f.darts f.nonempty
      (hFaces f.darts (List.mem_cons_of_mem _ (List.mem_map_of_mem hf)))

end
end ConvexLean.PolygonVisibility.HalfEdge
