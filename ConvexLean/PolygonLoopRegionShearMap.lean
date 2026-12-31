import ConvexLean.PolygonCutChildModels

/-! A horizontal shear carries a certified polygon to the same labelled
boundary in the new coordinates. The coefficient may be chosen externally. -/

namespace ConvexLean.PolygonVisibility

open scoped Topology

noncomputable section

variable {n : ℕ} {P Q : Input n} {R : Set Point}

theorem shear_segment_image (k : ℝ) (a b : Point) :
    shear k '' segment ℝ a b = segment ℝ (shear k a) (shear k b) :=
  image_segment ℝ (shearMap k).toAffineMap a b

theorem shear_openSegment_image (k : ℝ) (a b : Point) :
    shear k '' openSegment ℝ a b = openSegment ℝ (shear k a) (shear k b) :=
  image_openSegment ℝ (shearMap k).toAffineMap a b

private theorem shear_mem_image_iff (k : ℝ) (A : Set Point) (x : Point) :
    shear k x ∈ shear k '' A ↔ x ∈ A := by
  constructor
  · rintro ⟨y,hy,he⟩
    exact (shear_injective k he) ▸ hy
  · exact fun hx => ⟨x,hx,rfl⟩

private def PolygonSides.mapShear (S : PolygonSides P R) (k : ℝ)
    (coordinates : ∀ i, Q.pt i = shear k (P.pt i)) : PolygonSides Q (shear k '' R) := by
  let f := shearHomeomorph k
  have hFront : shear k '' frontier R = frontier (shear k '' R) := f.image_frontier R
  refine ⟨S.sides,f.isClosed_image.mpr S.closed,?_,S.distinctEndpoints,?_,?_,?_⟩
  · intro i
    rw [coordinates,← hFront,shear_mem_image_iff]
    exact S.vertices i
  · intro e he
    rw [coordinates e.1,coordinates e.2,← shear_segment_image,← hFront]
    exact Set.image_mono (S.onFrontier e he)
  · intro x hx
    rw [← hFront] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    obtain ⟨e,he,hOn⟩ := S.cover y hy
    exact ⟨e,he,by simpa only [coordinates,← shear_segment_image,shear_mem_image_iff] using hOn⟩
  · intro e he g hg x hVertex hOnE hOnG
    obtain ⟨y,rfl⟩ := f.surjective x
    apply S.uniqueSide e he g hg y (fun i h => hVertex i (by change shear k y = Q.pt i; rw [h,coordinates]))
    · simpa only [show f y = shear k y from rfl,coordinates,← shear_segment_image,shear_mem_image_iff] using hOnE
    · simpa only [show f y = shear k y from rfl,coordinates,← shear_segment_image,shear_mem_image_iff] using hOnG

private theorem PolygonSides.mapShear_left (S : PolygonSides P R) (k : ℝ)
    (coordinates : ∀ i, Q.pt i = shear k (P.pt i)) (hLeft : S.LeftNeighborhood) :
    (S.mapShear k coordinates).LeftNeighborhood := by
  let f := shearHomeomorph k
  intro edge he y hy
  rw [coordinates edge.1,coordinates edge.2,← shear_openSegment_image] at hy
  obtain ⟨x,hx,rfl⟩ := hy
  obtain ⟨δ,hδ,hLocal⟩ := hLeft edge he x hx
  have hPre : f.symm ⁻¹' Metric.ball x δ ∈ nhds (f x) := by
    apply f.symm.continuous.continuousAt.preimage_mem_nhds
    rw [f.symm_apply_apply]
    exact Metric.ball_mem_nhds _ hδ
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp hPre
  refine ⟨r,hr,fun z hz => ?_⟩
  let w := f.symm z
  have hInside : w ∈ Metric.ball x δ := hBall hz
  have hzEq : shear k w = z := f.apply_symm_apply z
  rw [coordinates edge.1,coordinates edge.2,← hzEq,orient_shear,shear_mem_image_iff]
  exact hLocal w hInside

def LoopRegion.mapShear (model : LoopRegion P R) (k : ℝ)
    (coordinates : ∀ i, Q.pt i = shear k (P.pt i)) : LoopRegion Q (shear k '' R) where
  sides := model.sides.mapShear k coordinates
  boundary := ⟨model.boundary.next,model.boundary.incoming,model.boundary.outgoing,
    model.boundary.distinctNeighbors,model.boundary.incident⟩
  order := model.order
  left := model.sides.mapShear_left k coordinates model.left
  compact := (shearHomeomorph k).isCompact_image.mpr model.compact
  exterior := by
    let f := shearHomeomorph k
    change IsPreconnected (f '' R)ᶜ
    rw [← Set.image_compl_eq f.bijective]
    exact f.isPreconnected_image.mpr model.exterior

end
end ConvexLean.PolygonVisibility
