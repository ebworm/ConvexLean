import ConvexLean.PolygonMetricSimilarity
import ConvexLean.PolygonCutChildModels

namespace ConvexLean.PolygonVisibility

open scoped Topology

noncomputable section

variable {n : Nat} {P : Input n} {R : Set Point}

private theorem similarity_mem_image_iff (k : ℝ) (x : Point) (S : Set Point) :
    similarity k x ∈ similarity k '' S ↔ x ∈ S := by
  constructor
  · rintro ⟨y,hy,he⟩
    exact similarity_injective k he ▸ hy
  · exact fun h => ⟨x,h,rfl⟩

def PolygonSides.similar (S : PolygonSides P R) (k : ℝ) : PolygonSides (similarInput P k) (similarity k '' R) := by
  let f := similarityHomeomorph k
  have hFront : similarity k '' frontier R = frontier (similarity k '' R) := f.image_frontier R
  refine ⟨S.sides,f.isClosed_image.mpr S.closed,?_,S.distinctEndpoints,?_,?_,?_⟩
  · intro v
    rw [← hFront,similarInput_pt,similarity_mem_image_iff]
    exact S.vertices v
  · intro e he
    rw [← hFront,similarInput_pt,similarInput_pt,← similarity_segment]
    exact Set.image_mono (S.onFrontier e he)
  · intro x hx
    rw [← hFront] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    obtain ⟨e,he,hOn⟩ := S.cover y hy
    refine ⟨e,he,?_⟩
    simpa only [similarInput_pt,← similarity_segment,similarity_mem_image_iff] using hOn
  · intro e he g hg x hNot hOnE hOnG
    obtain ⟨y,rfl⟩ := f.surjective x
    apply S.uniqueSide e he g hg y (fun i hi => hNot i (by
      change similarity k y = (similarInput P k).pt i
      rw [hi,similarInput_pt]))
    · rw [show f y = similarity k y from rfl,similarInput_pt,similarInput_pt,
        ← similarity_segment,similarity_mem_image_iff] at hOnE
      exact hOnE
    · rw [show f y = similarity k y from rfl,similarInput_pt,similarInput_pt,
        ← similarity_segment,similarity_mem_image_iff] at hOnG
      exact hOnG

theorem PolygonSides.leftNeighborhood_similar (S : PolygonSides P R) (k : ℝ) (hLeft : S.LeftNeighborhood) :
    (S.similar k).LeftNeighborhood := by
  let f := similarityHomeomorph k
  intro edge he y hy
  rw [similarInput_pt,similarInput_pt,← similarity_openSegment] at hy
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
  have hzEq : similarity k w = z := f.apply_symm_apply z
  have hOri : orient ((similarInput P k).pt edge.1) ((similarInput P k).pt edge.2) z =
      (1+k^2)*orient (P.pt edge.1) (P.pt edge.2) w := by
    rw [similarInput_pt,similarInput_pt,← hzEq,orient_similarity]
  have hPos : (0 : ℝ) < 1+k^2 := by positivity
  constructor
  · intro h
    have hW : 0 < orient (P.pt edge.1) (P.pt edge.2) w := (mul_pos_iff_of_pos_left hPos).mp (hOri ▸ h)
    exact ⟨w,(hLocal w hInside).1 hW,hzEq⟩
  · intro h hImage
    have hW : orient (P.pt edge.1) (P.pt edge.2) w < 0 :=
      lt_of_not_ge (fun he => (mul_nonneg hPos.le he).not_gt (hOri ▸ h))
    have hMem : w ∈ R := (similarity_mem_image_iff k w R).mp (hzEq.symm ▸ hImage)
    exact (hLocal w hInside).2 hW hMem

def PolygonSides.CyclicBoundary.similar {S : PolygonSides P R} (B : S.CyclicBoundary) (k : ℝ) :
    (S.similar k).CyclicBoundary := ⟨B.next,B.incoming,B.outgoing,B.distinctNeighbors,B.incident⟩

def LoopRegion.similar (model : LoopRegion P R) (k : ℝ) : LoopRegion (similarInput P k) (similarity k '' R) where
  sides := model.sides.similar k
  boundary := model.boundary.similar k
  order := model.order
  left := model.sides.leftNeighborhood_similar k model.left
  compact := (similarityHomeomorph k).isCompact_image.mpr model.compact
  exterior := by
    let f := similarityHomeomorph k
    change IsPreconnected (f '' R)ᶜ
    rw [← Set.image_compl_eq f.bijective]
    exact f.isPreconnected_image.mpr model.exterior

end
end ConvexLean.PolygonVisibility
