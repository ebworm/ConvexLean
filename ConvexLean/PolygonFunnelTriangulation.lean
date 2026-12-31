import ConvexLean.PolygonFunnelPortal

/-! A dual edge of a finite triangulated region induces a geometric portal when
the triangles incident to each point stay connected in the dual graph. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

noncomputable section

namespace PortalSplit

variable {ι : Type*} [Finite ι] {R : Set Point} {p q : Point}

private def faceSide (faces : ι → Set Point) (side : ι → Bool) (label : Bool) : Set Point :=
  ⋃ i : {i // side i = label}, faces i.1

omit [Finite ι] in
private theorem mem_faceSide {faces : ι → Set Point} {side : ι → Bool} {label : Bool} {z : Point} :
    z ∈ faceSide faces side label ↔ ∃ i, side i = label ∧ z ∈ faces i := by
  rw [faceSide,Set.mem_iUnion]
  exact ⟨fun ⟨i,hi⟩ => ⟨i.1,i.2,hi⟩,fun ⟨i,hs,hi⟩ => ⟨⟨i,hs⟩,hi⟩⟩

/-- A connected punctured neighborhood covered by the incident faces makes their
dual graph connected, provided contact inside that neighborhood is dual adjacency. -/
theorem dual_star_of_connected_patch (faces : ι → Set Point) (adjacent : ι → ι → Prop)
    (hClosed : ∀ i, IsClosed (faces i)) {z : Point} {patch : Set Point}
    (hConnected : IsPreconnected patch)
    (hCover : ∀ w ∈ patch, ∃ k, z ∈ faces k ∧ w ∈ faces k)
    (hTouch : ∀ k, z ∈ faces k → (patch ∩ faces k).Nonempty)
    (hAdj : ∀ k l, k ≠ l → z ∈ faces k → z ∈ faces l →
      (patch ∩ (faces k ∩ faces l)).Nonempty → adjacent k l)
    {i j : ι} (hi : z ∈ faces i) (hj : z ∈ faces j) :
    Relation.ReflTransGen (fun k l => adjacent k l ∧ z ∈ faces k ∧ z ∈ faces l) i j := by
  classical
  let reachable (k : ι) :=
    Relation.ReflTransGen (fun m n => adjacent m n ∧ z ∈ faces m ∧ z ∈ faces n) i k
  let part (s : ι → Prop) : Set Point := ⋃ k : {k // z ∈ faces k ∧ s k}, faces k.1
  have hClosedPart (s : ι → Prop) : IsClosed (part s) :=
    isClosed_iUnion_of_finite (fun k => hClosed k.1)
  have hMember {s : ι → Prop} {w : Point} :
      w ∈ part s ↔ ∃ k, z ∈ faces k ∧ s k ∧ w ∈ faces k := by
    change w ∈ (⋃ k : {k // z ∈ faces k ∧ s k}, faces k.1) ↔ _
    rw [Set.mem_iUnion]
    exact ⟨fun ⟨k,hw⟩ => ⟨k.1,k.2.1,k.2.2,hw⟩,
      fun ⟨k,hz,hs,hw⟩ => ⟨⟨k,hz,hs⟩,hw⟩⟩
  change reachable j
  by_contra hNo
  have hUnion : patch ⊆ part reachable ∪ part (fun k => ¬ reachable k) := by
    intro w hw
    obtain ⟨k,hz,hFace⟩ := hCover w hw
    by_cases hReach : reachable k
    · exact Or.inl (hMember.mpr ⟨k,hz,hReach,hFace⟩)
    · exact Or.inr (hMember.mpr ⟨k,hz,hReach,hFace⟩)
  obtain ⟨u,hu,huFace⟩ := hTouch i hi
  obtain ⟨v,hv,hvFace⟩ := hTouch j hj
  obtain ⟨w,hw,hLeft,hRight⟩ := isPreconnected_closed_iff.mp hConnected _ _
    (hClosedPart _) (hClosedPart _) hUnion
    ⟨u,hu,hMember.mpr ⟨i,hi,.refl,huFace⟩⟩ ⟨v,hv,hMember.mpr ⟨j,hj,hNo,hvFace⟩⟩
  obtain ⟨k,hzk,hReach,hFaceK⟩ := hMember.mp hLeft
  obtain ⟨l,hzl,hUnreach,hFaceL⟩ := hMember.mp hRight
  have hNe : k ≠ l := fun hEq => hUnreach (hEq ▸ hReach)
  exact hUnreach (hReach.tail ⟨hAdj k l hNe hzk hzl ⟨w,hw,hFaceK,hFaceL⟩,hzk,hzl⟩)

/-- In a conforming mesh, a punctured ball around a point sees only its incident
faces once the radius is sufficiently small. Each incident face meets the ball. -/
theorem dual_star_of_local_region (faces : ι → Set Point) (adjacent : ι → ι → Prop)
    (hClosed : ∀ i, IsClosed (faces i)) (hConvex : ∀ i, Convex ℝ (faces i))
    (hNontrivial : ∀ i, (faces i).Nontrivial) (hCover : (⋃ i, faces i) = R)
    (hLocal : ∀ z ∈ R, ∃ ε > 0, ∀ r, 0 < r → r ≤ ε →
      IsPreconnected ((Metric.ball z r ∩ R) \ {z}))
    (hAdj : ∀ k l, k ≠ l → (faces k ∩ faces l).Nontrivial → adjacent k l)
    {z : Point} {i j : ι} (hi : z ∈ faces i) (hj : z ∈ faces j) :
    Relation.ReflTransGen (fun k l => adjacent k l ∧ z ∈ faces k ∧ z ∈ faces l) i j := by
  have hz : z ∈ R := hCover ▸ Set.mem_iUnion.mpr ⟨i,hi⟩
  let outsideStar : Set Point := ⋃ k : {k // z ∉ faces k}, faces k.1
  have hOutsideClosed : IsClosed outsideStar := isClosed_iUnion_of_finite (fun k => hClosed k.1)
  have hAvoid : z ∉ outsideStar := by
    intro hz
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hz
    exact k.2 hk
  obtain ⟨δ,hδ,hAvoidBall⟩ := Metric.mem_nhds_iff.mp (hOutsideClosed.isOpen_compl.mem_nhds hAvoid)
  obtain ⟨ε,hε,hConnected⟩ := hLocal z hz
  let r := min δ ε
  have hr : 0 < r := lt_min hδ hε
  let patch := (Metric.ball z r ∩ R) \ {z}
  have hPatch : IsPreconnected patch := hConnected r hr (min_le_right _ _)
  apply dual_star_of_connected_patch faces adjacent hClosed hPatch _ _ _ hi hj
  · intro w hw
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp (hCover.symm ▸ hw.1.2)
    refine ⟨k,?_,hk⟩
    by_contra hMissing
    exact hAvoidBall (Metric.ball_subset_ball (min_le_left _ _) hw.1.1)
      (Set.mem_iUnion.mpr ⟨⟨k,hMissing⟩,hk⟩)
  · intro k hk
    obtain ⟨w,hw,hNe⟩ := (hNontrivial k).exists_ne z
    have hClosure : z ∈ closure (openSegment ℝ z w) :=
      segment_subset_closure_openSegment (left_mem_segment ℝ z w)
    obtain ⟨u,hu,hOpen⟩ := mem_closure_iff_nhds.mp hClosure _ (Metric.ball_mem_nhds _ hr)
    have hFace := (hConvex k).segment_subset hk hw (openSegment_subset_segment ℝ _ _ hOpen)
    have hRegion : u ∈ R := hCover ▸ Set.mem_iUnion.mpr ⟨k,hFace⟩
    have hDiff : u ≠ z := fun hEq => hNe.symm (left_mem_openSegment_iff.mp (hEq ▸ hOpen))
    exact ⟨u,⟨⟨hu,hRegion⟩,hDiff⟩,hFace⟩
  · intro k l hNe hk hl hMeet
    obtain ⟨w,hw,hkw,hlw⟩ := hMeet
    exact hAdj k l hNe (Set.nontrivial_of_exists_ne ⟨hk,hl⟩ ⟨w,⟨hkw,hlw⟩,hw.2⟩)

/-- Remove a dual bridge, with its two connected sides labelled `false` and `true`.
The two unions of closed faces meet exactly along the bridge's common edge. -/
def ofDualBridge (faces : ι → Set Point) (side : ι → Bool) (adjacent : ι → ι → Prop)
    (hClosed : ∀ i, IsClosed (faces i)) (hCover : (⋃ i, faces i) = R)
    (hStar : ∀ z i j, z ∈ faces i → z ∈ faces j →
      Relation.ReflTransGen (fun k l => adjacent k l ∧ z ∈ faces k ∧ z ∈ faces l) i j)
    (hBridge : ∀ i j, adjacent i j → side i ≠ side j → faces i ∩ faces j ⊆ segment ℝ p q)
    {i j : ι} (hNear : side i = false) (hFar : side j = true)
    (hCommon : segment ℝ p q ⊆ faces i ∩ faces j) : PortalSplit R p q where
  near := faceSide faces side false
  far := faceSide faces side true
  near_closed := isClosed_iUnion_of_finite (fun i => hClosed i.1)
  far_closed := isClosed_iUnion_of_finite (fun i => hClosed i.1)
  cover := by
    rw [← hCover]
    ext z
    constructor
    · intro hz
      rcases hz with hz | hz
      · obtain ⟨i,_,hi⟩ := mem_faceSide.mp hz
        exact Set.mem_iUnion.mpr ⟨i,hi⟩
      · obtain ⟨i,_,hi⟩ := mem_faceSide.mp hz
        exact Set.mem_iUnion.mpr ⟨i,hi⟩
    · intro hz
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
      cases hs : side i
      · exact Or.inl (mem_faceSide.mpr ⟨i,hs,hi⟩)
      · exact Or.inr (mem_faceSide.mpr ⟨i,hs,hi⟩)
  shared := by
    ext z
    constructor
    · rintro ⟨hLeft,hRight⟩
      obtain ⟨k,hk,hInK⟩ := mem_faceSide.mp hLeft
      obtain ⟨l,hl,hInL⟩ := mem_faceSide.mp hRight
      by_contra hOutside
      have hStable {u v : ι}
          (chain : Relation.ReflTransGen (fun m n => adjacent m n ∧ z ∈ faces m ∧ z ∈ faces n) u v) :
          side u = side v := by
        induction chain with
        | refl => rfl
        | @tail m n _ hStep ih =>
            suffices hSame : side m = side n from ih.trans hSame
            by_contra hDiff
            exact hOutside (hBridge m n hStep.1 hDiff hStep.2)
      exact Bool.false_ne_true (hk.symm.trans ((hStable (hStar z k l hInK hInL)).trans hl))
    · intro hz
      have hBoth := hCommon hz
      exact ⟨mem_faceSide.mpr ⟨i,hNear,hBoth.1⟩,mem_faceSide.mpr ⟨j,hFar,hBoth.2⟩⟩

end PortalSplit

end

end ConvexLean.PolygonVisibility.ParentJournal
