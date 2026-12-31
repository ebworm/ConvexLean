import ConvexLean.PolygonFunnelTriangulation
import ConvexLean.PolygonShear

/-! Local connectedness around the incident faces of a polygon triangulation. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped Topology

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

private theorem orientation_continuous (a b : Point) : Continuous (orient a b) := by
  unfold orient
  fun_prop

private theorem exists_positive_orientation {a b : Point} (hab : a ≠ b) :
    ∃ w, 0 < orient a b w := by
  let w : Point := (a.1-(b.2-a.2),a.2+(b.1-a.1))
  refine ⟨w,?_⟩
  have he : orient a b w = (b.1-a.1)^2+(b.2-a.2)^2 := by
    dsimp [orient,w]
    ring
  rw [he]
  by_contra! h
  have hx : a.1 = b.1 := by
    by_contra hn
    linarith only [h,sq_pos_of_ne_zero (sub_ne_zero.mpr (fun hEq : b.1 = a.1 => hn hEq.symm)),
      sq_nonneg (b.2-a.2)]
  have hy : a.2 = b.2 := by
    by_contra hn
    linarith only [h,sq_pos_of_ne_zero (sub_ne_zero.mpr (fun hEq : b.2 = a.2 => hn hEq.symm)),
      sq_nonneg (b.1-a.1)]
  exact hab (Prod.ext hx hy)

private theorem off_line_dense {a b : Point} (hab : a ≠ b) : Dense {w | orient a b w ≠ 0} := by
  obtain ⟨probe,hProbe⟩ := exists_positive_orientation hab
  apply dense_iff_inter_open.mpr
  intro U hOpen hNonempty
  by_contra hEmpty
  have hZero : ∀ w ∈ U, orient a b w = 0 := by
    intro w hw
    by_contra hNe
    exact hEmpty ⟨w,hw,hNe⟩
  have hUpper : U ⊆ {w | 0 ≤ orient a b w} := fun w hw => (hZero w hw).symm.le
  obtain ⟨w,hw⟩ := hNonempty
  have hInt := interior_maximal hUpper hOpen hw
  exact (Projection.interior_side_pos hProbe hInt).ne' (hZero w hw)

/-- Removing a point from a convex planar set with interior leaves a preconnected set. -/
private theorem convex_puncture {K : Set Point} (hConvex : Convex ℝ K)
    (hInterior : (interior K).Nonempty) (z : Point) : IsPreconnected (K \ {z}) := by
  have hWitness {x y : Point} (hx : x ≠ z) (hy : y ≠ z) :
      ∃ w ∈ interior K, orient z x w ≠ 0 ∧ orient z y w ≠ 0 := by
    have hOpen : IsOpen {w | orient z x w ≠ 0} := isOpen_ne_fun (orientation_continuous _ _) continuous_const
    have hDense := (off_line_dense hx.symm).inter_of_isOpen_left (off_line_dense hy.symm) hOpen
    obtain ⟨w,hw,hSigns⟩ := hDense.inter_open_nonempty _ isOpen_interior hInterior
    exact ⟨w,hw,hSigns⟩
  apply IsConnected.isPreconnected
  apply IsPathConnected.isConnected
  apply isPathConnected_iff.mpr
  constructor
  · obtain ⟨x,hx⟩ := hInterior
    by_cases h : x = z
    · let y : Point := (z.1+1,z.2)
      have hy : y ≠ z := by
        intro he
        have hFirst := congrArg Prod.fst he
        dsimp [y] at hFirst
        linarith
      obtain ⟨w,hw,hOff,_⟩ := hWitness hy hy
      exact ⟨w,interior_subset hw,fun hEq => hOff (by rw [hEq]; simp [orient,mul_comm])⟩
    · exact ⟨x,interior_subset hx,h⟩
  · intro x hx y hy
    obtain ⟨w,hw,hX,hY⟩ := hWitness hx.2 hy.2
    have hSegment {u : Point} (hu : u ∈ K) (hOff : orient z u w ≠ 0) :
        segment ℝ u w ⊆ K \ {z} := by
      intro v hv
      refine ⟨hConvex.segment_subset hu (interior_subset hw) hv,?_⟩
      intro hEq
      have hSame : v = z := hEq
      rw [hSame] at hv
      exact hOff ((orient_cycle z u w).trans (segment_collinear hv))
    have hFirst := JoinedIn.of_segment_subset (hSegment hx.1 hX)
    have hLast := JoinedIn.of_segment_subset (hSegment hy.1 hY)
    exact hFirst.trans hLast.symm

private theorem orientation_pos_on_openSegment {a b p w u : Point}
    (hp : orient a b p = 0) (hw : 0 < orient a b w) (hu : u ∈ openSegment ℝ p w) :
    0 < orient a b u := by
  obtain ⟨s,t,_,ht,hSum,rfl⟩ := hu
  rw [orientation_combination _ _ _ _ hSum,hp,mul_zero,zero_add]
  exact mul_pos ht hw

private theorem two_positive_in_ball {a p b : Point} (hTurn : orient a p b ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    ∃ y ∈ Metric.ball p r, 0 < orient a p y ∧ 0 < orient p b y := by
  let u : Point := (a.1+b.1-p.1,a.2+b.2-p.2)
  let v : Point := (2*p.1-u.1,2*p.2-u.2)
  have hInU : orient a p u = orient a p b := by dsimp [orient,u]; ring
  have hOutU : orient p b u = orient a p b := by dsimp [orient,u]; ring
  have hInV : orient a p v = -orient a p b := by dsimp [orient,v,u]; ring
  have hOutV : orient p b v = -orient a p b := by dsimp [orient,v,u]; ring
  obtain ⟨w,hIn,hOut⟩ : ∃ w, 0 < orient a p w ∧ 0 < orient p b w := by
    rcases lt_or_gt_of_ne hTurn with hNeg | hPos
    · exact ⟨v,hInV.symm ▸ neg_pos.mpr hNeg,hOutV.symm ▸ neg_pos.mpr hNeg⟩
    · exact ⟨u,hInU.symm ▸ hPos,hOutU.symm ▸ hPos⟩
  have hClosure : p ∈ closure (openSegment ℝ p w) :=
    segment_subset_closure_openSegment (left_mem_segment ℝ p w)
  obtain ⟨y,hy,hSeg⟩ := mem_closure_iff_nhds.mp hClosure _ (Metric.ball_mem_nhds p hr)
  exact ⟨y,hy,orientation_pos_on_openSegment (by simp [orient,mul_comm]) hIn hSeg,
    orientation_pos_on_openSegment (by simp [orient]) hOut hSeg⟩

private theorem preconnected_punctured_filled_angle {a p b : Point} {r : ℝ} (hr : 0 < r)
    (hTurn : orient a p b ≠ 0)
    (hFill : ∀ x ∈ Metric.ball p r, x ∈ R ↔ if 0 < orient a p b then
      0 ≤ orient a p x ∧ 0 ≤ orient p b x else 0 ≤ orient a p x ∨ 0 ≤ orient p b x) :
    IsPreconnected ((Metric.ball p r ∩ R) \ {p}) := by
  let left := Metric.ball p r ∩ {x | 0 ≤ orient a p x}
  let right := Metric.ball p r ∩ {x | 0 ≤ orient p b x}
  let openPart := Metric.ball p r ∩ ({x | 0 < orient a p x} ∩ {x | 0 < orient p b x})
  have hLeft : Convex ℝ left := (point_ball_convex p r).inter (convex_orient_halfplane a p)
  have hRight : Convex ℝ right := (point_ball_convex p r).inter (convex_orient_halfplane p b)
  have hOpen : IsOpen openPart := Metric.isOpen_ball.inter
    ((isOpen_lt continuous_const (orientation_continuous _ _)).inter
      (isOpen_lt continuous_const (orientation_continuous _ _)))
  have hOpenSubset : openPart ⊆ left ∩ right := by
    intro x hx
    change x ∈ Metric.ball p r ∧ 0 < orient a p x ∧ 0 < orient p b x at hx
    exact ⟨⟨hx.1,hx.2.1.le⟩,⟨hx.1,hx.2.2.le⟩⟩
  obtain ⟨y,hy,hIn,hOut⟩ := two_positive_in_ball hTurn hr
  have hInside : y ∈ interior (left ∩ right) := interior_maximal hOpenSubset hOpen ⟨hy,hIn,hOut⟩
  by_cases hConvex : 0 < orient a p b
  · have he : Metric.ball p r ∩ R = left ∩ right := by
      ext x
      change (x ∈ Metric.ball p r ∧ x ∈ R) ↔ _
      constructor
      · rintro ⟨hx,hxR⟩
        have hSigns := (hFill x hx).mp hxR
        rw [ite_eq_left hConvex] at hSigns
        exact ⟨⟨hx,hSigns.1⟩,⟨hx,hSigns.2⟩⟩
      · rintro ⟨⟨hx,hIn⟩,_,hOut⟩
        exact ⟨hx,(hFill x hx).mpr (by rw [ite_eq_left hConvex]; exact ⟨hIn,hOut⟩)⟩
    rw [he]
    exact convex_puncture (hLeft.inter hRight) ⟨y,hInside⟩ p
  · have he : Metric.ball p r ∩ R = left ∪ right := by
      ext x
      constructor
      · rintro ⟨hx,hxR⟩
        have hSigns := (hFill x hx).mp hxR
        rw [ite_eq_right hConvex] at hSigns
        exact hSigns.imp (fun h => ⟨hx,h⟩) (fun h => ⟨hx,h⟩)
      · rintro (⟨hx,h⟩ | ⟨hx,h⟩)
        · exact ⟨hx,(hFill x hx).mpr (by rw [ite_eq_right hConvex]; exact Or.inl h)⟩
        · exact ⟨hx,(hFill x hx).mpr (by rw [ite_eq_right hConvex]; exact Or.inr h)⟩
    have hNe : y ≠ p := fun he => (show ¬ 0 < orient p b p by simp [orient]) (he ▸ hOut)
    have hyLeft := interior_mono Set.inter_subset_left hInside
    have hyRight := interior_mono Set.inter_subset_right hInside
    have hDiff : (left ∪ right) \ {p} = (left \ {p}) ∪ (right \ {p}) := by
      ext x
      constructor
      · rintro ⟨hx,hxNe⟩
        exact hx.imp (fun h => ⟨h,hxNe⟩) (fun h => ⟨h,hxNe⟩)
      · rintro (⟨hx,hxNe⟩ | ⟨hx,hxNe⟩)
        · exact ⟨Or.inl hx,hxNe⟩
        · exact ⟨Or.inr hx,hxNe⟩
    rw [he,hDiff]
    exact (convex_puncture hLeft ⟨y,hyLeft⟩ p).union y ⟨interior_subset hyLeft,hNe⟩
      ⟨interior_subset hyRight,hNe⟩ (convex_puncture hRight ⟨y,hyRight⟩ p)

/-- Around each point of a filled simple polygon, sufficiently small punctured
balls still meet it in a preconnected set. -/
theorem polygon_locally_preconnected_without_center (S : PolygonSides P R) (B : S.CyclicBoundary)
    (hLeft : S.LeftNeighborhood) (hGP : Projection.GeneralPosition P) :
    ∀ z ∈ R, ∃ ε > 0, ∀ r, 0 < r → r ≤ ε → IsPreconnected ((Metric.ball z r ∩ R) \ {z}) := by
  intro z hz
  by_cases hVertex : ∃ v, z = P.pt v
  · obtain ⟨v,rfl⟩ := hVertex
    obtain ⟨ε,hε,hFill⟩ := S.vertex_filled_ball hLeft hGP
      (B.incoming v) (B.outgoing v) (B.distinctNeighbors v) (B.incident v)
    have hPrevious : B.next.symm v ≠ v := S.distinctEndpoints _ (B.incoming v)
    have hNext : v ≠ B.next v := S.distinctEndpoints _ (B.outgoing v)
    have hTurn := hGP _ _ _ hPrevious (B.distinctNeighbors v) hNext
    exact ⟨ε,hε,fun r hr hrε => preconnected_punctured_filled_angle hr hTurn
      (fun x hx => hFill x (Metric.ball_subset_ball hrε hx))⟩
  by_cases hFront : z ∈ frontier R
  · have hNotVertex (v : Fin n) : z ≠ P.pt v := fun he => hVertex ⟨v,he⟩
    obtain ⟨ε,hε,hConvex⟩ := polygon_locally_convex_away_from_vertices S hLeft hz hNotVertex
    obtain ⟨e,he,hSegment⟩ := S.cover z hFront
    let a := P.pt e.1
    let b := P.pt e.2
    have hOpenEdge : z ∈ openSegment ℝ a b :=
      mem_openSegment_of_ne_left_right (hNotVertex e.1).symm (hNotVertex e.2).symm hSegment
    obtain ⟨δ,hδ,hSides⟩ := hLeft e he z hOpenEdge
    refine ⟨min ε δ,lt_min hε hδ,?_⟩
    intro r hr hBound
    have hrε : r ≤ ε := hBound.trans (min_le_left _ _)
    have hrδ : r ≤ δ := hBound.trans (min_le_right _ _)
    have hSmall : Metric.ball z r ∩ R = Metric.ball z r ∩ (Metric.ball z ε ∩ R) := by
      ext w
      exact ⟨fun ⟨hw,hwR⟩ => ⟨hw,Metric.ball_subset_ball hrε hw,hwR⟩,
        fun ⟨hw,_,hwR⟩ => ⟨hw,hwR⟩⟩
    have hSmallConvex : Convex ℝ (Metric.ball z r ∩ R) :=
      hSmall.symm ▸ (point_ball_convex z r).inter hConvex
    have hNe : a ≠ b := fun hEq => S.distinctEndpoints _ he (P.distinct hEq)
    obtain ⟨probe,hProbe⟩ := exists_positive_orientation hNe
    have hClosure : z ∈ closure (openSegment ℝ z probe) :=
      segment_subset_closure_openSegment (left_mem_segment ℝ z probe)
    obtain ⟨w,hw,hOpen⟩ := mem_closure_iff_nhds.mp hClosure _ (Metric.ball_mem_nhds _ hr)
    have hPos := orientation_pos_on_openSegment (segment_collinear hSegment) hProbe hOpen
    let V := Metric.ball z r ∩ {w | 0 < orient a b w}
    have hOpenV : IsOpen V := Metric.isOpen_ball.inter
      (isOpen_lt continuous_const (orientation_continuous _ _))
    have hSubset : V ⊆ Metric.ball z r ∩ R := fun _ h =>
      ⟨h.1,(hSides _ (Metric.ball_subset_ball hrδ h.1)).1 h.2⟩
    exact convex_puncture hSmallConvex ⟨w,interior_maximal hSubset hOpenV ⟨hw,hPos⟩⟩ z
  · have hInside := (mem_interior_iff_notMem_frontier hz).mpr hFront
    obtain ⟨ε,hε,hSubset⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hInside)
    refine ⟨ε,hε,?_⟩
    intro r hr hrε
    have he : Metric.ball z r ∩ R = Metric.ball z r := Set.inter_eq_left.mpr
      ((Metric.ball_subset_ball hrε).trans hSubset)
    rw [he]
    have hCenter : z ∈ interior (Metric.ball z r) := by
      rw [Metric.isOpen_ball.interior_eq]
      exact Metric.mem_ball_self hr
    exact convex_puncture (point_ball_convex z r) ⟨z,hCenter⟩ z

/-- A dual bridge in a conforming mesh of the polygon yields the closed regions
needed to propagate an optimal route into its neighboring triangle. -/
def PortalSplit.ofPolygonDualBridge (S : PolygonSides P R) (B : S.CyclicBoundary)
    (hLeft : S.LeftNeighborhood) (hGP : Projection.GeneralPosition P)
    {ι : Type*} [Finite ι] (faces : ι → Set Point) (side : ι → Bool) (adjacent : ι → ι → Prop)
    (hClosed : ∀ i, IsClosed (faces i)) (hConvex : ∀ i, Convex ℝ (faces i))
    (hNontrivial : ∀ i, (faces i).Nontrivial) (hCover : (⋃ i, faces i) = R)
    (hAdjacent : ∀ i j, i ≠ j → (faces i ∩ faces j).Nontrivial → adjacent i j)
    {p q : Point}
    (hBridge : ∀ i j, adjacent i j → side i ≠ side j → faces i ∩ faces j ⊆ segment ℝ p q)
    {i j : ι} (hNear : side i = false) (hFar : side j = true)
    (hCommon : segment ℝ p q ⊆ faces i ∩ faces j) : PortalSplit R p q :=
  PortalSplit.ofDualBridge faces side adjacent hClosed hCover
    (fun _ _ _ hi hj => PortalSplit.dual_star_of_local_region faces adjacent hClosed hConvex
      hNontrivial hCover (polygon_locally_preconnected_without_center S B hLeft hGP) hAdjacent hi hj)
    hBridge hNear hFar hCommon

end

end ConvexLean.PolygonVisibility.ParentJournal
