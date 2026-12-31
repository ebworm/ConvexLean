import ConvexLean.PolygonFunnelRegularPortal

/-! The part of the polygon beyond a funnel portal connects to the original
boundary without crossing the funnel trace. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped Topology

noncomputable section

private theorem preconnected_face_union {ι : Type*} (cells : ι → Set Point)
    (adjacent : ι → ι → Prop) (hCell : ∀ i, IsPreconnected (cells i))
    (hContact : ∀ i j, adjacent i j → (cells i ∩ cells j).Nonempty)
    (hConnected : ∀ i j, Relation.ReflTransGen adjacent i j) : IsPreconnected (⋃ i, cells i) := by
  have hSegment {i j : ι} (hWalk : Relation.ReflTransGen adjacent i j) :
      ∃ component ⊆ ⋃ k, cells k, cells i ⊆ component ∧ cells j ⊆ component ∧
        IsPreconnected component := by
    induction hWalk with
    | refl => exact ⟨cells i,Set.subset_iUnion _ i,Set.Subset.rfl,Set.Subset.rfl,hCell i⟩
    | @tail k j _ hNext ih =>
      obtain ⟨region,hSubset,hI,hK,hConn⟩ := ih
      obtain ⟨w,hwK,hwJ⟩ := hContact k j hNext
      refine ⟨region ∪ cells j,Set.union_subset hSubset (Set.subset_iUnion _ j),
        hI.trans Set.subset_union_left,Set.subset_union_right,?_⟩
      exact hConn.union w (hK hwK) hwJ (hCell j)
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
  obtain ⟨region,hSubset,hI,hJ,hConn⟩ := hSegment (hConnected i j)
  exact ⟨region,hSubset,hI hi,hJ hj,hConn⟩

/-- Removing the portal from the far side leaves it preconnected when the
far faces are connected across their other edges. A near-side interior patch
which approaches the portal excludes the portal from all far face interiors. -/
theorem PortalSplit.far_without_portal_preconnected {ι : Type*} {R : Set Point} {p q : Point}
    (split : PortalSplit R p q) (faces : ι → Set Point) (adjacent : ι → ι → Prop)
    (hCover : (⋃ i, faces i) = split.far) (hConvex : ∀ i, Convex ℝ (faces i))
    (hInterior : ∀ i, (interior (faces i)).Nonempty)
    (hContacts : ∀ i j, adjacent i j → ((faces i ∩ faces j) \ segment ℝ p q).Nonempty)
    (hConnected : ∀ i j, Relation.ReflTransGen adjacent i j)
    {nearPatch : Set Point} (hNear : nearPatch ⊆ split.near \ segment ℝ p q)
    (hApproaches : segment ℝ p q ⊆ closure nearPatch) :
    IsPreconnected (split.far \ segment ℝ p q) := by
  have hFaceFar (i : ι) : faces i ⊆ split.far := fun _ h => hCover ▸ Set.mem_iUnion.mpr ⟨i,h⟩
  have hAvoid (i : ι) : interior (faces i) ⊆ faces i \ segment ℝ p q := by
    intro x hx
    refine ⟨interior_subset hx,?_⟩
    intro hEdge
    obtain ⟨y,hy,hPatch⟩ := mem_closure_iff_nhds.mp (hApproaches hEdge) _ (isOpen_interior.mem_nhds hx)
    have hBoth : y ∈ split.near ∩ split.far := ⟨(hNear hPatch).1,hFaceFar i (interior_subset hy)⟩
    exact (hNear hPatch).2 (split.shared ▸ hBoth)
  let cells (i : ι) := faces i \ segment ℝ p q
  have hCell (i : ι) : IsPreconnected (cells i) := by
    have hClosure := (hConvex i).closure_interior_eq_closure_of_nonempty_interior (hInterior i)
    apply (hConvex i).interior.isPreconnected.subset_closure (hAvoid i)
    rw [hClosure]
    exact Set.sdiff_subset.trans subset_closure
  have hContact (i j : ι) (hAdj : adjacent i j) : (cells i ∩ cells j).Nonempty := by
    obtain ⟨x,⟨hi,hj⟩,hOff⟩ := hContacts i j hAdj
    exact ⟨x,⟨hi,hOff⟩,⟨hj,hOff⟩⟩
  have hUnion : (⋃ i, cells i) = split.far \ segment ℝ p q := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,hOff⟩ := Set.mem_iUnion.mp hx
      exact ⟨hFaceFar i hi,hOff⟩
    · rintro ⟨hFar,hOff⟩
      have hIn : x ∈ ⋃ i, faces i := hCover.symm ▸ hFar
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hIn
      exact Set.mem_iUnion.mpr ⟨i,hi,hOff⟩
  exact hUnion ▸ preconnected_face_union cells adjacent hCell hContact hConnected

end

end ConvexLean.PolygonVisibility.ParentJournal

namespace ConvexLean.PolygonVisibility.PolygonWinding

open ParentJournal (PortalSplit RootPaths)

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

/-- The connected far side carries winding zero as soon as it meets the polygon
boundary away from the portal. -/
theorem Trace.winding_zero_on_far_without_portal (K : Trace n)
    (hX : Function.Injective fun p => (P.pt p).1) (hExterior : IsPreconnected Rᶜ)
    (hFar : ∃ z ∉ R, ∀ u, z.1 < (P.pt u).1) {p q : Point} (split : PortalSplit R p q)
    (hIncluded : K.support P ⊆ split.near)
    (hConnected : IsPreconnected (split.far \ segment ℝ p q))
    (hAnchor : ∃ z ∈ split.far \ segment ℝ p q, z ∈ frontier R) :
    ∀ w ∈ split.far \ segment ℝ p q, K.winding P w = 0 := by
  have hOff : split.far \ segment ℝ p q ⊆ (K.support P)ᶜ := by
    intro z hz hTrace
    exact hz.2 (split.shared ▸ (show z ∈ split.near ∩ split.far from ⟨hIncluded hTrace,hz.1⟩))
  obtain ⟨z,hz,hBoundary⟩ := hAnchor
  have hZero := K.winding_zero_at_frontier_off_support hX (hIncluded.trans split.near_subset)
    hExterior hFar hBoundary (hOff hz)
  exact fun w hw => (K.winding_constant_on hX hConnected hOff hw hz).trans hZero

/-- The half-ball on the near side has nonzero winding when the opposite
half-ball lies in the connected far component. -/
theorem Trace.winding_nonzero_on_near_portal_cap (K : Trace n)
    (hX : Function.Injective fun p => (P.pt p).1) (hExterior : IsPreconnected Rᶜ)
    (hFar : ∃ z ∉ R, ∀ u, z.1 < (P.pt u).1)
    {e : Fin n × Fin n} (he : e ∈ K.edges) (split : PortalSplit R (P.pt e.1) (P.pt e.2))
    (hIncluded : K.support P ⊆ split.near)
    (hConnected : IsPreconnected (split.far \ segment ℝ (P.pt e.1) (P.pt e.2)))
    (hAnchor : ∃ z ∈ split.far \ segment ℝ (P.pt e.1) (P.pt e.2), z ∈ frontier R)
    {z : Point} (hlo : min (P.pt e.1).1 (P.pt e.2).1 < z.1) (hhi : z.1 < max (P.pt e.1).1 (P.pt e.2).1)
    (hOn : z.2 = height (P.pt e.1) (P.pt e.2) z.1)
    (hOnly : ∀ f ∈ K.edges, f ≠ e → z ∉ segment ℝ (P.pt f.1) (P.pt f.2))
    {r : ℝ} (hr : 0 < r)
    (hSupport : ∀ w ∈ Metric.ball z r, w ∈ K.support P → orient (P.pt e.1) (P.pt e.2) w = 0)
    (nearPositive : Bool)
    (hFarCap : ∀ w ∈ Metric.ball z r, (if nearPositive then orient (P.pt e.1) (P.pt e.2) w < 0
      else 0 < orient (P.pt e.1) (P.pt e.2) w) → w ∈ split.far) :
    ∀ w ∈ Metric.ball z r, (if nearPositive then 0 < orient (P.pt e.1) (P.pt e.2) w
      else orient (P.pt e.1) (P.pt e.2) w < 0) → K.winding P w ≠ 0 := by
  have hSamples := K.opposite_winding_samples_at_portal hX he hlo hhi hOn hOnly hr
  obtain ⟨upper,lower,hDistinct,hUpper,hLower⟩ := K.halfball_windings_of_samples hX hSupport hSamples
  obtain ⟨pos,hPosBall,neg,hNegBall,hPos,hNeg,_⟩ := hSamples
  have hZero := K.winding_zero_on_far_without_portal hX hExterior hFar split hIncluded hConnected hAnchor
  intro w hw hNear
  cases nearPositive
  · have hAt : pos ∈ split.far := hFarCap pos hPosBall (by simpa using hPos)
    have hOff : pos ∉ segment ℝ (P.pt e.1) (P.pt e.2) := fun h => hPos.ne' (segment_collinear h)
    have hU : upper = 0 := (hUpper pos hPosBall hPos).symm.trans (hZero pos ⟨hAt,hOff⟩)
    have hW := hLower w hw (by simpa using hNear)
    rw [hW,← hU]
    exact hDistinct.symm
  · have hAt : neg ∈ split.far := hFarCap neg hNegBall (by simpa using hNeg)
    have hOff : neg ∉ segment ℝ (P.pt e.1) (P.pt e.2) := fun h => hNeg.ne (segment_collinear h)
    have hL : lower = 0 := (hLower neg hNegBall hNeg).symm.trans (hZero neg ⟨hAt,hOff⟩)
    have hW := hUpper w hw (by simpa using hNear)
    rw [hW,← hL]
    exact hDistinct

private theorem positive_prefix_sample {a b source target z : Point}
    (hZero : orient a b z = 0) (hCross : z ∈ openSegment ℝ source target)
    (hTarget : orient a b target < 0) {r : ℝ} (hr : 0 < r) :
    ∃ x ∈ Metric.ball z r, x ∈ segment ℝ source target ∧ 0 < orient a b x ∧
      ∀ w ∈ segment ℝ source x, 0 < orient a b w := by
  have hSource : 0 < orient a b source := by
    obtain ⟨s,t,hs,ht,hSum,hEq⟩ := hCross
    rw [← hEq,orientation_combination _ _ _ _ hSum] at hZero
    by_contra! hBad
    linarith only [hZero,mul_nonpos_of_nonneg_of_nonpos hs.le hBad,mul_neg_of_pos_of_neg ht hTarget]
  have hClosure : z ∈ closure (openSegment ℝ z source) :=
    segment_subset_closure_openSegment (left_mem_segment ℝ z source)
  obtain ⟨x,hBall,hPrefix⟩ := mem_closure_iff_nhds.mp hClosure _ (Metric.ball_mem_nhds z hr)
  have hX : 0 < orient a b x := by
    obtain ⟨s,t,_,ht,hSum,hEq⟩ := hPrefix
    rw [← hEq,orientation_combination _ _ _ _ hSum,hZero,mul_zero,zero_add]
    exact mul_pos ht hSource
  have hSegment := (convex_segment source target).segment_subset
    (openSegment_subset_segment ℝ _ _ hCross) (left_mem_segment ℝ _ _)
      (openSegment_subset_segment ℝ _ _ hPrefix)
  exact ⟨x,hBall,hSegment,hX,(convex_strict_orientation a b).segment_subset hSource hX⟩

/-- A last geodesic edge that traverses an isolated portal from the near side
has its predecessor on one of the two funnel arms or at a portal endpoint. -/
theorem Trace.predecessor_of_portal_crossing (K : Trace n) (S : PolygonSides P R)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun p => (P.pt p).1)
    (hExterior : IsPreconnected Rᶜ) (hFar : ∃ z ∉ R, ∀ u, z.1 < (P.pt u).1)
    {root : Fin n} (F : RootPaths P R root) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    {e : Fin n × Fin n} (he : e ∈ K.edges) (split : PortalSplit R (P.pt e.1) (P.pt e.2))
    (hIncluded : K.support P ⊆ split.near)
    (hConnected : IsPreconnected (split.far \ segment ℝ (P.pt e.1) (P.pt e.2)))
    (hAnchor : ∃ z ∈ split.far \ segment ℝ (P.pt e.1) (P.pt e.2), z ∈ frontier R)
    (hEdges : ∀ edge ∈ K.edges, edge = e ∨ F.TreeEdge edge.1 edge.2)
    {v t : Fin n} (hNe : v ≠ t) (hParent : F.TreeEdge v t) (hTarget : P.pt t ∈ split.far)
    {z : Point} (hCross : z ∈ openSegment ℝ (P.pt v) (P.pt t))
    (hlo : min (P.pt e.1).1 (P.pt e.2).1 < z.1) (hhi : z.1 < max (P.pt e.1).1 (P.pt e.2).1)
    (hOn : z.2 = height (P.pt e.1) (P.pt e.2) z.1)
    (hOnly : ∀ f ∈ K.edges, f ≠ e → z ∉ segment ℝ (P.pt f.1) (P.pt f.2))
    {r : ℝ} (hr : 0 < r)
    (hSupport : ∀ w ∈ Metric.ball z r, w ∈ K.support P → orient (P.pt e.1) (P.pt e.2) w = 0)
    (nearPositive : Bool)
    (hFarTarget : if nearPositive then orient (P.pt e.1) (P.pt e.2) (P.pt t) < 0
      else 0 < orient (P.pt e.1) (P.pt e.2) (P.pt t))
    (hFarCap : ∀ w ∈ Metric.ball z r, (if nearPositive then orient (P.pt e.1) (P.pt e.2) w < 0
      else 0 < orient (P.pt e.1) (P.pt e.2) w) → w ∈ split.far) :
    ∃ edge ∈ K.edges, v = edge.1 ∨ v = edge.2 := by
  let a := P.pt e.1
  let b := P.pt e.2
  have hDX : b.1 ≠ a.1 := fun h => K.distinct e he (hX h.symm)
  have hZero : orient a b z = 0 := by rw [orient_eq_height hDX,hOn,sub_self,mul_zero]
  have hCap := K.winding_nonzero_on_near_portal_cap hX hExterior hFar he split hIncluded
    hConnected hAnchor hlo hhi hOn hOnly hr hSupport nearPositive hFarCap
  have hTargetOff : P.pt t ∉ K.support P := by
    intro hTrace
    have hOnEdge : P.pt t ∈ segment ℝ a b := split.shared ▸
      (show P.pt t ∈ split.near ∩ split.far from ⟨hIncluded hTrace,hTarget⟩)
    have hDegenerate : orient (P.pt e.1) (P.pt e.2) (P.pt t) = 0 := segment_collinear hOnEdge
    cases nearPositive <;> simp [hDegenerate] at hFarTarget
  suffices hWitness : ∃ x ∈ segment ℝ (P.pt v) (P.pt t), K.winding P x ≠ 0 ∧
      ∀ w ∈ segment ℝ (P.pt v) x, w ∉ segment ℝ a b by
    obtain ⟨x,hx,hWind,hBefore⟩ := hWitness
    exact K.vertex_on_support hGP (K.funnel_predecessor_on_support S hGP hX
      (hIncluded.trans split.near_subset) hExterior hFar F hLeft hCompact e hEdges hNe
      hParent hTargetOff hx hWind hBefore)
  cases nearPositive
  · have hZero' : orient b a z = 0 := by rw [orient_swap b a,hZero,neg_zero]
    have hFarTarget' : orient b a (P.pt t) < 0 := by
      rw [orient_swap b a]
      exact neg_neg_of_pos (by simpa using hFarTarget)
    obtain ⟨x,hBall,hSegment,hPos,hBefore⟩ := positive_prefix_sample hZero' hCross hFarTarget' hr
    have hSign : orient a b x < 0 := by rw [orient_swap a b]; exact neg_neg_of_pos hPos
    refine ⟨x,hSegment,hCap x hBall (by simpa using hSign),?_⟩
    intro w hw hOnEdge
    have hLine : orient b a w = 0 := by rw [orient_swap b a,segment_collinear hOnEdge,neg_zero]
    exact (hBefore w hw).ne' hLine
  · obtain ⟨x,hBall,hSegment,hPos,hBefore⟩ :=
      positive_prefix_sample hZero hCross (show orient a b (P.pt t) < 0 from by simpa using hFarTarget) hr
    refine ⟨x,hSegment,hCap x hBall (by simpa using hPos),?_⟩
    intro w hw hOnEdge
    exact (hBefore w hw).ne' (segment_collinear hOnEdge)

end

end ConvexLean.PolygonVisibility.PolygonWinding
