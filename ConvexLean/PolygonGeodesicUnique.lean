import ConvexLean.PolygonGeodesicLoop
import ConvexLean.PolygonExposedChart
import ConvexLean.PolygonGeodesicCorner

/-! Simple shortest paths in a compact hole-free polygon are unique. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped List
open PolygonWinding (Trace)

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

private theorem Trace.single_incident_edges (K : Trace n) {a v b : Fin n}
    (ha : (a,v) ∈ K.edges) (hb : (v,b) ∈ K.edges) :
    ∀ e ∈ K.edges, e.1 = v ∨ e.2 = v → e = (a,v) ∨ e = (v,b) := by
  obtain ⟨l,r,hl,hr,hOnly⟩ := K.incident v ⟨(a,v),ha,Or.inr rfl⟩
  have hL : a = l := by
    rcases hOnly (a,v) ha (Or.inr rfl) with h | h
    · exact (Prod.mk.inj h).1
    · exact ((K.distinct (a,v) ha) (Prod.mk.inj h).1).elim
  have hR : b = r := by
    rcases hOnly (v,b) hb (Or.inl rfl) with h | h
    · exact ((K.distinct (v,b) hb) (Prod.mk.inj h).2.symm).elim
    · exact (Prod.mk.inj h).2
  subst l
  subst r
  exact hOnly

private theorem section_open {a b : Point} {x : ℝ}
    (h : a.1 < x) (h' : x < b.1) : (x,height a b x) ∈ openSegment ℝ a b := by
  have he (p : Point) (hne : p.1 ≠ x) : p ≠ (x,height a b x) := fun hp => hne (congrArg Prod.fst hp)
  exact mem_openSegment_of_ne_left_right (he a h.ne) (he b h'.ne.symm)
    (vertical_section_mem (convex_segment _ _) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      (h.trans h') h.le h'.le)

private theorem Trace.shortcut_at_exposed_vertex (K : Trace n) (T : GeodesicChart)
    (hX : Function.Injective fun p => ((T.transform P).pt p).1) (hIn : ∀ p, P.pt p ∈ R)
    (hCompact : IsCompact R) (hOutside : IsPreconnected Rᶜ) (hSupport : K.support P ⊆ R)
    {a v b : Fin n} (ha : (a,v) ∈ K.edges) (hb : (v,b) ∈ K.edges)
    (hMin : ∀ e ∈ K.edges, ∀ p, p = e.1 ∨ p = e.2 →
      ((T.transform P).pt v).1 ≤ ((T.transform P).pt p).1) :
    ∃ u ∈ openSegment ℝ (P.pt a) (P.pt v), ∃ w ∈ openSegment ℝ (P.pt v) (P.pt b),
      Sees R u w ∧ (T.point u).1 = (T.point w).1 ∧ (T.point (P.pt v)).1 < (T.point u).1 := by
  classical
  let Q := T.transform P
  let R' := T.point '' R
  have hCompact' : IsCompact R' := hCompact.image T.point.continuous
  have hOutside' : IsPreconnected R'ᶜ := by
    unfold R'
    rw [← Set.image_compl_eq T.point.bijective]
    exact hOutside.image _ T.point.continuous.continuousOn
  have hIncluded : K.support Q ⊆ R' := by
    rintro z ⟨e,he,hz⟩
    change z ∈ segment ℝ (T.point (P.pt e.1)) (T.point (P.pt e.2)) at hz
    rw [← T.image_segment] at hz
    obtain ⟨u,hu,rfl⟩ := hz
    exact ⟨u,hSupport ⟨e,he,hu⟩,rfl⟩
  have hFarLeft : ∃ z ∉ R', ∀ p, z.1 < (Q.pt p).1 := by
    obtain ⟨m,hm⟩ := (hCompact'.image continuous_fst).bddBelow
    have hLower (z : Point) (hz : z ∈ R') : m ≤ z.1 := hm ⟨z,hz,rfl⟩
    refine ⟨(m-1,0),fun h => ?_,fun p => ?_⟩
    · have he := hLower (m-1,0) h
      change m ≤ m-1 at he
      linarith
    · exact (sub_lt_self m (by norm_num)).trans_le (hLower _ ⟨P.pt p,hIn p,rfl⟩)
  let vertices := K.edges.image Prod.fst ∪ K.edges.image Prod.snd
  have hVertex {e : Fin n × Fin n} (he : e ∈ K.edges) {v : Fin n} (hv : v = e.1 ∨ v = e.2) :
      v ∈ vertices := by
    rcases hv with rfl | rfl
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨e,he,rfl⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨e,he,rfl⟩))
  let rest := vertices.erase v
  have hRest : rest.Nonempty := ⟨a,Finset.mem_erase.mpr ⟨K.distinct _ ha,hVertex ha (Or.inl rfl)⟩⟩
  obtain ⟨k,hK,hMinRest⟩ := rest.exists_min_image (fun p => (Q.pt p).1) hRest
  have hkNe := (Finset.mem_erase.mp hK).1
  have hkVert := (Finset.mem_erase.mp hK).2
  have hVK : (Q.pt v).1 < (Q.pt k).1 := by
    apply lt_of_le_of_ne ?_ (fun h => hkNe (hX h.symm))
    rcases Finset.mem_union.mp hkVert with h | h
    · obtain ⟨e,he,hEq⟩ := Finset.mem_image.mp h
      exact hMin e he k (Or.inl hEq.symm)
    · obtain ⟨e,he,hEq⟩ := Finset.mem_image.mp h
      exact hMin e he k (Or.inr hEq.symm)
  let x := ((Q.pt v).1+(Q.pt k).1)/2
  have hxV : (Q.pt v).1 < x := by dsimp [x]; linarith
  have hxK : x < (Q.pt k).1 := by dsimp [x]; linarith
  have hFar (e : Fin n × Fin n) (he : e ∈ K.edges) (p : Fin n) (hp : p = e.1 ∨ p = e.2)
      (hNe : p ≠ v) : x < (Q.pt p).1 :=
    hxK.trans_le (hMinRest p (Finset.mem_erase.mpr ⟨hNe,hVertex he hp⟩))
  have hSlice := K.left_slice_inside hX hIncluded hOutside' hFarLeft ha hb
    (Trace.single_incident_edges K ha hb) hxV hFar
  have hxA := hFar (a,v) ha a (Or.inl rfl) (K.distinct _ ha)
  have hxB := hFar (v,b) hb b (Or.inr rfl) (Ne.symm (K.distinct _ hb))
  have hSecant : height (Q.pt a) (Q.pt v) x = height (Q.pt v) (Q.pt a) x := by
    have hs := slope_mul_dx (a := Q.pt v) (b := Q.pt a) (hxV.trans hxA).ne'
    unfold height
    rw [← slope_symm (Q.pt v) (Q.pt a)]
    linear_combination -hs
  have hU : (x,height (Q.pt a) (Q.pt v) x) ∈ openSegment ℝ (Q.pt a) (Q.pt v) := by
    rw [hSecant,openSegment_symm]
    exact section_open hxV hxA
  have hW : (x,height (Q.pt v) (Q.pt b) x) ∈ openSegment ℝ (Q.pt v) (Q.pt b) := section_open hxV hxB
  change (x,height (Q.pt a) (Q.pt v) x) ∈ openSegment ℝ (T.point (P.pt a)) (T.point (P.pt v)) at hU
  change (x,height (Q.pt v) (Q.pt b) x) ∈ openSegment ℝ (T.point (P.pt v)) (T.point (P.pt b)) at hW
  rw [← T.image_openSegment] at hU hW
  obtain ⟨u,hu,hEqU⟩ := hU
  obtain ⟨w,hw,hEqW⟩ := hW
  refine ⟨u,hu,w,hw,?_,?_,?_⟩
  · intro z hz
    have hImg : T.point z ∈ segment ℝ (x,height (Q.pt a) (Q.pt v) x) (x,height (Q.pt v) (Q.pt b) x) := by
      rw [← hEqU,← hEqW,← T.image_segment]
      exact ⟨z,hz,rfl⟩
    obtain ⟨z',hz',he⟩ := hSlice hImg
    exact T.point.injective he ▸ hz'
  · exact (congrArg Prod.fst hEqU).trans (congrArg Prod.fst hEqW).symm
  · rw [hEqU]
    exact hxV

/-- The incident edges at an exposed vertex admit a visible chord between
their relative interiors. This geometric form does not assume the trace
vertices are all original polygon corners. -/
theorem Trace.exposed_vertex_shortcut (K : Trace n) (T : GeodesicChart)
    (hX : Function.Injective fun p => ((T.transform P).pt p).1) (hIn : ∀ p, P.pt p ∈ R)
    (hCompact : IsCompact R) (hOutside : IsPreconnected Rᶜ) (hSupport : K.support P ⊆ R)
    {a v b : Fin n} (ha : (a,v) ∈ K.edges) (hb : (v,b) ∈ K.edges)
    (hMin : ∀ e ∈ K.edges, ∀ p, p = e.1 ∨ p = e.2 →
      ((T.transform P).pt v).1 ≤ ((T.transform P).pt p).1) :
    ∃ u ∈ openSegment ℝ (P.pt a) (P.pt v), ∃ w ∈ openSegment ℝ (P.pt v) (P.pt b), Sees R u w := by
  obtain ⟨u,hu,w,hw,hVis,_,_⟩ :=
    Trace.shortcut_at_exposed_vertex K T hX hIn hCompact hOutside hSupport ha hb hMin
  exact ⟨u,hu,w,hw,hVis⟩

theorem Trace.exposed_vertex_horizontal_shortcut (K : Trace n) (T : GeodesicChart)
    (hX : Function.Injective fun p => ((T.transform P).pt p).1) (hIn : ∀ p, P.pt p ∈ R)
    (hCompact : IsCompact R) (hOutside : IsPreconnected Rᶜ) (hSupport : K.support P ⊆ R)
    {a v b : Fin n} (ha : (a,v) ∈ K.edges) (hb : (v,b) ∈ K.edges)
    (hMin : ∀ e ∈ K.edges, ∀ p, p = e.1 ∨ p = e.2 →
      ((T.transform P).pt v).1 ≤ ((T.transform P).pt p).1) :
    ∃ u ∈ openSegment ℝ (P.pt a) (P.pt v), ∃ w ∈ openSegment ℝ (P.pt v) (P.pt b),
      Sees R u w ∧ (T.point u).1 = (T.point w).1 ∧ (T.point (P.pt v)).1 < (T.point u).1 :=
  Trace.shortcut_at_exposed_vertex K T hX hIn hCompact hOutside hSupport ha hb hMin

theorem GeodesicFork.no_fork_of_corner_optimality
    (hCompact : IsCompact R) (hOutside : IsPreconnected Rᶜ) (hGP : Projection.GeneralPosition P)
    (F : GeodesicFork P R) (hIn : ∀ v, P.pt v ∈ R)
    (hFirst : ∀ {a v b : Fin n} {u w : Point}, [a,v,b] <:+: F.start :: F.first ++ [F.finish] →
      orient (P.pt a) (P.pt v) (P.pt b) ≠ 0 →
      u ∈ openSegment ℝ (P.pt a) (P.pt v) → w ∈ openSegment ℝ (P.pt v) (P.pt b) → ¬ Sees R u w)
    (hSecond : ∀ {a v b : Fin n} {u w : Point}, [a,v,b] <:+: F.start :: F.second ++ [F.finish] →
      orient (P.pt a) (P.pt v) (P.pt b) ≠ 0 →
      u ∈ openSegment ℝ (P.pt a) (P.pt v) → w ∈ openSegment ℝ (P.pt v) (P.pt b) → ¬ Sees R u w) : False := by
  classical
  have hMemMiddle : ∃ v, v ∈ F.first ∨ v ∈ F.second := by
    cases hFirst : F.first with
    | cons v vs => exact ⟨v,Or.inl List.mem_cons_self⟩
    | nil =>
      cases hSecond : F.second with
      | cons v vs => exact ⟨v,Or.inr List.mem_cons_self⟩
      | nil => exact (F.different_first (by simp [hFirst,hSecond])).elim
  obtain ⟨c,hc⟩ := hMemMiddle
  have hEstablish {xs : List (Fin n)} (hN : (F.start :: xs ++ [F.finish]).Nodup) (hc : c ∈ xs) :
      F.start ≠ c ∧ F.finish ≠ c := by
    have hN' : ((F.start :: xs) ++ [F.finish]).Nodup := hN
    have hParts := List.nodup_append.mp hN'
    exact ⟨fun he => (List.nodup_cons.mp hParts.1).1 (he.symm ▸ hc),
      fun he => (hParts.2.2 c (List.mem_cons_of_mem _ hc) F.finish List.mem_cons_self) he.symm⟩
  have hDistC := hc.elim (hEstablish F.first_nodup) (hEstablish F.second_nodup)
  obtain ⟨T,hX,hStart,hFinish⟩ := exists_geodesicChart P (hGP _ _ _ F.different hDistC.1 hDistC.2)
  let Q := T.transform P
  let vertices := F.loopVertices.toFinset
  have hVertices : vertices.Nonempty := ⟨F.start,by simp [vertices,GeodesicFork.loopVertices]⟩
  obtain ⟨v,hV,hMin⟩ := vertices.exists_min_image (fun a => (Q.pt a).1) hVertices
  have hcMem : c ∈ vertices := by
    apply List.mem_toFinset.mpr
    rcases hc with hl | hr
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ hl))
    · exact List.mem_append_right _ (List.mem_reverse.mpr hr)
  have hvC := hMin c hcMem
  have hVStart : v ≠ F.start := fun he => (hvC.trans_lt hStart).ne (congrArg (fun p => (Q.pt p).1) he)
  have hVFinish : v ≠ F.finish := fun he => (hvC.trans_lt hFinish).ne (congrArg (fun p => (Q.pt p).1) he)
  have hvInterior : v ∈ F.first ∨ v ∈ F.second := by
    change v ∈ F.loopVertices.toFinset at hV
    simpa [GeodesicFork.loopVertices,hVStart,hVFinish] using hV
  have hMinTrace (e : Fin n × Fin n) (he : e ∈ F.loopTrace.edges) (p : Fin n) (hp : p = e.1 ∨ p = e.2) :
      (Q.pt v).1 ≤ (Q.pt p).1 := by
    apply hMin
    obtain ⟨i,rfl⟩ := F.loopTrace_edge.mp he
    rcases hp with rfl | rfl
    · exact List.mem_toFinset.mpr (List.mem_iff_getElem.mpr ⟨i.val,i.isLt,rfl⟩)
    · exact List.mem_toFinset.mpr (List.mem_iff_getElem.mpr ⟨(advance i).val,(advance i).isLt,rfl⟩)
  rcases hvInterior with hv | hv
  · obtain ⟨a,b,hTrip,ha,hb⟩ := F.left_middle_edges hv
    obtain ⟨u,hu,w,hw,hSee⟩ := Trace.exposed_vertex_shortcut F.loopTrace T hX hIn hCompact hOutside
      F.loopTrace_subset_region ha hb hMinTrace
    have hNo := List.Nodup.sublist hTrip.sublist F.first_nodup
    have ⟨h₁,h₂,h₃⟩ : a ≠ v ∧ a ≠ b ∧ v ≠ b := by
      simpa [List.nodup_cons,not_or,and_assoc] using hNo
    exact hFirst hTrip (hGP a v b h₁ h₂ h₃) hu hw hSee
  · obtain ⟨a,b,hTrip,hb,ha⟩ := F.right_middle_edges hv
    obtain ⟨w,hw,u,hu,hSee⟩ := Trace.exposed_vertex_shortcut F.loopTrace T hX hIn hCompact hOutside
      F.loopTrace_subset_region hb ha hMinTrace
    have hNo := List.Nodup.sublist hTrip.sublist F.second_nodup
    have ⟨h₁,h₂,h₃⟩ : a ≠ v ∧ a ≠ b ∧ v ≠ b := by
      simpa [List.nodup_cons,not_or,and_assoc] using hNo
    have hu' : u ∈ openSegment ℝ (P.pt a) (P.pt v) := by rwa [openSegment_symm]
    have hw' : w ∈ openSegment ℝ (P.pt v) (P.pt b) := by rwa [openSegment_symm]
    have hSee' : Sees R u w := by rwa [Sees,segment_symm]
    exact hSecond hTrip (hGP a v b h₁ h₂ h₃) hu' hw' hSee'

private theorem GeodesicFork.no_fork (S : PolygonSides P R) (hLeft : S.LeftNeighborhood)
    (hCompact : IsCompact R) (hOutside : IsPreconnected Rᶜ) (hGP : Projection.GeneralPosition P)
    (F : GeodesicFork P R) : False := by
  refine F.no_fork_of_corner_optimality hCompact hOutside hGP
    (fun v => by simpa only [S.closed.closure_eq] using frontier_subset_closure (S.vertices v)) ?_ ?_
  · intro a v b u w hTrip hTurn hu hw
    exact vertex_minimum_corner_cannot_shortcut S hLeft hCompact F.first_walk F.first_minimum hTrip hTurn hu hw
  · intro a v b u w hTrip hTurn hu hw
    exact vertex_minimum_corner_cannot_shortcut S hLeft hCompact F.second_walk F.second_minimum hTrip hTurn hu hw

theorem simple_geodesics_unique_in_polygon (S : PolygonSides P R) (hLeft : S.LeftNeighborhood)
    (hCompact : IsCompact R) (hOutside : IsPreconnected Rᶜ) (hGP : Projection.GeneralPosition P) :
    SimpleGeodesicsUnique P R := by
  intro s t xs ys hX hY hNoX hNoY hMinX hMinY
  by_contra hDifferent
  obtain ⟨F⟩ := geodesicFork_exists_of_two_minimizers hX hY hNoX hNoY hMinX hMinY hDifferent
  exact F.no_fork S hLeft hCompact hOutside hGP

def RootPaths.ofSimplePolygon {S : PolygonSides P R} (B : S.CyclicBoundary)
    (C : BoundaryOrder n) (hNext : ∀ p, C.next p = B.next p) (hLeft : S.LeftNeighborhood)
    (hCompact : IsCompact R) (hOutside : IsPreconnected Rᶜ) (hGP : Projection.GeneralPosition P)
    (root : Fin n) : RootPaths P R root :=
  RootPaths.ofCompactBoundary B C hNext hLeft hCompact (simple_geodesics_unique_in_polygon S hLeft hCompact hOutside hGP) root

end
end ConvexLean.PolygonVisibility.ParentJournal
