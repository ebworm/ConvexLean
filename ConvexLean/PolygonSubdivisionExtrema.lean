import ConvexLean.PolygonHalfEdgeSubdivision
import ConvexLean.PolygonMonotoneEvents

namespace ConvexLean.PolygonVisibility.HalfEdge

noncomputable section

variable {n m size : Nat} {P : Input n} {Q : Input size} {R F : Set Point}

def reflexExtremum (a p b : Point) : Prop :=
  orient a p b < 0 ∧ ((p.1 < a.1 ∧ p.1 < b.1) ∨ (a.1 < p.1 ∧ b.1 < p.1))

/-- A reflex sector with both sides in one horizontal half-plane contains
    every ray in the opposite half-plane. -/
theorem strictCorner_of_opposite_ray (a p b x : Point) (ha : a.1 ≠ p.1) (hb : b.1 ≠ p.1) (hx : x.1 ≠ p.1)
    (hReflex : orient a p b < 0) (hSame : p.1 < a.1 ↔ p.1 < b.1)
    (hOpp : ¬ (p.1 < a.1 ↔ p.1 < x.1)) : strictCorner a p b x := by
  have hPosAB : 0 < orient p a b := by
    rw [orient_swap_last p a b,← orient_cycle a p b]
    exact neg_pos.mpr hReflex
  have hSlopes := (orient_positive_slope_order p a b ha hb).mp hPosAB
  rw [ite_eq_left hSame] at hSlopes
  have hOppXA : ¬ (p.1 < x.1 ↔ p.1 < a.1) := fun h => hOpp h.symm
  have hOppBX : ¬ (p.1 < b.1 ↔ p.1 < x.1) := fun h => hOpp (hSame.trans h)
  simp only [strictCorner,ite_eq_right hReflex.not_gt,orient_cycle a p x,
    orient_positive_slope_order p x a hx ha,orient_positive_slope_order p b x hb hx,
    ite_eq_right hOppXA,ite_eq_right hOppBX]
  by_cases h : slope p a < slope p x
  · exact Or.inl h
  · exact Or.inr ((le_of_not_gt h).trans_lt hSlopes)

/-- An opposite-side interior chord at each original split or merge
    rules out every reflex horizontal extremum of a conforming child. -/
theorem subdivision_sector_not_reflex_extremum (outer : PolygonSides P R) (B : outer.CyclicBoundary)
    (outerLeft : outer.LeftNeighborhood) (child : PolygonSides Q F) (childLeft : child.LeftNeighborhood)
    (labels : Fin size ↪ Fin n) (coords : ∀ i, Q.pt i = P.pt (labels i))
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hSubset : F ⊆ R) (edges : Edges n m)
    (hNoEntry : ∀ dart, Disjoint (openSegment ℝ (P.pt (source edges dart)) (P.pt (destination edges dart))) (interior F))
    (hSplit : ∀ v, monotoneVertexKind P B.next v = .split →
      ∃ dart, source edges dart = v ∧ (P.pt (destination edges dart)).1 < (P.pt v).1)
    (hMerge : ∀ v, monotoneVertexKind P B.next v = .merge →
      ∃ dart, source edges dart = v ∧ (P.pt v).1 < (P.pt (destination edges dart)).1)
    {a p b : Fin size} (hIn : (a,p) ∈ child.sides) (hOut : (p,b) ∈ child.sides) (hNe : a ≠ b)
    (hEnds : ∀ e ∈ child.sides, (e.1 = p ∨ e.2 = p) → e = (a,p) ∨ e = (p,b)) :
    ¬ reflexExtremum (Q.pt a) (Q.pt p) (Q.pt b) := by
  rintro ⟨hReflex,hBoth⟩
  let v := labels p
  let q := P.pt v
  let prev := B.next.symm v
  let next := B.next v
  let right (i : Fin n) : Prop := q.1 < (P.pt i).1
  have hChildGP : Projection.GeneralPosition Q := by
    intro a b c hab hac hbc
    simp only [coords]
    exact hGP _ _ _ (labels.injective.ne hab) (labels.injective.ne hac) (labels.injective.ne hbc)
  have hDirA : (P.pt (labels a)).1 ≠ q.1 := fun he => child.distinctEndpoints _ hIn (labels.injective (hX he))
  have hDirB : (P.pt (labels b)).1 ≠ q.1 := fun he => child.distinctEndpoints _ hOut (labels.injective (hX he).symm)
  have hSame : right (labels a) ↔ right (labels b) := by
    rw [coords a,coords p,coords b] at hBoth
    rcases hBoth with ⟨hA,hB⟩ | ⟨hA,hB⟩
    · exact ⟨fun _ => hB,fun _ => hA⟩
    · exact ⟨fun he => (hA.not_gt he).elim,fun he => (hB.not_gt he).elim⟩
  have hReflex' : orient (P.pt (labels a)) q (P.pt (labels b)) < 0 := by simpa only [coords] using hReflex
  have hWedge (x : Point) (hDx : x.1 ≠ q.1) (hOpp : ¬ (right (labels a) ↔ q.1 < x.1)) :
      strictCorner (Q.pt a) (Q.pt p) (Q.pt b) x := by
    rw [coords a,coords p,coords b]
    exact strictCorner_of_opposite_ray _ _ _ _ hDirA hDirB hDx hReflex' hSame hOpp
  have hForbidden (x : Point) (hDx : x.1 ≠ q.1) (hOpp : ¬ (right (labels a) ↔ q.1 < x.1))
      (hAvoid : Disjoint (openSegment ℝ q x) (interior F)) : False := by
    obtain ⟨y,hy,hInt⟩ := strictCorner_ray_enters_polygon child childLeft hChildGP hIn hOut hNe hEnds (hWedge x hDx hOpp)
    rw [coords p] at hy
    exact Set.disjoint_left.mp hAvoid hy hInt
  have hOriginalAvoid (w : Fin n) (hFront : segment ℝ q (P.pt w) ⊆ frontier R) :
      Disjoint (openSegment ℝ q (P.pt w)) (interior F) :=
    Set.disjoint_left.mpr (fun y hy hInt => Set.disjoint_left.mp disjoint_interior_frontier
      (interior_mono hSubset hInt) (hFront (openSegment_subset_segment ℝ _ _ hy)))
  have hPrevSide : (prev,v) ∈ outer.sides := B.incoming v
  have hNextSide : (v,next) ∈ outer.sides := B.outgoing v
  have hDxPrev : (P.pt prev).1 ≠ q.1 := fun he => outer.distinctEndpoints _ hPrevSide (hX he)
  have hDxNext : (P.pt next).1 ≠ q.1 := fun he => outer.distinctEndpoints _ hNextSide (hX he).symm
  have hPrevSame : right (labels a) ↔ right prev := by
    by_contra h
    have hFront : segment ℝ q (P.pt prev) ⊆ frontier R := by
      rw [segment_symm]
      exact outer.onFrontier _ hPrevSide
    exact hForbidden (P.pt prev) hDxPrev h (hOriginalAvoid prev hFront)
  have hNextSame : right (labels a) ↔ right next := by
    by_contra h
    exact hForbidden (P.pt next) hDxNext h (hOriginalAvoid next (outer.onFrontier _ hNextSide))
  have hOrigTurn := hGP prev v next (outer.distinctEndpoints _ hPrevSide) (B.distinctNeighbors v)
    (outer.distinctEndpoints _ hNextSide)
  rcases lt_or_gt_of_ne hOrigTurn with hOriginalReflex | hOriginalConvex
  · by_cases hSide : right (labels a)
    · have hP : (P.pt v).1 < (P.pt (B.next.symm v)).1 := hPrevSame.mp hSide
      have hN : (P.pt v).1 < (P.pt (B.next v)).1 := hNextSame.mp hSide
      have hEvent : monotoneVertexKind P B.next v = .split := by
        have hTurn : ¬ 0 < orient (P.pt (B.next.symm v)) (P.pt v) (P.pt (B.next v)) := hOriginalReflex.not_gt
        simp [monotoneVertexKind,hP,hN,hTurn]
      obtain ⟨dart,hSource,hDest⟩ := hSplit v hEvent
      have hAvoid := hNoEntry dart
      rw [hSource] at hAvoid
      exact hForbidden (P.pt (destination edges dart)) hDest.ne
        (fun he => hDest.not_gt (he.mp hSide)) hAvoid
    · have hP : (P.pt (B.next.symm v)).1 < (P.pt v).1 :=
        lt_of_le_of_ne (le_of_not_gt (fun he => hSide (hPrevSame.mpr he))) hDxPrev
      have hN : (P.pt (B.next v)).1 < (P.pt v).1 :=
        lt_of_le_of_ne (le_of_not_gt (fun he => hSide (hNextSame.mpr he))) hDxNext
      have hEvent : monotoneVertexKind P B.next v = .merge := by
        have hTurn : ¬ 0 < orient (P.pt (B.next.symm v)) (P.pt v) (P.pt (B.next v)) := hOriginalReflex.not_gt
        simp [monotoneVertexKind,hP.not_gt,hN,hTurn]
      obtain ⟨dart,hSource,hDest⟩ := hMerge v hEvent
      have hAvoid := hNoEntry dart
      rw [hSource] at hAvoid
      exact hForbidden (P.pt (destination edges dart)) hDest.ne'
        (fun he => hSide (he.mpr hDest)) hAvoid
  · let x : Point := if right (labels a) then (q.1-1,q.2) else (q.1+1,q.2)
    have hChoice : x.1 ≠ q.1 ∧ ¬ (right (labels a) ↔ q.1 < x.1) := by
      by_cases h : right (labels a)
      · simp only [x,ite_eq_left h]
        refine ⟨by linarith,fun he => ?_⟩
        have hs := he.mp h
        linarith
      · simp only [x,ite_eq_right h]
        exact ⟨by linarith,fun he => h (he.mpr (by linarith))⟩
    have hExteriorTurn : orient (P.pt next) q (P.pt prev) < 0 := by
      rw [orient_swap (P.pt next) q (P.pt prev),← orient_cycle (P.pt prev) q (P.pt next)]
      exact neg_neg_of_pos hOriginalConvex
    have hExteriorCorner := strictCorner_of_opposite_ray (P.pt next) q (P.pt prev) x hDxNext hDxPrev hChoice.1
      hExteriorTurn (hNextSame.symm.trans hPrevSame) (fun he => hChoice.2 (hNextSame.trans he))
    obtain ⟨δ,hδ,hChildBall⟩ := child.vertex_filled_ball childLeft hChildGP hIn hOut hNe hEnds
    obtain ⟨ε,hε,hOuterBall⟩ := outer.vertex_filled_ball outerLeft hGP hPrevSide hNextSide
      (B.distinctNeighbors v) (B.incident v)
    have hClose : q ∈ closure (openSegment ℝ q x) := segment_subset_closure_openSegment (left_mem_segment ℝ _ _)
    obtain ⟨y,hy,hSegment⟩ := mem_closure_iff_nhds.mp hClose _
      (Filter.inter_mem (Metric.ball_mem_nhds q hδ) (Metric.ball_mem_nhds q hε))
    have hChildSegment : y ∈ openSegment ℝ (Q.pt p) x := by rwa [coords p]
    have hyLocal : y ∈ Metric.ball (Q.pt p) δ := by
      rw [coords p]
      exact hy.1
    have hInterior := strictCorner_interior (fun z hz => hChildBall z hz) hyLocal
      (strictCorner_radial (hWedge x hChoice.1 hChoice.2) hChildSegment)
    have hExterior := strictCorner_negates_reversed hOrigTurn (strictCorner_radial hExteriorCorner hSegment)
    exact hExterior ((hOuterBall y hy.2).mp (hSubset (interior_subset hInterior)))

theorem subdivision_child_has_no_split_merge (outer : PolygonSides P R) (B : outer.CyclicBoundary)
    (outerLeft : outer.LeftNeighborhood) (child : PolygonSides Q F) (C : child.CyclicBoundary)
    (childLeft : child.LeftNeighborhood) (labels : Fin size ↪ Fin n) (coords : ∀ i, Q.pt i = P.pt (labels i))
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hSubset : F ⊆ R) (edges : Edges n m)
    (hNoEntry : ∀ dart, Disjoint (openSegment ℝ (P.pt (source edges dart)) (P.pt (destination edges dart))) (interior F))
    (hSplit : ∀ v, monotoneVertexKind P B.next v = .split →
      ∃ dart, source edges dart = v ∧ (P.pt (destination edges dart)).1 < (P.pt v).1)
    (hMerge : ∀ v, monotoneVertexKind P B.next v = .merge →
      ∃ dart, source edges dart = v ∧ (P.pt v).1 < (P.pt (destination edges dart)).1) :
    (∀ p, monotoneVertexKind Q C.next p ≠ .split) ∧ (∀ p, monotoneVertexKind Q C.next p ≠ .merge) := by
  have hChildGP : Projection.GeneralPosition Q := by
    intro a b c hab hac hbc
    simp only [coords]
    exact hGP _ _ _ (labels.injective.ne hab) (labels.injective.ne hac) (labels.injective.ne hbc)
  have hChildX : Function.Injective fun i => (Q.pt i).1 := by
    intro a b he
    simp only [coords] at he
    exact labels.injective (hX he)
  have noExtremum (p : Fin size) : ¬ reflexExtremum (Q.pt (C.next.symm p)) (Q.pt p) (Q.pt (C.next p)) :=
    subdivision_sector_not_reflex_extremum outer B outerLeft child childLeft labels coords hGP hX hSubset edges
      hNoEntry hSplit hMerge (C.incoming p) (C.outgoing p) (C.distinctNeighbors p) (C.incident p)
  constructor
  · intro p hp
    have h := monotoneVertexKind_signature C hChildGP hChildX p
    rw [hp] at h
    exact noExtremum p ⟨h.2.2,Or.inl ⟨h.1,h.2.1⟩⟩
  · intro p hp
    have h := monotoneVertexKind_signature C hChildGP hChildX p
    rw [hp] at h
    exact noExtremum p ⟨h.2.2,Or.inr ⟨h.1,h.2.1⟩⟩

end
end ConvexLean.PolygonVisibility.HalfEdge
