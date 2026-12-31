import ConvexLean.PolygonHalfEdgeEmbedding
import ConvexLean.PolygonCorner

namespace ConvexLean.PolygonVisibility.HalfEdge

open scoped Topology

noncomputable section

variable {n : Nat} {P : Input n} {R : Set Point}

def strictCorner (a p b x : Point) : Prop :=
  if 0 < orient a p b then 0 < orient a p x ∧ 0 < orient p b x
  else 0 < orient a p x ∨ 0 < orient p b x

def closedCorner (a p b x : Point) : Prop :=
  if 0 < orient a p b then 0 ≤ orient a p x ∧ 0 ≤ orient p b x
  else 0 ≤ orient a p x ∨ 0 ≤ orient p b x

theorem strictCorner_closed {a p b x : Point} (h : strictCorner a p b x) : closedCorner a p b x := by
  by_cases hTurn : 0 < orient a p b
  · simpa only [closedCorner,ite_eq_left hTurn] using
      (show 0 ≤ orient a p x ∧ 0 ≤ orient p b x from by
        rw [strictCorner,ite_eq_left hTurn] at h
        exact ⟨h.1.le,h.2.le⟩)
  · rw [strictCorner,ite_eq_right hTurn] at h
    rw [closedCorner,ite_eq_right hTurn]
    exact h.imp (·.le) (·.le)

theorem strictCorner_open (a p b : Point) : IsOpen {x | strictCorner a p b x} := by
  have hIn : Continuous (orient a p) := by unfold orient; fun_prop
  have hOut : Continuous (orient p b) := by unfold orient; fun_prop
  have hA : IsOpen {x | 0 < orient a p x} := isOpen_lt continuous_const hIn
  have hB : IsOpen {x | 0 < orient p b x} := isOpen_lt continuous_const hOut
  by_cases hTurn : 0 < orient a p b
  · have hSet : {x | strictCorner a p b x} = {x | 0 < orient a p x} ∩ {x | 0 < orient p b x} := by
      ext x
      simp [strictCorner,hTurn]
    exact hSet.symm ▸ hA.inter hB
  · have hSet : {x | strictCorner a p b x} = {x | 0 < orient a p x} ∪ {x | 0 < orient p b x} := by
      ext x
      simp [strictCorner,hTurn]
    exact hSet.symm ▸ hA.union hB

theorem strictCorner_radial {a p b x y : Point} (h : strictCorner a p b x) (hy : y ∈ openSegment ℝ p x) :
    strictCorner a p b y := by
  obtain ⟨r,s,_,hs,hSum,rfl⟩ := hy
  have hIn : orient a p (r • p+s • x) = s*orient a p x := by
    rw [orientation_combination _ _ _ _ hSum]
    simp [orient,mul_comm]
  have hOut : orient p b (r • p+s • x) = s*orient p b x := by
    rw [orientation_combination _ _ _ _ hSum]
    simp [orient,mul_comm]
  simpa only [strictCorner,hIn,hOut,mul_pos_iff_of_pos_left hs] using h

theorem strictCorner_interior {a p b y : Point} {radius : ℝ}
    (hBall : ∀ z ∈ Metric.ball p radius, z ∈ R ↔ closedCorner a p b z)
    (hy : y ∈ Metric.ball p radius) (hInside : strictCorner a p b y) : y ∈ interior R := by
  apply mem_interior_iff_mem_nhds.mpr
  have hOpen := (Metric.isOpen_ball (x := p) (ε := radius)).inter (strictCorner_open a p b)
  refine Filter.mem_of_superset (hOpen.mem_nhds ⟨hy,hInside⟩) ?_
  exact fun z hz => (hBall z hz.1).mpr (strictCorner_closed hz.2)

theorem strictCorner_ray_enters_polygon (S : PolygonSides P R) (hLeft : S.LeftNeighborhood)
    (hGP : Projection.GeneralPosition P) {a p b : Fin n} (hIncoming : (a,p) ∈ S.sides) (hOutgoing : (p,b) ∈ S.sides)
    (hNe : a ≠ b) (hEnds : ∀ e ∈ S.sides, (e.1 = p ∨ e.2 = p) → e = (a,p) ∨ e = (p,b))
    {x : Point} (hCorner : strictCorner (P.pt a) (P.pt p) (P.pt b) x) :
    ∃ y ∈ openSegment ℝ (P.pt p) x, y ∈ interior R := by
  obtain ⟨radius,hPos,hBall⟩ := S.vertex_filled_ball hLeft hGP hIncoming hOutgoing hNe hEnds
  have hp : P.pt p ∈ closure (openSegment ℝ (P.pt p) x) :=
    segment_subset_closure_openSegment (left_mem_segment ℝ _ _)
  obtain ⟨y,hyNear,hySegment⟩ := mem_closure_iff_nhds.mp hp _ (Metric.ball_mem_nhds _ hPos)
  exact ⟨y,hySegment,strictCorner_interior (fun z hz => hBall z hz) hyNear (strictCorner_radial hCorner hySegment)⟩

theorem strictCorner_negates_reversed {a p b x : Point} (hTurn : orient a p b ≠ 0)
    (h : strictCorner b p a x) : ¬ closedCorner a p b x := by
  have hRevTurn : orient p b a = orient a p b := (orient_cycle a p b).symm
  have hSwap : orient b p a = -orient a p b := by rw [orient_swap b p a,hRevTurn]
  have hIn : orient b p x = -orient p b x := orient_swap b p x
  have hOut : orient p a x = -orient a p x := orient_swap p a x
  unfold strictCorner at h
  rw [hSwap,hIn,hOut] at h
  unfold closedCorner
  rcases lt_or_gt_of_ne hTurn with hNeg | hPos
  · rw [ite_eq_right hNeg.not_gt]
    rw [ite_eq_left (neg_pos.mpr hNeg)] at h
    exact fun hh => hh.elim (fun he => (neg_nonpos.mpr he).not_gt h.2) (fun he => (neg_nonpos.mpr he).not_gt h.1)
  · rw [ite_eq_left hPos]
    rw [ite_eq_right (neg_nonpos.mpr hPos.le).not_gt] at h
    exact fun hh => h.elim (fun he => (neg_nonpos.mpr hh.2).not_gt he) (fun he => (neg_nonpos.mpr hh.1).not_gt he)

theorem reversed_strictCorner_ray_exits_polygon (S : PolygonSides P R) (hLeft : S.LeftNeighborhood)
    (hGP : Projection.GeneralPosition P) {a p b : Fin n} (hIncoming : (a,p) ∈ S.sides) (hOutgoing : (p,b) ∈ S.sides)
    (hNe : a ≠ b) (hEnds : ∀ e ∈ S.sides, (e.1 = p ∨ e.2 = p) → e = (a,p) ∨ e = (p,b))
    {x : Point} (hCorner : strictCorner (P.pt b) (P.pt p) (P.pt a) x) :
    ∃ y ∈ openSegment ℝ (P.pt p) x, y ∉ R := by
  obtain ⟨radius,hPos,hBall⟩ := S.vertex_filled_ball hLeft hGP hIncoming hOutgoing hNe hEnds
  have hp : P.pt p ∈ closure (openSegment ℝ (P.pt p) x) :=
    segment_subset_closure_openSegment (left_mem_segment ℝ _ _)
  obtain ⟨y,hyNear,hySegment⟩ := mem_closure_iff_nhds.mp hp _ (Metric.ball_mem_nhds _ hPos)
  have hTurn := hGP a p b (S.distinctEndpoints _ hIncoming) hNe (S.distinctEndpoints _ hOutgoing)
  exact ⟨y,hySegment,fun hy => strictCorner_negates_reversed hTurn (strictCorner_radial hCorner hySegment) ((hBall y hyNear).mp hy)⟩

end
end ConvexLean.PolygonVisibility.HalfEdge
