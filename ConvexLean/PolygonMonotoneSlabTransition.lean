import ConvexLean.PolygonMonotoneQuerySlab
import ConvexLean.PolygonMonotoneMergeBands

/-! Geometry of the old and new bands incident to a sweep vertex. -/

namespace ConvexLean.PolygonVisibility.MonotoneStatus

open scoped Topology
noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {S : PolygonSides P R}

theorem BandSlab.lower_spans {B : S.CyclicBoundary} {a b e f : Fin n}
    (h : BandSlab P B a b e f) {x : ℝ} (hx : x ∈ Set.Ioo (P.pt a).1 (P.pt b).1) :
    spansColumn P B.next x e := by
  have hE := h.lowerLeft.trans_lt (h.width.trans_le h.lowerRight)
  simpa only [spansColumn,min_eq_left hE.le,max_eq_right hE.le] using
    And.intro (h.lowerLeft.trans_lt hx.1) (hx.2.trans_le h.lowerRight)

theorem BandSlab.upper_spans {B : S.CyclicBoundary} {a b e f : Fin n}
    (h : BandSlab P B a b e f) {x : ℝ} (hx : x ∈ Set.Ioo (P.pt a).1 (P.pt b).1) :
    spansColumn P B.next x f := by
  have hF := h.upperLeft.trans_lt (h.width.trans_le h.upperRight)
  simpa only [spansColumn,min_eq_right hF.le,max_eq_left hF.le] using
    And.intro (h.upperLeft.trans_lt hx.1) (hx.2.trans_le h.upperRight)

theorem BandSlab.upper_unique {B : S.CyclicBoundary} {a b e f g : Fin n}
    (h : BandSlab P B a b e f) (hg : BandSlab P B a b e g)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1) : f = g := by
  by_contra hNe
  let x := ((P.pt a).1 + (P.pt b).1) / 2
  have hx : x ∈ Set.Ioo (P.pt a).1 (P.pt b).1 := by
    constructor <;> dsimp [x] <;> linarith [h.width]
  have hf := h.upper_spans hx
  have hg' := hg.upper_spans hx
  rcases lt_or_gt_of_ne (side_heights_distinct B hGP hX hNe hf hg') with hFG | hGF
  · exact Set.disjoint_left.mp disjoint_interior_frontier
      (helperBand_interior (z := (x,lowerHeight P B.next f x)) hg.contains hx.1 hx.2 (h.order x hx) hFG)
      (S.onFrontier _ (B.outgoing f) (side_height_on_column B hX hf))
  · exact Set.disjoint_left.mp disjoint_interior_frontier
      (helperBand_interior (z := (x,lowerHeight P B.next g x)) h.contains hx.1 hx.2 (hg.order x hx) hGF)
      (S.onFrontier _ (B.outgoing g) (side_height_on_column B hX hg'))

theorem BandSlab.wall_columns {B : S.CyclicBoundary} {a b e f : Fin n} (h : BandSlab P B a b e f)
    (hX : Function.Injective fun i => (P.pt i).1) (he : B.next e ≠ b) (hf : f ≠ b) :
    spansColumn P B.next (P.pt b).1 e ∧ spansColumn P B.next (P.pt b).1 f := by
  have hEL := h.lowerLeft.trans_lt h.width
  have hFL := h.upperLeft.trans_lt h.width
  have hER := h.lowerRight.lt_of_ne (fun hEq => he (hX hEq.symm))
  have hFR := h.upperRight.lt_of_ne (fun hEq => hf (hX hEq.symm))
  have hE := hEL.trans hER
  have hF := hFL.trans hFR
  exact ⟨by simpa only [spansColumn,min_eq_left hE.le,max_eq_right hE.le] using And.intro hEL hER,
    by simpa only [spansColumn,min_eq_right hF.le,max_eq_left hF.le] using And.intro hFL hFR⟩

theorem BandSlab.nearest_at_wall {B : S.CyclicBoundary} {a b e f : Fin n}
    (h : BandSlab P B a b e f) (hX : Function.Injective fun i => (P.pt i).1)
    (hTop : (P.pt b).2 ≤ lowerHeight P B.next f (P.pt b).1) {u : Fin n}
    (hu : lowerActiveBefore P B.next (P.pt b).1 u)
    (hBelow : lowerHeight P B.next u (P.pt b).1 < (P.pt b).2) :
    lowerHeight P B.next u (P.pt b).1 ≤ lowerHeight P B.next e (P.pt b).1 := by
  by_contra! hAbove
  have hAsc := hu.1.trans_le hu.2
  exact previous_band_excludes_side B hX h.width h.contains
    (by simpa only [min_eq_left hAsc.le] using hu.1)
    (by simpa only [max_eq_right hAsc.le] using hu.2) ⟨hAbove,hBelow.trans_le hTop⟩

theorem BandSlab.findBelow_at_wall {B : S.CyclicBoundary} {a b e f : Fin n}
    (h : BandSlab P B a b e f) (hX : Function.Injective fun i => (P.pt i).1)
    (he : B.next e ≠ b) (hBelow : lowerHeight P B.next e (P.pt b).1 < (P.pt b).2)
    (hTop : (P.pt b).2 ≤ lowerHeight P B.next f (P.pt b).1) {tree : MeetingTree.Tree n}
    (hBal : BalancedStatus.Balanced P tree) (hOrdered : Ordered P B.next (P.pt b).1 tree)
    (hActive : ∀ u, u ∈ tree.lines ↔ lowerActiveBefore P B.next (P.pt b).1 u ∧ B.next u ≠ b) :
    (findBelow P B.next (P.pt b).1 (P.pt b).2 tree).out = some e := by
  have hE := (hActive e).mpr ⟨⟨h.lowerLeft.trans_lt h.width,h.lowerRight⟩,he⟩
  exact findBelow_verified hBal hOrdered hE hBelow (fun u hu => h.nearest_at_wall hX hTop ((hActive u).mp hu).1)

theorem BandSlab.after_wall {B : S.CyclicBoundary} {b c e f : Fin n}
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hWidth : (P.pt b).1 < (P.pt c).1)
    (hNo : ∀ i, ¬ (P.pt i).1 ∈ Set.Ioo (P.pt b).1 (P.pt c).1)
    (heL : (P.pt e).1 ≤ (P.pt b).1) (hfL : (P.pt (B.next f)).1 ≤ (P.pt b).1)
    (heR : (P.pt b).1 < (P.pt (B.next e)).1) (hfR : (P.pt b).1 < (P.pt f).1)
    (hOrder : lowerHeight P B.next e (P.pt b).1 < lowerHeight P B.next f (P.pt b).1)
    (hIn : helperBand (P.pt b).1 (P.pt c).1 (P.pt e) (P.pt (B.next e)) (P.pt f) (P.pt (B.next f)) ⊆ R) :
    BandSlab P B b c e f := by
  have hER : (P.pt c).1 ≤ (P.pt (B.next e)).1 := le_of_not_gt (fun h => hNo _ ⟨heR,h⟩)
  have hFR : (P.pt c).1 ≤ (P.pt f).1 := le_of_not_gt (fun h => hNo _ ⟨hfR,h⟩)
  have hAsc := heL.trans_lt heR
  have hDesc := hfL.trans_lt hfR
  refine ⟨hWidth,heL,hfL,hER,hFR,?_,hIn⟩
  intro x hx
  apply side_order_after_endpoint B hGP hX hx.1.le _ _ hOrder
  · intro t ht
    simpa only [spansColumn,min_eq_left hAsc.le,max_eq_right hAsc.le] using
      And.intro (heL.trans_lt ht.1) (ht.2.trans_lt (hx.2.trans_le hER))
  · intro t ht
    simpa only [spansColumn,min_eq_right hDesc.le,max_eq_left hDesc.le] using
      And.intro (hfL.trans_lt ht.1) (ht.2.trans_lt (hx.2.trans_le hFR))

theorem BandSlab.continue_outside {B : S.CyclicBoundary} {a b c e f : Fin n} (h : BandSlab P B a b e f)
    (hLeft : S.LeftNeighborhood) (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (he : B.next e ≠ b) (hf : f ≠ b) (hWidth : (P.pt b).1 < (P.pt c).1)
    (hNo : ∀ i, ¬ (P.pt i).1 ∈ Set.Ioo (P.pt b).1 (P.pt c).1)
    (hOutside : (P.pt b).2 < lowerHeight P B.next e (P.pt b).1 ∨
      lowerHeight P B.next f (P.pt b).1 < (P.pt b).2) : BandSlab P B b c e f := by
  have hEL := h.lowerLeft.trans_lt h.width
  have hFL := h.upperLeft.trans_lt h.width
  have hER := h.lowerRight.lt_of_ne (fun hEq => he (hX hEq.symm))
  have hFR := h.upperRight.lt_of_ne (fun hEq => hf (hX hEq.symm))
  have hAsc := hEL.trans hER
  have hDesc := hFL.trans hFR
  obtain ⟨he',hf'⟩ := h.wall_columns hX he hf
  have hNe : e ≠ f := fun hEq => hAsc.not_gt (hEq ▸ hDesc)
  have hOrder := h.right_order.lt_of_ne (height_neq_at_open_side B hGP hX hNe he' ⟨hf'.1.le,hf'.2.le⟩)
  exact BandSlab.after_wall hGP hX hWidth hNo hEL.le hFL.le hER hFR hOrder
    (unchanged_band_after_outside_vertex B hLeft hGP hX b h.width hWidth hNo he' hf' hAsc hOrder h.contains hOutside)

end
end ConvexLean.PolygonVisibility.MonotoneStatus
