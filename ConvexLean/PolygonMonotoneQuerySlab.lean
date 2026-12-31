import ConvexLean.PolygonMonotoneBandStep
import ConvexLean.PolygonMonotoneHelperEvent
import ConvexLean.PolygonMonotoneUpperContact

/-! The lower side selected by a sweep query bounds the preceding slab
that contains the query vertex at its right wall. -/

namespace ConvexLean.PolygonVisibility.MonotoneStatus

open scoped Topology
noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {S : PolygonSides P R}

theorem BandSlab.exists_for_active_lower (B : S.CyclicBoundary) (hLeft : S.LeftNeighborhood)
    (hCompact : IsCompact R) (hX : Function.Injective fun i => (P.pt i).1)
    {a b e : Fin n} (hWidth : (P.pt a).1 < (P.pt b).1)
    (hNo : ∀ i, ¬ (P.pt i).1 ∈ Set.Ioo (P.pt a).1 (P.pt b).1)
    (he : lowerActiveBefore P B.next (P.pt b).1 e) : ∃ f, BandSlab P B a b e f := by
  let x := ((P.pt a).1 + (P.pt b).1) / 2
  have hx : x ∈ Set.Ioo (P.pt a).1 (P.pt b).1 := by
    constructor <;> dsimp [x] <;> linarith
  have hGeneric (i : Fin n) : x ≠ (P.pt i).1 := fun h => hNo i (h ▸ hx)
  have hEL : (P.pt e).1 ≤ (P.pt a).1 := le_of_not_gt fun h => hNo e ⟨h,he.1⟩
  have hEX := hEL.trans_lt hx.1
  have hXE := hx.2.trans_le he.2
  have hE := hEX.trans hXE
  obtain ⟨f,hFX,hXF,hOrder,hInside⟩ :=
    ascending_side_has_upper_mate B hLeft hCompact hX hGeneric hEX hXE
  have hF := hFX.trans hXF
  have hf : spansColumn P B.next x f := by
    simpa only [spansColumn,min_eq_right hF.le,max_eq_left hF.le] using And.intro hFX hXF
  have he' : spansColumn P B.next x e := by
    simpa only [spansColumn,min_eq_left hE.le,max_eq_right hE.le] using And.intro hEX hXE
  have hConsecutive (u : Fin n) (hu : spansColumn P B.next x u) :
      ¬ (lowerHeight P B.next e x < lowerHeight P B.next u x ∧
          lowerHeight P B.next u x < lowerHeight P B.next f x) := by
    rintro ⟨hLow,hHigh⟩
    have hDistinct := S.distinctEndpoints _ (B.outgoing u)
    have hNe : (P.pt (B.next u)).1 ≠ (P.pt u).1 := fun h => hDistinct (hX h).symm
    have hFront := S.onFrontier _ (B.outgoing u) (height_on_closed_span hNe hu.1.le hu.2.le)
    exact Set.disjoint_left.mp disjoint_interior_frontier (hInside _ hLow hHigh) hFront
  exact ⟨f,slab_of_sample B hLeft hX hWidth hNo hE hF hx he' hf hOrder hConsecutive⟩

theorem BandSlab.query_vertex_below_upper {B : S.CyclicBoundary} {a b e f : Fin n}
    (h : BandSlab P B a b e f) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) (hEnd : B.next e ≠ b)
    (hClear : ∀ y, lowerHeight P B.next e (P.pt b).1 < y → y < (P.pt b).2 →
      ((P.pt b).1,y) ∈ interior R) :
    (P.pt b).2 ≤ lowerHeight P B.next f (P.pt b).1 := by
  have hep : (P.pt e).1 < (P.pt b).1 := h.lowerLeft.trans_lt h.width
  have heq : (P.pt b).1 < (P.pt (B.next e)).1 :=
    h.lowerRight.lt_of_ne (fun he => hEnd (hX he.symm))
  have hfp : (P.pt (B.next f)).1 < (P.pt b).1 := h.upperLeft.trans_lt h.width
  have heInc := hep.trans heq
  have hfDec := hfp.trans_le h.upperRight
  have hNe : e ≠ f := by
    rintro rfl
    exact heInc.not_gt hfDec
  have he : spansColumn P B.next (P.pt b).1 e := by
    simpa only [spansColumn,min_eq_left heInc.le,max_eq_right heInc.le] using And.intro hep heq
  have hf : min (P.pt f).1 (P.pt (B.next f)).1 ≤ (P.pt b).1 ∧
      (P.pt b).1 ≤ max (P.pt f).1 (P.pt (B.next f)).1 := by
    simpa only [min_eq_right hfDec.le,max_eq_left hfDec.le] using And.intro hfp.le h.upperRight
  have hOrder := h.right_order.lt_of_ne (height_neq_at_open_side B hGP hX hNe he hf)
  by_contra! hv
  have hFront := S.onFrontier _ (B.outgoing f) (height_on_closed_span hfDec.ne hf.1 hf.2)
  exact Set.disjoint_left.mp disjoint_interior_frontier (hClear _ hOrder hv) hFront

theorem BandSlab.query_upper_ends_of_not_split {B : S.CyclicBoundary} {a b e f : Fin n}
    (h : BandSlab P B a b e f) (hLeft : S.LeftNeighborhood) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1)
    (hBelow : lowerHeight P B.next e (P.pt b).1 < (P.pt b).2)
    (hTop : (P.pt b).2 ≤ lowerHeight P B.next f (P.pt b).1)
    (hNotSplit : monotoneVertexKind P B.next b ≠ .split) : f = b := by
  have hAt : (P.pt b).2 = lowerHeight P B.next f (P.pt b).1 := by
    by_contra hNe
    exact hNotSplit (interior_band_event_is_split B hLeft hGP hX b h.width h.contains hBelow
      (hTop.lt_of_ne hNe))
  rcases side_height_eq_vertex_only_at_endpoint B hGP hX hAt.symm with hf | hNext
  · exact hf.symm
  · exact ((h.upperLeft.trans_lt h.width).ne (congrArg (fun i => (P.pt i).1) hNext.symm)).elim

theorem query_event_has_previous_band (B : S.CyclicBoundary) (hLeft : S.LeftNeighborhood)
    (hCompact : IsCompact R) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) {a b : Fin n}
    (hWidth : (P.pt a).1 < (P.pt b).1)
    (hNo : ∀ i, ¬ (P.pt i).1 ∈ Set.Ioo (P.pt a).1 (P.pt b).1)
    (hEvent : monotoneVertexKind P B.next b = .split ∨ monotoneVertexKind P B.next b = .merge ∨
      monotoneVertexKind P B.next b = .queryLower) :
    ∃ e f, BandSlab P B a b e f ∧ B.next e ≠ b ∧
      lowerHeight P B.next e (P.pt b).1 < (P.pt b).2 ∧
      (P.pt b).2 ≤ lowerHeight P B.next f (P.pt b).1 ∧
      ∀ u, lowerActiveBefore P B.next (P.pt b).1 u → lowerHeight P B.next u (P.pt b).1 < (P.pt b).2 →
        lowerHeight P B.next u (P.pt b).1 ≤ lowerHeight P B.next e (P.pt b).1 := by
  obtain ⟨e,he,hEnd,hBelow,hClear,hMax⟩ := query_event_has_lower_edge B hLeft hCompact hGP hX b hEvent
  obtain ⟨f,hSlab⟩ := BandSlab.exists_for_active_lower B hLeft hCompact hX hWidth hNo he
  exact ⟨e,f,hSlab,hEnd,hBelow,hSlab.query_vertex_below_upper hGP hX hEnd hClear,hMax⟩

end
end ConvexLean.PolygonVisibility.MonotoneStatus
