import ConvexLean.PolygonMonotoneSweepUpdates

/-! A surviving band whose helper is not replaced keeps the same two sides. -/

namespace ConvexLean.PolygonVisibility.MonotoneStatus

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {S : PolygonSides P R}

theorem BandSlab.queried_at_wall {B : S.CyclicBoundary} {a b e f : Fin n} (h : BandSlab P B a b e f)
    (hX : Function.Injective fun i => (P.pt i).1) (he : B.next e ≠ b)
    (hBelow : lowerHeight P B.next e (P.pt b).1 < (P.pt b).2)
    (hTop : (P.pt b).2 ≤ lowerHeight P B.next f (P.pt b).1) (state : SweepState n)
    (hStatus : StatusAt P B.next (lowerActiveBefore P B.next) (P.pt b).1 state.active)
    (hKind : monotoneVertexKind P B.next b = .split ∨ monotoneVertexKind P B.next b = .merge ∨
      monotoneVertexKind P B.next b = .queryLower) :
    queriedSide P B.next b (monotoneVertexKind P B.next b) state = some e := by
  obtain ⟨hBal,hOrdered,hMem,_⟩ := retired_status B b hStatus
  have hFind := h.findBelow_at_wall hX he hBelow hTop hBal hOrdered hMem
  rcases hKind with hk | hk | hk <;>
    simpa only [queriedSide,hk,apply_ite (fun result : Cost.Counted (MeetingTree.Tree n) => result.out)] using hFind

theorem BandSlab.unchanged_of_not_queried {B : S.CyclicBoundary} {a b c e f : Fin n} (h : BandSlab P B a b e f)
    (hLeft : S.LeftNeighborhood) (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (he : B.next e ≠ b) (hWidth : (P.pt b).1 < (P.pt c).1)
    (hNo : ∀ i, ¬ (P.pt i).1 ∈ Set.Ioo (P.pt b).1 (P.pt c).1)
    (state : SweepState n) (hStatus : StatusAt P B.next (lowerActiveBefore P B.next) (P.pt b).1 state.active)
    (hNotQueried : queriedSide P B.next b (monotoneVertexKind P B.next b) state ≠ some e) :
    BandSlab P B b c e f := by
  have hEL := h.lowerLeft.trans_lt h.width
  have hER := h.lowerRight.lt_of_ne (fun hEq => he (hX hEq.symm))
  have hAsc := hEL.trans hER
  have heOpen : spansColumn P B.next (P.pt b).1 e := by
    simpa only [spansColumn,min_eq_left hAsc.le,max_eq_right hAsc.le] using And.intro hEL hER
  have hFL := h.upperLeft.trans_lt h.width
  have hf : f ≠ b := by
    intro hEq
    subst f
    have hAt : lowerHeight P B.next b (P.pt b).1 = (P.pt b).2 := height_left _ _
    have hDiff : e ≠ b := fun hEq => hEL.ne (congrArg (fun i => (P.pt i).1) hEq)
    have hStrict := h.right_order.lt_of_ne (height_neq_at_open_side B hGP hX hDiff heOpen
      ⟨min_le_left _ _,le_max_left _ _⟩)
    have hBelow := hStrict.trans_eq hAt
    have hKind : monotoneVertexKind P B.next b = .merge ∨ monotoneVertexKind P B.next b = .queryLower := by
      by_cases hm : monotoneVertexKind P B.next b = .merge
      · exact Or.inl hm
      · rcases h.event_cases hGP hX hm with hEnd | hEnd | hPrev | hEnd
        · exact (he hEnd.1).elim
        · exact (he hEnd.1).elim
        · exact Or.inr (by simp [monotoneVertexKind,hPrev.2.2,hFL.not_gt])
        · exact (hEnd.2 rfl).elim
    exact hNotQueried (h.queried_at_wall hX he hBelow hAt.ge state hStatus (Or.inr hKind))
  have hLowNe : lowerHeight P B.next e (P.pt b).1 ≠ (P.pt b).2 := by
    intro hEq
    rcases side_height_eq_vertex_only_at_endpoint B hGP hX hEq with hEnd | hEnd
    · exact hEL.ne (congrArg (fun i => (P.pt i).1) hEnd.symm)
    · exact he hEnd.symm
  have hHighNe : (P.pt b).2 ≠ lowerHeight P B.next f (P.pt b).1 := by
    intro hEq
    rcases side_height_eq_vertex_only_at_endpoint B hGP hX hEq.symm with hEnd | hEnd
    · exact hf hEnd.symm
    · exact hFL.ne (congrArg (fun i => (P.pt i).1) hEnd.symm)
  have hOutside : (P.pt b).2 < lowerHeight P B.next e (P.pt b).1 ∨
      lowerHeight P B.next f (P.pt b).1 < (P.pt b).2 := by
    rcases lt_or_gt_of_ne hLowNe with hBelow | hBelow
    · rcases lt_or_gt_of_ne hHighNe with hTop | hTop
      · have hk := interior_band_event_is_split B hLeft hGP hX b h.width h.contains hBelow hTop
        exact (hNotQueried (h.queried_at_wall hX he hBelow hTop.le state hStatus (Or.inl hk))).elim
      · exact Or.inr hTop
    · exact Or.inl hBelow
  exact h.continue_outside hLeft hGP hX he hf hWidth hNo hOutside

end
end ConvexLean.PolygonVisibility.MonotoneStatus
