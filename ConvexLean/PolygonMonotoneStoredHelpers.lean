import ConvexLean.PolygonMonotoneUnchangedBand

/-! Each active lower side carries its stored helper and the region traversed
since that helper was assigned. -/

namespace ConvexLean.PolygonVisibility.MonotoneStatus

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {S : PolygonSides P R}

structure StoredHelper (B : S.CyclicBoundary) (a b e f : Fin n) (state : SweepState n) (helper : Helper n) : Prop where
  stored : state.helpers.get e = some helper
  classified : helper.kind = monotoneVertexKind P B.next helper.vertex
  past : (P.pt helper.vertex).1 < (P.pt b).1
  slab : BandSlab P B a b e f
  history : HelperBandHistory P R B.next e f helper.vertex (P.pt b).1
  merge_strict : helper.kind = .merge →
    lowerHeight P B.next e (P.pt helper.vertex).1 < (P.pt helper.vertex).2 ∧
    (P.pt helper.vertex).2 < lowerHeight P B.next f (P.pt helper.vertex).1

def ActiveHelperGeometry (B : S.CyclicBoundary) (a b : Fin n) (state : SweepState n) : Prop :=
  ∀ e ∈ state.active.lines, ∃ f helper, StoredHelper B a b e f state helper

theorem StoredHelper.new {B : S.CyclicBoundary} {b c e f : Fin n} {state : SweepState n}
    (hSlab : BandSlab P B b c e f)
    (hStored : state.helpers.get e = some ⟨b,monotoneVertexKind P B.next b⟩)
    (hWall : lowerHeight P B.next e (P.pt b).1 ≤ (P.pt b).2 ∧
      (P.pt b).2 ≤ lowerHeight P B.next f (P.pt b).1)
    (hStrict : monotoneVertexKind P B.next b = .merge →
      lowerHeight P B.next e (P.pt b).1 < (P.pt b).2 ∧ (P.pt b).2 < lowerHeight P B.next f (P.pt b).1) :
    StoredHelper B b c e f state ⟨b,monotoneVertexKind P B.next b⟩ :=
  ⟨hStored,rfl,hSlab.width,hSlab,
    ⟨hSlab.width.le,fun _ hx => hSlab.lower_spans hx,hSlab.contains,⟨le_rfl,hSlab.width.le,hWall⟩⟩,hStrict⟩

theorem StoredHelper.carry {B : S.CyclicBoundary} {a b c e f : Fin n} {state nextState : SweepState n}
    {helper : Helper n} (h : StoredHelper B a b e f state helper) (hSlab : BandSlab P B b c e f)
    (hStored : nextState.helpers.get e = state.helpers.get e) : StoredHelper B b c e f nextState helper := by
  have hSpan (x : ℝ) (hx : x ∈ Set.Ico (P.pt b).1 (P.pt c).1) : spansColumn P B.next x e := by
    have hL := h.slab.lowerLeft.trans_lt (h.slab.width.trans_le hx.1)
    have hR := hx.2.trans_le hSlab.lowerRight
    have hAsc := hL.trans hR
    simpa only [spansColumn,min_eq_left hAsc.le,max_eq_right hAsc.le] using And.intro hL hR
  exact ⟨hStored.trans h.stored,h.classified,h.past.trans hSlab.width,hSlab,
    h.history.extend hSlab.width hSpan hSlab.contains,h.merge_strict⟩

theorem StoredHelper.chord {B : S.CyclicBoundary} {a b e f : Fin n} {state : SweepState n}
    {helper : Helper n} (h : StoredHelper B a b e f state helper)
    (hWall : lowerHeight P B.next e (P.pt b).1 ≤ (P.pt b).2 ∧ (P.pt b).2 ≤ lowerHeight P B.next f (P.pt b).1)
    (hEmit : helper.kind = .merge ∨
      (lowerHeight P B.next e (P.pt b).1 < (P.pt b).2 ∧ (P.pt b).2 < lowerHeight P B.next f (P.pt b).1)) :
    HelperChord P R B.next e f helper.vertex b :=
  h.history.finish h.past hWall (hEmit.imp h.merge_strict id)

theorem ActiveHelperGeometry.query {B : S.CyclicBoundary} {a b : Fin n} {state : SweepState n}
    (h : ActiveHelperGeometry B a b state) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hStatus : StatusAt P B.next (lowerActiveBefore P B.next) (P.pt b).1 state.active)
    (hKind : monotoneVertexKind P B.next b = .split ∨ monotoneVertexKind P B.next b = .merge ∨
      monotoneVertexKind P B.next b = .queryLower) :
    ∃ e f helper, queriedSide P B.next b (monotoneVertexKind P B.next b) state = some e ∧ B.next e ≠ b ∧
      StoredHelper B a b e f state helper ∧ lowerHeight P B.next e (P.pt b).1 < (P.pt b).2 ∧
      (P.pt b).2 ≤ lowerHeight P B.next f (P.pt b).1 := by
  obtain ⟨e,he,hEnd,hLow,hClear,_⟩ := query_event_has_lower_edge B hLeft hCompact hGP hX b hKind
  obtain ⟨f,helper,hStored⟩ := h e ((hStatus.2.2 e).mpr he)
  have hTop := hStored.slab.query_vertex_below_upper hGP hX hEnd hClear
  exact ⟨e,f,helper,hStored.slab.queried_at_wall hX hEnd hLow hTop state hStatus hKind,hEnd,hStored,hLow,hTop⟩

theorem ActiveHelperGeometry.retiring {B : S.CyclicBoundary} {a b : Fin n} {state : SweepState n}
    (h : ActiveHelperGeometry B a b state)
    (hStatus : StatusAt P B.next (lowerActiveBefore P B.next) (P.pt b).1 state.active)
    (hPrev : (P.pt (B.next.symm b)).1 < (P.pt b).1) :
    ∃ f helper, StoredHelper B a b (B.next.symm b) f state helper ∧
      (P.pt b).2 ≤ lowerHeight P B.next f (P.pt b).1 := by
  have hActive : lowerActiveBefore P B.next (P.pt b).1 (B.next.symm b) := by
    exact ⟨hPrev,by simp only [Equiv.apply_symm_apply,le_rfl]⟩
  obtain ⟨f,helper,hStored⟩ := h _ ((hStatus.2.2 _).mpr hActive)
  have hAt : lowerHeight P B.next (B.next.symm b) (P.pt b).1 = (P.pt b).2 := by
    simp only [lowerHeight,Equiv.apply_symm_apply,height_right hPrev.ne']
  exact ⟨f,helper,hStored,hAt ▸ hStored.slab.right_order⟩

end
end ConvexLean.PolygonVisibility.MonotoneStatus
