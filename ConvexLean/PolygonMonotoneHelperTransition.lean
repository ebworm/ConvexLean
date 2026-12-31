import ConvexLean.PolygonMonotoneStoredHelpers

/-! Certified helper geometry across an actual sweep update. -/

namespace ConvexLean.PolygonVisibility.MonotoneStatus

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {S : PolygonSides P R}

theorem queriedSide_some_kind (P : Input n) (next : Equiv.Perm (Fin n)) (v : Fin n) (kind : MonotoneVertexKind)
    (state : SweepState n) {e : Fin n} (h : queriedSide P next v kind state = some e) :
    kind = .split ∨ kind = .merge ∨ kind = .queryLower := by
  cases kind <;> simp [queriedSide] at h ⊢

theorem ActiveHelperGeometry.query_transition {B : S.CyclicBoundary} {a b c e f : Fin n} {state : SweepState n}
    (h : ActiveHelperGeometry B a b state)
    (hLeft : S.LeftNeighborhood) (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hStatus : StatusAt P B.next (lowerActiveBefore P B.next) (P.pt b).1 state.active)
    (hWidth : (P.pt b).1 < (P.pt c).1)
    (hNo : ∀ i, ¬ (P.pt i).1 ∈ Set.Ioo (P.pt b).1 (P.pt c).1)
    (hSlab : BandSlab P B a b e f) (he : B.next e ≠ b)
    (hLow : lowerHeight P B.next e (P.pt b).1 < (P.pt b).2)
    (hTop : (P.pt b).2 ≤ lowerHeight P B.next f (P.pt b).1)
    (hQuery : queriedSide P B.next b (monotoneVertexKind P B.next b) state = some e) :
    ∃ g, StoredHelper B b c e g (sweepVertex P B.next b (monotoneVertexKind P B.next b) state).out
      ⟨b,monotoneVertexKind P B.next b⟩ := by
  have hStored : (sweepVertex P B.next b (monotoneVertexKind P B.next b) state).out.helpers.get e =
      some ⟨b,monotoneVertexKind P B.next b⟩ := by rw [sweepVertex_helpers,ite_eq_left (Or.inr hQuery)]
  rcases queriedSide_some_kind P B.next b _ state hQuery with hs | hm | hq
  · have hBand := (hSlab.split_event hLeft hGP hX hs he hLow hTop hWidth hNo).2.1
    have hSigns := monotoneVertexKind_signature B hGP hX b
    rw [hs] at hSigns
    have hAt : lowerHeight P B.next (B.next.symm b) (P.pt b).1 = (P.pt b).2 := by
      simp only [lowerHeight,Equiv.apply_symm_apply,height_right hSigns.1.ne]
    exact ⟨_,StoredHelper.new hBand hStored ⟨hLow.le,hAt.ge⟩ (by simp [hs])⟩
  · have hEnd := hSlab.query_upper_ends_of_not_split hLeft hGP hX hLow hTop (by simp [hm])
    subst f
    have hSigns := monotoneVertexKind_signature B hGP hX b
    rw [hm] at hSigns
    obtain ⟨g,_,hUp,_⟩ := h.retiring hStatus hSigns.1
    obtain ⟨hHigh,hBand⟩ := hSlab.merge_event hUp.slab hLeft hGP hX hm he hLow hWidth hNo
    exact ⟨g,StoredHelper.new hBand hStored ⟨hLow.le,hHigh.le⟩ (fun _ => ⟨hLow,hHigh⟩)⟩
  · have hEnd := hSlab.query_upper_ends_of_not_split hLeft hGP hX hLow hTop (by simp [hq])
    have hSigns := monotoneVertexKind_signature B hGP hX b
    rw [hq] at hSigns
    have hBand := hSlab.continue_upper hLeft hGP hX he hEnd hSigns.2 hWidth hNo
    have hAt : lowerHeight P B.next (B.next.symm b) (P.pt b).1 = (P.pt b).2 := by
      simp only [lowerHeight,Equiv.apply_symm_apply,height_right hSigns.2.ne]
    exact ⟨_,StoredHelper.new hBand hStored ⟨hLow.le,hAt.ge⟩ (by simp [hq])⟩

theorem ActiveHelperGeometry.insertion_transition {B : S.CyclicBoundary} {a b c : Fin n} {state : SweepState n}
    (h : ActiveHelperGeometry B a b state) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hStatus : StatusAt P B.next (lowerActiveBefore P B.next) (P.pt b).1 state.active)
    (hWidth : (P.pt b).1 < (P.pt c).1)
    (hNo : ∀ i, ¬ (P.pt i).1 ∈ Set.Ioo (P.pt b).1 (P.pt c).1)
    (hInsert : (P.pt b).1 < (P.pt (B.next b)).1) :
    ∃ f, StoredHelper B b c b f (sweepVertex P B.next b (monotoneVertexKind P B.next b) state).out
      ⟨b,monotoneVertexKind P B.next b⟩ := by
  have hStored : (sweepVertex P B.next b (monotoneVertexKind P B.next b) state).out.helpers.get b =
      some ⟨b,monotoneVertexKind P B.next b⟩ := by rw [sweepVertex_helpers,ite_eq_left (Or.inl ⟨rfl,hInsert⟩)]
  have hAt : lowerHeight P B.next b (P.pt b).1 = (P.pt b).2 := height_left _ _
  cases hk : monotoneVertexKind P B.next b with
  | start =>
    have hBand := BandSlab.start_event B hLeft hGP hX hk hWidth hNo
    have hSigns := monotoneVertexKind_signature B hGP hX b
    rw [hk] at hSigns
    have hp : lowerHeight P B.next (B.next.symm b) (P.pt b).1 = (P.pt b).2 := by
      simp only [lowerHeight,Equiv.apply_symm_apply,height_right hSigns.1.ne]
    exact ⟨_,by simpa only [hk] using StoredHelper.new hBand hStored ⟨hAt.le,hp.ge⟩ (by simp [hk])⟩
  | split =>
    obtain ⟨e,f,_,_,he,hOld,hLow,hTop⟩ := h.query hLeft hCompact hGP hX hStatus (Or.inl hk)
    obtain ⟨hStrict,_,hBand⟩ := hOld.slab.split_event hLeft hGP hX hk he hLow hTop hWidth hNo
    exact ⟨f,by simpa only [hk] using StoredHelper.new hBand hStored ⟨hAt.le,hStrict.le⟩ (by simp [hk])⟩
  | replaceLower =>
    have hSigns := monotoneVertexKind_signature B hGP hX b
    rw [hk] at hSigns
    obtain ⟨f,_,hOld,hTop⟩ := h.retiring hStatus hSigns.1
    have hf : f ≠ b := by
      intro he
      exact hInsert.not_gt (by simpa only [he] using hOld.slab.upperLeft.trans_lt hOld.slab.width)
    have hBand := hOld.slab.continue_lower hLeft hGP hX (B.next.apply_symm_apply b) hf hInsert hWidth hNo
    exact ⟨f,by simpa only [hk] using StoredHelper.new hBand hStored ⟨hAt.le,hTop⟩ (by simp [hk])⟩
  | finish | merge | queryLower =>
    have hSigns := monotoneVertexKind_signature B hGP hX b
    rw [hk] at hSigns
    first | exact (hInsert.not_gt hSigns.2.1).elim | exact (hInsert.not_gt hSigns.1).elim

theorem ActiveHelperGeometry.advance {B : S.CyclicBoundary} {a b c : Fin n} {state : SweepState n}
    (h : ActiveHelperGeometry B a b state) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hStatus : StatusAt P B.next (lowerActiveBefore P B.next) (P.pt b).1 state.active)
    (hWidth : (P.pt b).1 < (P.pt c).1)
    (hNo : ∀ i, ¬ (P.pt i).1 ∈ Set.Ioo (P.pt b).1 (P.pt c).1) :
    ActiveHelperGeometry B b c (sweepVertex P B.next b (monotoneVertexKind P B.next b) state).out := by
  let kind := monotoneVertexKind P B.next b
  let result := (sweepVertex P B.next b kind state).out
  have hAfter := (sweepVertex_status B hGP hX b kind state hStatus).1
  intro e he
  have heAfter := (hAfter.2.2 e).mp he
  rcases (lowerActive_cross_vertex P B.next hX b e).mp heAfter with ⟨rfl,hInsert⟩ | ⟨hBefore,hEnd⟩
  · obtain ⟨f,hHelper⟩ := h.insertion_transition hLeft hCompact hGP hX hStatus hWidth hNo hInsert
    exact ⟨f,_,hHelper⟩
  · have hNe : e ≠ b := fun he => hBefore.1.ne (congrArg (fun u => (P.pt u).1) he)
    by_cases hQuery : queriedSide P B.next b kind state = some e
    · obtain ⟨u,f,_,hQ,hU,hStored,hLow,hTop⟩ := h.query hLeft hCompact hGP hX hStatus
        (queriedSide_some_kind P B.next b kind state hQuery)
      have hEq : u = e := Option.some.inj (hQ.symm.trans hQuery)
      subst u
      obtain ⟨g,hNew⟩ := h.query_transition hLeft hGP hX hStatus hWidth hNo hStored.slab hU hLow hTop hQuery
      exact ⟨g,_,hNew⟩
    · obtain ⟨f,helper,hStored⟩ := h e ((hStatus.2.2 e).mpr hBefore)
      have hBand := hStored.slab.unchanged_of_not_queried hLeft hGP hX hEnd hWidth hNo state hStatus hQuery
      refine ⟨f,helper,hStored.carry hBand ?_⟩
      change result.helpers.get e = state.helpers.get e
      simp [result,sweepVertex_helpers,hNe,hQuery]

end
end ConvexLean.PolygonVisibility.MonotoneStatus
