import ConvexLean.PolygonMonotoneBandContinuation
import ConvexLean.PolygonMonotoneBandEndpoints

/-! A consecutive lower and upper side pair advances through the next
vertical slab with at most one boundary side replaced. -/

namespace ConvexLean.PolygonVisibility.MonotoneStatus

open scoped Topology
noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {S : PolygonSides P R}

structure BandSlab (P : Input n) (B : S.CyclicBoundary) (a b e f : Fin n) : Prop where
  width : (P.pt a).1 < (P.pt b).1
  lowerLeft : (P.pt e).1 ≤ (P.pt a).1
  upperLeft : (P.pt (B.next f)).1 ≤ (P.pt a).1
  lowerRight : (P.pt b).1 ≤ (P.pt (B.next e)).1
  upperRight : (P.pt b).1 ≤ (P.pt f).1
  order : ∀ x ∈ Set.Ioo (P.pt a).1 (P.pt b).1, lowerHeight P B.next e x < lowerHeight P B.next f x
  contains : helperBand (P.pt a).1 (P.pt b).1 (P.pt e) (P.pt (B.next e)) (P.pt f) (P.pt (B.next f)) ⊆ R

theorem BandSlab.leftmost (B : S.CyclicBoundary) (hLeft : S.LeftNeighborhood)
    (hX : Function.Injective fun i => (P.pt i).1) {a b : Fin n}
    (hMin : ∀ u ≠ a, (P.pt a).1 < (P.pt u).1)
    (hNotSplit : monotoneVertexKind P B.next a ≠ .split) (hWidth : (P.pt a).1 < (P.pt b).1)
    (hNo : ∀ i, ¬ (P.pt i).1 ∈ Set.Ioo (P.pt a).1 (P.pt b).1) :
    BandSlab P B a b a (B.next.symm a) := by
  have hp := hMin (B.next.symm a) (S.distinctEndpoints _ (B.incoming a))
  have hq := hMin (B.next a) (S.distinctEndpoints _ (B.outgoing a)).symm
  have hBeyond (u : Fin n) (hu : (P.pt a).1 < (P.pt u).1) : (P.pt b).1 ≤ (P.pt u).1 :=
    le_of_not_gt fun h => hNo u ⟨hu,h⟩
  have hTurn : 0 < orient (P.pt (B.next.symm a)) (P.pt a) (P.pt (B.next a)) := by
    by_contra h
    apply hNotSplit
    simp [monotoneVertexKind,hp,hq,h]
  refine ⟨hWidth,le_rfl,?_,hBeyond _ hq,hBeyond _ hp,?_,?_⟩
  · simp only [Equiv.apply_symm_apply,le_rfl]
  · intro x hx
    simpa only [lowerHeight,Equiv.apply_symm_apply] using start_outgoing_below_incoming hp hq hTurn hx.1
  · simpa only [Equiv.apply_symm_apply] using leftmost_start_band B hLeft hX a hMin hNotSplit hWidth hNo

theorem BandSlab.right_order {B : S.CyclicBoundary} {a b e f : Fin n} (h : BandSlab P B a b e f) :
    lowerHeight P B.next e (P.pt b).1 ≤ lowerHeight P B.next f (P.pt b).1 := by
  by_contra! hContra
  let O : Set ℝ := {x | lowerHeight P B.next f x < lowerHeight P B.next e x}
  have hCont (u : Fin n) : Continuous (lowerHeight P B.next u) := by unfold lowerHeight height; fun_prop
  have hOpen : IsOpen O := isOpen_lt (hCont f) (hCont e)
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hContra)
  let t := max ((P.pt b).1-r) (P.pt a).1
  have ht : t < (P.pt b).1 := max_lt (by linarith) h.width
  let x := (t+(P.pt b).1)/2
  have hTx : t < x := by dsimp [x]; linarith
  have hx : x < (P.pt b).1 := by dsimp [x]; linarith
  have hNear : x ∈ Metric.ball (P.pt b).1 r := by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr hx)]
    have hDist := (le_max_left ((P.pt b).1-r) (P.pt a).1).trans_lt hTx
    linarith
  exact (h.order x ⟨(le_max_right _ _).trans_lt hTx,hx⟩).not_gt (hBall hNear)

private theorem col_between_limits (B : S.CyclicBoundary) {a b e f : Fin n} (h : BandSlab P B a b e f)
    (he : B.next e ≠ b) (hf : f ≠ b) (hX : Function.Injective fun i => (P.pt i).1) :
    spansColumn P B.next (P.pt b).1 e ∧ spansColumn P B.next (P.pt b).1 f := by
  have hE : (P.pt b).1 < (P.pt (B.next e)).1 := h.lowerRight.lt_of_ne fun h => he (hX h.symm)
  have hF : (P.pt b).1 < (P.pt f).1 := h.upperRight.lt_of_ne fun h => hf (hX h.symm)
  exact ⟨⟨(min_le_left _ _).trans_lt (h.lowerLeft.trans_lt h.width),hE.trans_le (le_max_right _ _)⟩,
    ⟨(min_le_right _ _).trans_lt (h.upperLeft.trans_lt h.width),hF.trans_le (le_max_left _ _)⟩⟩

theorem slab_of_sample (B : S.CyclicBoundary) (hLeft : S.LeftNeighborhood)
    (hX : Function.Injective fun i => (P.pt i).1) {a b e f : Fin n}
    (hWidth : (P.pt a).1 < (P.pt b).1)
    (hNo : ∀ i, ¬ (P.pt i).1 ∈ Set.Ioo (P.pt a).1 (P.pt b).1)
    (hE : (P.pt e).1 < (P.pt (B.next e)).1) (hF : (P.pt (B.next f)).1 < (P.pt f).1)
    {x : ℝ} (hx : x ∈ Set.Ioo (P.pt a).1 (P.pt b).1)
    (he : spansColumn P B.next x e) (hf : spansColumn P B.next x f)
    (hOrder : lowerHeight P B.next e x < lowerHeight P B.next f x)
    (hConsecutive : ∀ u, spansColumn P B.next x u →
      ¬ (lowerHeight P B.next e x < lowerHeight P B.next u x ∧
        lowerHeight P B.next u x < lowerHeight P B.next f x)) : BandSlab P B a b e f := by
  have hBefore (i : Fin n) (h : (P.pt i).1 < x) : (P.pt i).1 ≤ (P.pt a).1 :=
    le_of_not_gt fun h' => hNo i ⟨h',h.trans hx.2⟩
  have hAfter (i : Fin n) (h : x < (P.pt i).1) : (P.pt b).1 ≤ (P.pt i).1 :=
    le_of_not_gt fun h' => hNo i ⟨hx.1.trans h,h'⟩
  have he' := he
  have hf' := hf
  simp only [spansColumn,min_eq_left hE.le,max_eq_right hE.le] at he'
  simp only [spansColumn,min_eq_right hF.le,max_eq_left hF.le] at hf'
  exact ⟨hWidth,hBefore _ he'.1,hBefore _ hf'.1,hAfter _ he'.2,hAfter _ hf'.2,
    fun _ hy => side_order_fixed B hX hNo hx hy he hf hOrder,
    helperBand_of_consecutive_sides B hLeft hX hx hNo hE he hf hOrder hConsecutive⟩

private theorem incident_forward_unique (B : S.CyclicBoundary) {v u : Fin n} {x : ℝ}
    (hx : (P.pt v).1 < x) (hPrev : (P.pt (B.next.symm v)).1 < (P.pt v).1)
    (hu : spansColumn P B.next x u) (h : u = v ∨ B.next u = v) : u = v := by
  rcases h with h | h
  · exact h
  · have hu' : u = B.next.symm v := B.next.injective (h.trans (B.next.apply_symm_apply v).symm)
    rw [spansColumn,h,hu',max_eq_right hPrev.le] at hu
    exact (hx.not_gt hu.2).elim

private theorem incident_backward_unique (B : S.CyclicBoundary) {v u : Fin n} {x : ℝ}
    (hx : (P.pt v).1 < x) (hNext : (P.pt (B.next v)).1 < (P.pt v).1)
    (hu : spansColumn P B.next x u) (h : u = v ∨ B.next u = v) : u = B.next.symm v := by
  rcases h with h | h
  · subst u
    rw [spansColumn,max_eq_left hNext.le] at hu
    exact (hx.not_gt hu.2).elim
  · exact B.next.injective (h.trans (B.next.apply_symm_apply v).symm)

theorem BandSlab.continue_unrelated {B : S.CyclicBoundary} {a b c e f : Fin n} (h : BandSlab P B a b e f)
    (hLeft : S.LeftNeighborhood) (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hNoSplit : monotoneVertexKind P B.next b ≠ .split) (he : B.next e ≠ b) (hf : f ≠ b)
    (hWidth : (P.pt b).1 < (P.pt c).1) (hNo : ∀ i, ¬ (P.pt i).1 ∈ Set.Ioo (P.pt b).1 (P.pt c).1) :
    BandSlab P B b c e f := by
  obtain ⟨he',hf'⟩ := col_between_limits B h he hf hX
  have hE := h.lowerLeft.trans_lt (h.width.trans_le h.lowerRight)
  have hF := h.upperLeft.trans_lt (h.width.trans_le h.upperRight)
  have hNe : e ≠ f := fun he => (hE.not_gt (he ▸ hF))
  have hOrder := lt_of_le_of_ne h.right_order (height_neq_at_open_side B hGP hX hNe he' ⟨hf'.1.le,hf'.2.le⟩)
  let x := ((P.pt b).1+(P.pt c).1)/2
  have hx : x ∈ Set.Ioo (P.pt b).1 (P.pt c).1 := ⟨by dsimp [x]; linarith,by dsimp [x]; linarith⟩
  obtain ⟨hs,hf',ho,hc⟩ := consecutive_after_unrelated_event B hLeft hGP hX b hNoSplit h.width hNo he' hf' hOrder h.contains hx
  exact slab_of_sample B hLeft hX hWidth hNo hE hF hx hs hf' ho hc

theorem BandSlab.continue_lower {B : S.CyclicBoundary} {a b c e f : Fin n} (h : BandSlab P B a b e f)
    (hLeft : S.LeftNeighborhood) (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (he : B.next e = b) (hf : f ≠ b) (hNew : (P.pt b).1 < (P.pt (B.next b)).1)
    (hWidth : (P.pt b).1 < (P.pt c).1) (hNo : ∀ i, ¬ (P.pt i).1 ∈ Set.Ioo (P.pt b).1 (P.pt c).1) :
    BandSlab P B b c b f := by
  have hPrev : e = B.next.symm b := B.next.injective (he.trans (B.next.apply_symm_apply b).symm)
  have hEL := h.lowerLeft.trans_lt h.width
  have hFL := h.upperLeft.trans_lt h.width
  have hFR : (P.pt b).1 < (P.pt f).1 := h.upperRight.lt_of_ne fun h => hf (hX h.symm)
  have hNotSplit : monotoneVertexKind P B.next b ≠ .split := by
    have hp : (P.pt (B.next.symm b)).1 < (P.pt b).1 := hPrev ▸ hEL
    simp [monotoneVertexKind,hp.not_gt,hNew.not_gt]
  have hfOpen : spansColumn P B.next (P.pt b).1 f := by
    rw [spansColumn,min_eq_right (hFL.trans hFR).le,max_eq_left (hFL.trans hFR).le]
    exact ⟨hFL,hFR⟩
  have heOld : lowerHeight P B.next e (P.pt b).1 = (P.pt b).2 := by
    have hNe : (P.pt b).1 ≠ (P.pt e).1 := hEL.ne.symm
    simp only [lowerHeight,he,height_right hNe]
  have heNew : lowerHeight P B.next b (P.pt b).1 = (P.pt b).2 := height_left _ _
  have hNe := height_neq_at_open_side B hGP hX hf hfOpen
    ⟨min_le_left _ _,le_max_left _ _⟩
  have ho : lowerHeight P B.next b (P.pt b).1 < lowerHeight P B.next f (P.pt b).1 :=
    lt_of_le_of_ne (by rw [heNew,← heOld]; exact h.right_order) hNe.symm
  let x := ((P.pt b).1+(P.pt c).1)/2
  have hx : x ∈ Set.Ioo (P.pt b).1 (P.pt c).1 := ⟨by dsimp [x]; linarith,by dsimp [x]; linarith⟩
  have heSpan := spans_after_event P B.next b hNo hx (min_le_left _ _) (hNew.trans_le (le_max_right _ _))
  have hfSpan := spans_after_event P B.next b hNo hx hfOpen.1.le hfOpen.2
  obtain ⟨hOrd,hConsecutive⟩ := consecutive_after_event B hLeft hGP hX b hNotSplit h.width hNo h.contains
    (heOld.trans heNew.symm) rfl ho hx heSpan hfSpan (fun u hu =>
      ⟨endpoint_height_owner B hGP hX b hNo hx heSpan hu (incident_forward_unique B hx.1 (hPrev ▸ hEL) hu),
        endpoint_height_owner_of_open B hGP hX b hNo hx hfOpen hu⟩)
  exact slab_of_sample B hLeft hX hWidth hNo hNew (hFL.trans hFR) hx heSpan hfSpan hOrd hConsecutive

theorem BandSlab.continue_upper {B : S.CyclicBoundary} {a b c e f : Fin n} (h : BandSlab P B a b e f)
    (hLeft : S.LeftNeighborhood) (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (he : B.next e ≠ b) (hf : f = b) (hNew : (P.pt b).1 < (P.pt (B.next.symm b)).1)
    (hWidth : (P.pt b).1 < (P.pt c).1) (hNo : ∀ i, ¬ (P.pt i).1 ∈ Set.Ioo (P.pt b).1 (P.pt c).1) :
    BandSlab P B b c e (B.next.symm b) := by
  subst f
  have hEL := h.lowerLeft.trans_lt h.width
  have hER : (P.pt b).1 < (P.pt (B.next e)).1 := h.lowerRight.lt_of_ne fun h => he (hX h.symm)
  have hFL := h.upperLeft.trans_lt h.width
  have hNotSplit : monotoneVertexKind P B.next b ≠ .split := by
    simp [monotoneVertexKind,hNew,hFL.not_gt]
  have heOpen : spansColumn P B.next (P.pt b).1 e := by
    rw [spansColumn,min_eq_left (hEL.trans hER).le,max_eq_right (hEL.trans hER).le]
    exact ⟨hEL,hER⟩
  have hfOld : lowerHeight P B.next b (P.pt b).1 = (P.pt b).2 := height_left _ _
  have hfNew : lowerHeight P B.next (B.next.symm b) (P.pt b).1 = (P.pt b).2 := by
    simp only [lowerHeight,Equiv.apply_symm_apply,height_right hNew.ne]
  have hFL' : (P.pt (B.next (B.next.symm b))).1 = (P.pt b).1 := congrArg (fun i => (P.pt i).1) (B.next.apply_symm_apply b)
  have hFLo : min (P.pt (B.next.symm b)).1 (P.pt (B.next (B.next.symm b))).1 ≤ (P.pt b).1 :=
    hFL' ▸ min_le_right _ _
  have hFHi : (P.pt b).1 < max (P.pt (B.next.symm b)).1 (P.pt (B.next (B.next.symm b))).1 :=
    hNew.trans_le (le_max_left _ _)
  have hNe : e ≠ B.next.symm b := fun h => he ((congrArg B.next h).trans (B.next.apply_symm_apply b))
  have ho : lowerHeight P B.next e (P.pt b).1 < lowerHeight P B.next (B.next.symm b) (P.pt b).1 :=
    lt_of_le_of_ne (by rw [hfNew,← hfOld]; exact h.right_order)
      (height_neq_at_open_side B hGP hX hNe heOpen ⟨hFLo,hFHi.le⟩)
  let x := ((P.pt b).1+(P.pt c).1)/2
  have hx : x ∈ Set.Ioo (P.pt b).1 (P.pt c).1 := ⟨by dsimp [x]; linarith,by dsimp [x]; linarith⟩
  have heSpan := spans_after_event P B.next b hNo hx heOpen.1.le heOpen.2
  have hfSpan := spans_after_event P B.next b hNo hx hFLo hFHi
  obtain ⟨hOrd,hConsecutive⟩ := consecutive_after_event B hLeft hGP hX b hNotSplit h.width hNo h.contains rfl
    (hfOld.trans hfNew.symm) ho hx heSpan hfSpan (fun u hu =>
      ⟨endpoint_height_owner_of_open B hGP hX b hNo hx heOpen hu,
        endpoint_height_owner B hGP hX b hNo hx hfSpan hu (incident_backward_unique B hx.1 hFL hu)⟩)
  exact slab_of_sample B hLeft hX hWidth hNo (hEL.trans hER) (hFL'.trans_lt hNew) hx heSpan hfSpan hOrd hConsecutive

private theorem finish_of_two_left (B : S.CyclicBoundary) (v : Fin n)
    (hPrev : (P.pt (B.next.symm v)).1 < (P.pt v).1) (hNext : (P.pt (B.next v)).1 < (P.pt v).1)
    (hNotMerge : monotoneVertexKind P B.next v ≠ .merge) : monotoneVertexKind P B.next v = .finish := by
  have hTurn : 0 < orient (P.pt (B.next.symm v)) (P.pt v) (P.pt (B.next v)) := by
    by_contra h
    exact hNotMerge (by simp [monotoneVertexKind,hPrev.not_gt,hNext,h])
  simp [monotoneVertexKind,hPrev.not_gt,hNext,hTurn]

theorem BandSlab.event_cases {B : S.CyclicBoundary} {a b e f : Fin n} (h : BandSlab P B a b e f)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hNotMerge : monotoneVertexKind P B.next b ≠ .merge) :
    (B.next e = b ∧ f = b) ∨
      (B.next e = b ∧ f ≠ b ∧ (P.pt b).1 < (P.pt (B.next b)).1) ∨
      (B.next e ≠ b ∧ f = b ∧ (P.pt b).1 < (P.pt (B.next.symm b)).1) ∨
      (B.next e ≠ b ∧ f ≠ b) := by
  by_cases he : B.next e = b
  · by_cases hf : f = b
    · exact Or.inl ⟨he,hf⟩
    · by_cases hNext : (P.pt b).1 < (P.pt (B.next b)).1
      · exact Or.inr (Or.inl ⟨he,hf,hNext⟩)
      · have hN : (P.pt (B.next b)).1 < (P.pt b).1 := lt_of_le_of_ne (le_of_not_gt hNext)
          fun h => S.distinctEndpoints _ (B.outgoing b) (hX h.symm)
        have hPrev : e = B.next.symm b := B.next.injective (he.trans (B.next.apply_symm_apply b).symm)
        have hp : (P.pt (B.next.symm b)).1 < (P.pt b).1 := hPrev ▸ h.lowerLeft.trans_lt h.width
        have hk := finish_of_two_left B b hp hN hNotMerge
        have hOrder := h.right_order
        have hAt : lowerHeight P B.next e (P.pt b).1 = (P.pt b).2 := by
          simp only [lowerHeight,he,height_right (h.lowerLeft.trans_lt h.width).ne.symm]
        rw [hAt] at hOrder
        exact Or.inl ⟨he,lower_finish_matches_upper B hGP hX b hk h.width
          (h.upperLeft.trans_lt h.width) hOrder (by simpa [hPrev,he] using h.contains)⟩
  · by_cases hf : f = b
    · by_cases hPrev : (P.pt b).1 < (P.pt (B.next.symm b)).1
      · exact Or.inr (Or.inr (Or.inl ⟨he,hf,hPrev⟩))
      · have hp : (P.pt (B.next.symm b)).1 < (P.pt b).1 := lt_of_le_of_ne (le_of_not_gt hPrev)
          fun h => S.distinctEndpoints _ (B.incoming b) (hX h)
        have hq : (P.pt (B.next f)).1 < (P.pt b).1 := h.upperLeft.trans_lt h.width
        rw [hf] at hq
        have hk := finish_of_two_left B b hp hq hNotMerge
        have hOrder := h.right_order
        have hAt : lowerHeight P B.next f (P.pt b).1 = (P.pt b).2 := by rw [hf]; exact height_left _ _
        rw [hAt] at hOrder
        exact Or.inl ⟨upper_finish_matches_lower B hGP hX b hk h.width
          (h.lowerLeft.trans_lt h.width) hOrder (hf ▸ h.contains),hf⟩
    · exact Or.inr (Or.inr (Or.inr ⟨he,hf⟩))

end

end ConvexLean.PolygonVisibility.MonotoneStatus
