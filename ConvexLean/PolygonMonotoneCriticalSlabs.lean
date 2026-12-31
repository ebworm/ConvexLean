import ConvexLean.PolygonMonotoneSlabTransition

/-! Splits, merges and starts between consecutive sweep slabs. -/

namespace ConvexLean.PolygonVisibility.MonotoneStatus

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {S : PolygonSides P R}

theorem BandSlab.split_event {B : S.CyclicBoundary} {a b c e f : Fin n} (h : BandSlab P B a b e f)
    (hLeft : S.LeftNeighborhood) (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hSplit : monotoneVertexKind P B.next b = .split) (he : B.next e ≠ b)
    (hBelow : lowerHeight P B.next e (P.pt b).1 < (P.pt b).2)
    (hTop : (P.pt b).2 ≤ lowerHeight P B.next f (P.pt b).1)
    (hWidth : (P.pt b).1 < (P.pt c).1)
    (hNo : ∀ i, ¬ (P.pt i).1 ∈ Set.Ioo (P.pt b).1 (P.pt c).1) :
    (P.pt b).2 < lowerHeight P B.next f (P.pt b).1 ∧
      BandSlab P B b c e (B.next.symm b) ∧ BandSlab P B b c b f := by
  have hSigns := monotoneVertexKind_signature B hGP hX b
  simp only [hSplit] at hSigns
  obtain ⟨hp,hq,_⟩ := hSigns
  have hf : f ≠ b := by
    rintro rfl
    exact hq.not_gt (h.upperLeft.trans_lt h.width)
  let x := ((P.pt a).1 + (P.pt b).1) / 2
  have hx : x ∈ Set.Ioo (P.pt a).1 (P.pt b).1 := by
    constructor <;> dsimp [x] <;> linarith [h.width]
  have hStrict := split_strictly_below_previous_upper B hGP hX hx.2 (h.upper_spans hx) hSplit hTop
  obtain ⟨he',hf'⟩ := h.wall_columns hX he hf
  have hER := h.lowerRight.lt_of_ne (fun heq => he (hX heq.symm))
  have hFR := h.upperRight.lt_of_ne (fun heq => hf (hX heq.symm))
  have hAsc := (h.lowerLeft.trans_lt h.width).trans hER
  obtain ⟨hL,hU⟩ := split_vertex_subdivides_band B hLeft hGP hX b hSplit h.width hWidth hNo he' hf' hAsc
    hBelow hStrict h.contains
  have hpAt : lowerHeight P B.next (B.next.symm b) (P.pt b).1 = (P.pt b).2 := by
    simp only [lowerHeight,Equiv.apply_symm_apply,height_right hp.ne]
  have hbAt : lowerHeight P B.next b (P.pt b).1 = (P.pt b).2 := height_left _ _
  refine ⟨hStrict, BandSlab.after_wall hGP hX hWidth hNo (h.lowerLeft.trans h.width.le) ?_ hER hp ?_ ?_,
    BandSlab.after_wall hGP hX hWidth hNo le_rfl (h.upperLeft.trans h.width.le) hq hFR ?_ hU⟩
  · simp only [Equiv.apply_symm_apply,le_rfl]
  · rwa [hpAt]
  · simpa only [Equiv.apply_symm_apply] using hL
  · rwa [hbAt]

private theorem merge_outgoing_below_incoming {p z q : Point}
    (hp : p.1 < z.1) (hq : q.1 < z.1) (hTurn : orient p z q < 0) {x : ℝ} (hx : x < z.1) :
    height z q x < height p z x := by
  rw [orient_eq_height hp.ne'] at hTurn
  have hAtQ : q.2 < height p z q.1 := by
    by_contra! h
    exact hTurn.not_ge (mul_nonneg (sub_nonneg.mpr hp.le) (sub_nonneg.mpr h))
  have hLine (t : ℝ) : height p z t = z.2 + slope p z * (t-z.1) := by
    have he := height_right hp.ne'
    unfold height at he ⊢
    linear_combination he
  have hY : q.2 = z.2 + slope z q * (q.1-z.1) := (height_right hq.ne).symm
  rw [hLine,hY] at hAtQ
  have hSlope : slope p z < slope z q :=
    (mul_lt_mul_right_of_neg (sub_neg.mpr hq)).mp (by linarith)
  rw [hLine,height]
  linarith only [mul_lt_mul_of_neg_right hSlope (sub_neg.mpr hx)]

theorem BandSlab.retiring_at_merge {B : S.CyclicBoundary} {a b f : Fin n}
    (h : BandSlab P B a b (B.next.symm b) f) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) (hMerge : monotoneVertexKind P B.next b = .merge) :
    f ≠ b ∧ (P.pt b).2 < lowerHeight P B.next f (P.pt b).1 := by
  have hSigns := monotoneVertexKind_signature B hGP hX b
  simp only [hMerge] at hSigns
  obtain ⟨hp,hq,hTurn⟩ := hSigns
  let x := ((P.pt a).1+(P.pt b).1)/2
  have hx : x ∈ Set.Ioo (P.pt a).1 (P.pt b).1 := by
    constructor <;> dsimp [x] <;> linarith [h.width]
  have hNe : f ≠ b := by
    rintro rfl
    have hOrder := h.order x hx
    simp only [lowerHeight,Equiv.apply_symm_apply] at hOrder
    exact hOrder.not_gt (merge_outgoing_below_incoming hp hq hTurn hx.2)
  have hAt : lowerHeight P B.next (B.next.symm b) (P.pt b).1 = (P.pt b).2 := by
    simp only [lowerHeight,Equiv.apply_symm_apply,height_right hp.ne']
  have hTop : (P.pt b).2 ≤ lowerHeight P B.next f (P.pt b).1 := hAt ▸ h.right_order
  refine ⟨hNe,hTop.lt_of_ne (fun hEq => ?_)⟩
  rcases side_height_eq_vertex_only_at_endpoint B hGP hX hEq.symm with he | he
  · exact hNe he.symm
  · exact (h.upperLeft.trans_lt h.width).ne (congrArg (fun u => (P.pt u).1) he.symm)

theorem BandSlab.merge_event {B : S.CyclicBoundary} {a b c e f : Fin n} (hLow : BandSlab P B a b e b)
    (hUp : BandSlab P B a b (B.next.symm b) f)
    (hLeft : S.LeftNeighborhood) (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hMerge : monotoneVertexKind P B.next b = .merge) (he : B.next e ≠ b)
    (hBelow : lowerHeight P B.next e (P.pt b).1 < (P.pt b).2)
    (hWidth : (P.pt b).1 < (P.pt c).1)
    (hNo : ∀ i, ¬ (P.pt i).1 ∈ Set.Ioo (P.pt b).1 (P.pt c).1) :
    (P.pt b).2 < lowerHeight P B.next f (P.pt b).1 ∧ BandSlab P B b c e f := by
  obtain ⟨hf,hTop⟩ := hUp.retiring_at_merge hGP hX hMerge
  have hEL := hLow.lowerLeft.trans_lt hLow.width
  have hFL := hUp.upperLeft.trans_lt hUp.width
  have hER := hLow.lowerRight.lt_of_ne (fun hEq => he (hX hEq.symm))
  have hFR := hUp.upperRight.lt_of_ne (fun hEq => hf (hX hEq.symm))
  have hAsc := hEL.trans hER
  have hDesc := hFL.trans hFR
  have he' : spansColumn P B.next (P.pt b).1 e := by
    simpa only [spansColumn,min_eq_left hAsc.le,max_eq_right hAsc.le] using And.intro hEL hER
  have hf' : spansColumn P B.next (P.pt b).1 f := by
    simpa only [spansColumn,min_eq_right hDesc.le,max_eq_left hDesc.le] using And.intro hFL hFR
  have hInside := merge_vertex_joins_bands B hLeft hGP hX b hMerge hLow.width hWidth hNo he' hf' hAsc hBelow hTop
    hLow.contains (by simpa only [Equiv.apply_symm_apply] using hUp.contains)
  exact ⟨hTop,BandSlab.after_wall hGP hX hWidth hNo hEL.le hFL.le hER hFR (hBelow.trans hTop) hInside⟩

theorem BandSlab.start_event (B : S.CyclicBoundary) (hLeft : S.LeftNeighborhood)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    {b c : Fin n} (hStart : monotoneVertexKind P B.next b = .start) (hWidth : (P.pt b).1 < (P.pt c).1)
    (hNo : ∀ i, ¬ (P.pt i).1 ∈ Set.Ioo (P.pt b).1 (P.pt c).1) : BandSlab P B b c b (B.next.symm b) := by
  have hSigns := monotoneVertexKind_signature B hGP hX b
  simp only [hStart] at hSigns
  obtain ⟨hp,hq,hTurn⟩ := hSigns
  have hBefore (u : Fin n) (hu : (P.pt b).1 < (P.pt u).1) : (P.pt c).1 ≤ (P.pt u).1 :=
    le_of_not_gt (fun he => hNo u ⟨hu,he⟩)
  refine ⟨hWidth,le_rfl,?_,hBefore _ hq,hBefore _ hp,?_,?_⟩
  · simp only [Equiv.apply_symm_apply,le_rfl]
  · intro x hx
    simpa only [lowerHeight,Equiv.apply_symm_apply] using start_outgoing_below_incoming hp hq hTurn hx.1
  · simpa only [Equiv.apply_symm_apply] using start_vertex_opens_band B hLeft hGP hX b hStart hWidth hNo

end
end ConvexLean.PolygonVisibility.MonotoneStatus
