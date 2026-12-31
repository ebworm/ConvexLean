import ConvexLean.PolygonMonotoneSlabOrder

/-! A new boundary vertex strictly inside the last slab can only split that region. -/

namespace ConvexLean.PolygonVisibility.MonotoneStatus

open scoped Topology
noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {S : PolygonSides P R}

theorem helperBand_interior (hBand : helperBand lo hi a b c d ⊆ R) {z : Point}
    (hLo : lo < z.1) (hHi : z.1 < hi) (hBelow : height a b z.1 < z.2) (hAbove : z.2 < height c d z.1) :
    z ∈ interior R := by
  let U : Set Point := {w | lo < w.1 ∧ w.1 < hi ∧ height a b w.1 < w.2 ∧ w.2 < height c d w.1}
  have hCont (p q : Point) : Continuous (fun w : Point => height p q w.1) := by unfold height; fun_prop
  have hOpen : IsOpen U := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt (hCont a b) continuous_snd).inter (isOpen_lt continuous_snd (hCont c d))))
  apply interior_maximal _ hOpen (show z ∈ U from ⟨hLo,hHi,hBelow,hAbove⟩)
  rintro w ⟨hl,hh,hb,ha⟩
  exact hBand ⟨hl.le,hh.le,hb.le,ha.le⟩

theorem previous_band_excludes_lower_edge (B : S.CyclicBoundary) {lo hi : ℝ} {a b c d : Point} (hWidth : lo < hi)
    (hBand : helperBand lo hi a b c d ⊆ R) {e : Fin n} (he : lowerActiveBefore P B.next hi e) :
    ¬ (height a b hi < lowerHeight P B.next e hi ∧ lowerHeight P B.next e hi < height c d hi) := by
  intro hBetween
  let f (x : ℝ) := lowerHeight P B.next e x
  let U : Set ℝ := {x | height a b x < f x ∧ f x < height c d x}
  have hCont (a b : Point) : Continuous (height a b) := by unfold height; fun_prop
  have hf : Continuous f := hCont (P.pt e) (P.pt (B.next e))
  have hOpen : IsOpen U := (isOpen_lt (hCont a b) hf).inter (isOpen_lt hf (hCont c d))
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hBetween)
  let δ := min ε (min (hi-lo) (hi-(P.pt e).1))/2
  have hδ : 0 < δ := by
    have hMin := lt_min hε (lt_min (sub_pos.mpr hWidth) (sub_pos.mpr he.1))
    dsimp [δ]; linarith
  have hδε : δ < ε := by dsimp [δ]; linarith [min_le_left ε (min (hi-lo) (hi-(P.pt e).1))]
  have hδLo : δ < hi-lo := by
    have hLe := (min_le_right ε (min (hi-lo) (hi-(P.pt e).1))).trans (min_le_left (hi-lo) (hi-(P.pt e).1))
    dsimp [δ]; linarith
  have hδE : δ < hi-(P.pt e).1 := by
    have hLe := (min_le_right ε (min (hi-lo) (hi-(P.pt e).1))).trans (min_le_right (hi-lo) (hi-(P.pt e).1))
    dsimp [δ]; linarith [he.1]
  let x := hi-δ
  have hNear : x ∈ Metric.ball hi ε := by
    rw [Metric.mem_ball, Real.dist_eq, show x-hi = -δ by dsimp [x]; ring, abs_neg, abs_of_pos hδ]
    exact hδε
  have hMid := show height a b x < f x ∧ f x < height c d x from hBall hNear
  have hIn : (x,f x) ∈ interior R := helperBand_interior hBand (by dsimp [x]; linarith) (by dsimp [x]; linarith)
    hMid.1 hMid.2
  have hOn : (x,f x) ∈ segment ℝ (P.pt e) (P.pt (B.next e)) :=
    vertical_section_mem (convex_segment _ _) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      (he.1.trans_le he.2) (by dsimp [x]; linarith) (by dsimp [x]; linarith [he.2])
  exact Set.disjoint_left.mp disjoint_interior_frontier hIn (S.onFrontier _ (B.outgoing e) hOn)

theorem findBelow_of_previous_band (B : S.CyclicBoundary) {lo hi y : ℝ} (hWidth : lo < hi)
    {e : Fin n} {a b : Point} (hBand : helperBand lo hi (P.pt e) (P.pt (B.next e)) a b ⊆ R)
    (hBelow : lowerHeight P B.next e hi < y) (hTop : y ≤ height a b hi)
    {tree : MeetingTree.Tree n} (hBal : BalancedStatus.Balanced P tree) (hOrder : Ordered P B.next hi tree)
    (he : e ∈ tree.lines) (hActive : ∀ f ∈ tree.lines, lowerActiveBefore P B.next hi f) :
    (findBelow P B.next hi y tree).out = some e := by
  apply findBelow_verified hBal hOrder he hBelow
  intro f hf hUnder
  by_contra! hAbove
  exact previous_band_excludes_lower_edge B hWidth hBand (hActive _ hf) ⟨hAbove,hUnder.trans_le hTop⟩

private theorem incoming_below_upper_finish {p z q : Point}
    (hp : p.1 < z.1) (hq : q.1 < z.1) (hTurn : 0 < orient p z q) {x : ℝ} (hx : x < z.1) :
    height p z x < height z q x := by
  have hAtQ : height p z q.1 < q.2 := by
    rw [orient_eq_height hp.ne'] at hTurn
    exact sub_pos.mp ((mul_pos_iff_of_pos_left (sub_pos.mpr hp)).mp hTurn)
  have hLine (x : ℝ) : height p z x = z.2 + slope p z * (x-z.1) := by
    have he := height_right hp.ne'
    unfold height at he ⊢
    linear_combination he
  have hAtQ' : (slope z q - slope p z)*(q.1-z.1) > 0 := by
    have hQ := slope_mul_dx hq.ne
    rw [hLine] at hAtQ
    nlinarith only [hQ,hAtQ]
  have hSlope : slope z q < slope p z := by
    by_contra h
    exact hAtQ'.not_ge (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (le_of_not_gt h)) (sub_nonpos.mpr hq.le))
  rw [hLine, height]
  have he := mul_pos_of_neg_of_neg (sub_neg.mpr hSlope) (sub_neg.mpr hx)
  nlinarith only [he]

theorem upper_finish_has_no_gap_below (B : S.CyclicBoundary) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) (v : Fin n)
    (hFinish : monotoneVertexKind P B.next v = .finish) {lo : ℝ} {a b : Point} (hLo : lo < (P.pt v).1)
    (hBand : helperBand lo (P.pt v).1 a b (P.pt v) (P.pt (B.next v)) ⊆ R) :
    (P.pt v).2 ≤ height a b (P.pt v).1 := by
  let z := P.pt v
  let p := P.pt (B.next.symm v)
  let q := P.pt (B.next v)
  have hSign := monotoneVertexKind_signature B hGP hX v
  simp only [hFinish] at hSign
  obtain ⟨hp,hq,hTurn⟩ : p.1 < z.1 ∧ q.1 < z.1 ∧ 0 < orient p z q := hSign
  by_contra! hLow
  let U : Set ℝ := {x | height a b x < height p z x}
  have hCont (a b : Point) : Continuous (height a b) := by unfold height; fun_prop
  have hU : IsOpen U := isOpen_lt (hCont a b) (hCont p z)
  have hzU : z.1 ∈ U := by change height a b z.1 < height p z z.1; rwa [height_right hp.ne']
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hzU)
  let δ := min ε (min (z.1-lo) (z.1-p.1))/2
  have hδ : 0 < δ := by dsimp [δ]; linarith [lt_min hε (lt_min (sub_pos.mpr hLo) (sub_pos.mpr hp))]
  have hDε : δ < ε := by dsimp [δ]; linarith [min_le_left ε (min (z.1-lo) (z.1-p.1))]
  have hDLo : δ < z.1-lo := by
    dsimp [δ]
    linarith [(min_le_right ε (min (z.1-lo) (z.1-p.1))).trans (min_le_left (z.1-lo) (z.1-p.1))]
  have hDP : δ < z.1-p.1 := by
    dsimp [δ]
    linarith [(min_le_right ε (min (z.1-lo) (z.1-p.1))).trans (min_le_right (z.1-lo) (z.1-p.1))]
  let x := z.1-δ
  have hNear : x ∈ Metric.ball z.1 ε := by
    rw [Metric.mem_ball, Real.dist_eq, show x-z.1 = -δ by dsimp [x]; ring, abs_neg, abs_of_pos hδ]
    exact hDε
  have hx : x < z.1 := by dsimp [x]; linarith
  have hIn : (x,height p z x) ∈ interior R := helperBand_interior hBand (by dsimp [x]; linarith) hx
    (hBall hNear) (incoming_below_upper_finish hp hq hTurn hx)
  have hEdge : (x,height p z x) ∈ segment ℝ p z := vertical_section_mem (convex_segment _ _)
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) hp (by dsimp [x]; linarith) hx.le
  exact Set.disjoint_left.mp disjoint_interior_frontier hIn (S.onFrontier _ (B.incoming v) hEdge)

theorem interior_band_event_is_split (B : S.CyclicBoundary) (hLeft : S.LeftNeighborhood)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (v : Fin n) {lo : ℝ} {a b c d : Point} (hLo : lo < (P.pt v).1)
    (hBand : helperBand lo (P.pt v).1 a b c d ⊆ R)
    (hLow : height a b (P.pt v).1 < (P.pt v).2) (hHigh : (P.pt v).2 < height c d (P.pt v).1) :
    monotoneVertexKind P B.next v = .split := by
  let z := P.pt v
  let p := P.pt (B.next.symm v)
  let q := P.pt (B.next v)
  let near : Set Point := {w | lo < w.1 ∧ height a b w.1 < w.2 ∧ w.2 < height c d w.1}
  have hCont (a b : Point) : Continuous (fun w : Point => height a b w.1) := by unfold height; fun_prop
  have hOpenNear : IsOpen near := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt (hCont a b) continuous_snd).inter (isOpen_lt continuous_snd (hCont c d)))
  have hInNear : z ∈ near := ⟨hLo,hLow,hHigh⟩
  let openBand : Set Point := near ∩ {w | w.1 < z.1}
  have hOpen : IsOpen openBand := hOpenNear.inter (isOpen_lt continuous_fst continuous_const)
  have hSubset : openBand ⊆ R := by
    rintro w ⟨⟨hl, hb, ht⟩,hr⟩
    exact hBand ⟨hl.le, hr.le, hb.le, ht.le⟩
  have hNoLeft (w : Point) (hSide : segment ℝ z w ⊆ frontier R) : z.1 ≤ w.1 := by
    by_contra! hw
    have hClosure : z ∈ closure (openSegment ℝ z w) :=
      segment_subset_closure_openSegment (left_mem_segment ℝ _ _)
    obtain ⟨u,hu,hSeg⟩ := mem_closure_iff_nhds.mp hClosure _ (hOpenNear.mem_nhds hInNear)
    have hLeftSide : u.1 < z.1 := by
      obtain ⟨r,s,_,hs,hSum,rfl⟩ := hSeg
      change r*z.1+s*w.1 < z.1
      rw [show r*z.1+s*w.1 = z.1+s*(w.1-z.1) by linear_combination z.1*hSum]
      exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hs (sub_neg.mpr hw))
    exact Set.disjoint_left.mp disjoint_interior_frontier (interior_maximal hSubset hOpen ⟨hu,hLeftSide⟩)
      (hSide (openSegment_subset_segment ℝ _ _ hSeg))
  have hIncoming : segment ℝ z p ⊆ frontier R := by
    rw [segment_symm]
    exact S.onFrontier _ (B.incoming v)
  have hOutgoing : segment ℝ z q ⊆ frontier R := S.onFrontier _ (B.outgoing v)
  have hp : z.1 < p.1 := lt_of_le_of_ne (hNoLeft p hIncoming)
    (fun he => S.distinctEndpoints _ (B.incoming v) (hX he).symm)
  have hq : z.1 < q.1 := lt_of_le_of_ne (hNoLeft q hOutgoing)
    (fun he => S.distinctEndpoints _ (B.outgoing v) (hX he))
  have ht : ¬ 0 < orient p z q := by
    intro hTurn
    obtain ⟨r,hr,hLocal⟩ := S.vertex_filled_ball hLeft hGP (B.incoming v) (B.outgoing v)
      (B.distinctNeighbors v) (B.incident v)
    obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (hOpenNear.mem_nhds hInNear)
    let s := min r ε/2
    have hs : 0 < s := by dsimp [s]; linarith [lt_min hr hε]
    have hsR : s < r := by dsimp [s]; linarith [min_le_left r ε]
    have hsE : s < ε := by dsimp [s]; linarith [min_le_right r ε]
    let w : Point := (z.1-s,z.2)
    have hDist : dist w z = s := by
      rw [Prod.dist_eq]
      simp only [w, Real.dist_eq, sub_self, abs_zero]
      rw [show z.1-s-z.1 = -s by ring, abs_neg, abs_of_pos hs, max_eq_left hs.le]
    have hNearW : w ∈ near := hBall (by rwa [Metric.mem_ball, hDist])
    have hSmallW : w ∈ Metric.ball z r := by rwa [Metric.mem_ball, hDist]
    have hBefore : w.1 < z.1 := by dsimp [w]; linarith
    have hIn : w ∈ R := hSubset ⟨hNearW,hBefore⟩
    have hSigns := (hLocal w hSmallW).mp hIn
    change (if 0 < orient p z q then 0 ≤ orient p z w ∧ 0 ≤ orient z q w else _) at hSigns
    rw [ite_eq_left hTurn] at hSigns
    have hKey : (q.1-z.1)*orient p z w + (p.1-z.1)*orient z q w = -s*orient p z q := by
      dsimp only [w,orient,Prod.fst,Prod.snd]
      ring
    have hNonneg : 0 ≤ (q.1-z.1)*orient p z w + (p.1-z.1)*orient z q w :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr hq.le) hSigns.1) (mul_nonneg (sub_nonneg.mpr hp.le) hSigns.2)
    rw [hKey] at hNonneg
    exact (not_le_of_gt (mul_neg_of_neg_of_pos (neg_neg_of_pos hs) hTurn)) hNonneg
  change (if z.1 < p.1 then if z.1 < q.1 then if 0 < orient p z q then _ else _ else _ else _) = _
  simp only [ite_eq_left hp, ite_eq_left hq, ite_eq_right ht]

end
end ConvexLean.PolygonVisibility.MonotoneStatus
