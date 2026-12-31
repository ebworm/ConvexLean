import ConvexLean.PolygonMonotoneEventGeometry

/-! A vertex unrelated to the sides bounding an active band cannot change
that band unless the event is a split. -/

namespace ConvexLean.PolygonVisibility.MonotoneStatus

open scoped Topology
noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {S : PolygonSides P R}

theorem height_on_closed_span {a b : Point} (hNe : b.1 ≠ a.1) {x : ℝ}
    (hLo : min a.1 b.1 ≤ x) (hHi : x ≤ max a.1 b.1) :
    (x,height a b x) ∈ segment ℝ a b := by
  rcases lt_or_gt_of_ne hNe with h | h
  · rw [min_eq_right h.le] at hLo
    rw [max_eq_left h.le] at hHi
    have hSwap : height a b x = height b a x := by
      unfold height
      rw [← slope_symm a b]
      linear_combination slope_mul_dx hNe
    rw [hSwap,segment_symm]
    exact vertical_section_mem (convex_segment _ _) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) h hLo hHi
  · rw [min_eq_left h.le] at hLo
    rw [max_eq_right h.le] at hHi
    exact vertical_section_mem (convex_segment _ _) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) h hLo hHi

theorem height_neq_at_open_side (B : S.CyclicBoundary) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) {e u : Fin n} (hNe : e ≠ u) {x : ℝ}
    (he : spansColumn P B.next x e)
    (hu : min (P.pt u).1 (P.pt (B.next u)).1 ≤ x ∧ x ≤ max (P.pt u).1 (P.pt (B.next u)).1) :
    lowerHeight P B.next e x ≠ lowerHeight P B.next u x := by
  intro hEq
  have hE := S.distinctEndpoints _ (B.outgoing e)
  have hU := S.distinctEndpoints _ (B.outgoing u)
  let w : Point := (x,lowerHeight P B.next e x)
  have hOn : w ∈ segment ℝ (P.pt e) (P.pt (B.next e)) :=
    height_on_closed_span (fun h => hE (hX h.symm)) he.1.le he.2.le
  have hOpen : w ∈ openSegment ℝ (P.pt e) (P.pt (B.next e)) := by
    apply mem_openSegment_of_ne_left_right _ _ hOn
    · intro h
      have hx : (P.pt e).1 = x := congrArg Prod.fst h
      rcases le_total (P.pt e).1 (P.pt (B.next e)).1 with h | h
      · exact (min_eq_left h ▸ he.1).ne hx
      · exact (max_eq_left h ▸ he.2).ne hx.symm
    · intro h
      have hx : (P.pt (B.next e)).1 = x := congrArg Prod.fst h
      rcases le_total (P.pt e).1 (P.pt (B.next e)).1 with h | h
      · exact (max_eq_right h ▸ he.2).ne hx.symm
      · exact (min_eq_right h ▸ he.1).ne hx
  have hOther : w ∈ segment ℝ (P.pt u) (P.pt (B.next u)) := by
    change (x,lowerHeight P B.next e x) ∈ _
    rw [hEq]
    exact height_on_closed_span (fun h => hU (hX h.symm)) hu.1 hu.2
  exact hNe (congrArg Prod.fst (S.uniqueSide _ (B.outgoing e) _ (B.outgoing u) w
    (VisibilityTest.openSegment_nonvertex hGP hE hOpen) hOn hOther))

private theorem prior_band_excludes_spanning_side (B : S.CyclicBoundary)
    (hX : Function.Injective fun i => (P.pt i).1) {lo hi : ℝ} {a b c d : Point}
    (hWidth : lo < hi) (hBand : helperBand lo hi a b c d ⊆ R) {u : Fin n}
    (hu : spansColumn P B.next hi u) :
    ¬ (height a b hi < lowerHeight P B.next u hi ∧ lowerHeight P B.next u hi < height c d hi) := by
  intro hBetween
  let f := lowerHeight P B.next u
  let U : Set ℝ := {x | height a b x < f x ∧ f x < height c d x}
  have hCont (a b : Point) : Continuous (height a b) := by unfold height; fun_prop
  have hF : Continuous f := hCont _ _
  have hOpen : IsOpen U := (isOpen_lt (hCont a b) hF).inter (isOpen_lt hF (hCont c d))
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hBetween)
  let x := max (hi-r) (max lo (min (P.pt u).1 (P.pt (B.next u)).1))
  have hx : x < hi := max_lt (by linarith) (max_lt hWidth hu.1)
  let y := (x+hi)/2
  have hXY : x < y := by dsimp [y]; linarith
  have hY : y < hi := by dsimp [y]; linarith
  have hNear : y ∈ Metric.ball hi r := by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr hY)]
    have hDist := (le_max_left (hi-r) (max lo (min (P.pt u).1 (P.pt (B.next u)).1))).trans_lt hXY
    linarith
  have hMid : height a b y < f y ∧ f y < height c d y := hBall hNear
  have hLo : lo < y := ((le_max_left lo _).trans (le_max_right (hi-r) _)).trans_lt hXY
  have hIn : (y,f y) ∈ interior R := helperBand_interior hBand hLo hY hMid.1 hMid.2
  have hLoU : min (P.pt u).1 (P.pt (B.next u)).1 < y :=
    ((le_max_right _ _).trans (le_max_right (hi-r) _)).trans_lt hXY
  have hOn : (y,f y) ∈ segment ℝ (P.pt u) (P.pt (B.next u)) :=
    height_on_closed_span (fun h => S.distinctEndpoints _ (B.outgoing u) (hX h.symm)) hLoU.le (hY.trans hu.2).le
  exact Set.disjoint_left.mp disjoint_interior_frontier hIn (S.onFrontier _ (B.outgoing u) hOn)

theorem consecutive_after_event_of_no_interior_contact (B : S.CyclicBoundary)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (v : Fin n) {lo hi : ℝ} (hLo : lo < (P.pt v).1)
    (hNo : ∀ i, ¬ (P.pt i).1 ∈ Set.Ioo (P.pt v).1 hi)
    {a b c d : Point} (hBand : helperBand lo (P.pt v).1 a b c d ⊆ R)
    (hNoInside : ¬ (height a b (P.pt v).1 < (P.pt v).2 ∧ (P.pt v).2 < height c d (P.pt v).1))
    {e f : Fin n} (hELo : height a b (P.pt v).1 = lowerHeight P B.next e (P.pt v).1)
    (hFHi : height c d (P.pt v).1 = lowerHeight P B.next f (P.pt v).1)
    (hOrder : lowerHeight P B.next e (P.pt v).1 < lowerHeight P B.next f (P.pt v).1)
    {x : ℝ} (hx : x ∈ Set.Ioo (P.pt v).1 hi)
    (he : spansColumn P B.next x e) (hf : spansColumn P B.next x f)
    (hContact : ∀ u, spansColumn P B.next x u →
      (lowerHeight P B.next e (P.pt v).1 = lowerHeight P B.next u (P.pt v).1 → e = u) ∧
      (lowerHeight P B.next f (P.pt v).1 = lowerHeight P B.next u (P.pt v).1 → f = u)) :
    lowerHeight P B.next e x < lowerHeight P B.next f x ∧
      ∀ u, spansColumn P B.next x u →
        ¬ (lowerHeight P B.next e x < lowerHeight P B.next u x ∧
          lowerHeight P B.next u x < lowerHeight P B.next f x) := by
  let col := (P.pt v).1
  have hSpans (u : Fin n) (hu : spansColumn P B.next x u) :
      min (P.pt u).1 (P.pt (B.next u)).1 ≤ col ∧
      ∀ t ∈ Set.Ioc col x, spansColumn P B.next t u := by
    have hStart (i : Fin n) (hi : (P.pt i).1 < x) : (P.pt i).1 ≤ col :=
      le_of_not_gt fun h => hNo i ⟨h,hi.trans hx.2⟩
    have hM : min (P.pt u).1 (P.pt (B.next u)).1 ≤ col := (min_lt_iff.mp hu.1).elim
      (fun hu => (min_le_left _ _).trans (hStart _ hu)) (fun hu => (min_le_right _ _).trans (hStart _ hu))
    exact ⟨hM,fun _ ht => ⟨hM.trans_lt ht.1,ht.2.trans_lt hu.2⟩⟩
  have heKeep := (hSpans e he).2
  have hfKeep := (hSpans f hf).2
  refine ⟨side_order_after_endpoint B hGP hX hx.1.le heKeep hfKeep hOrder,?_⟩
  intro u hu hBetween
  have hEU : e ≠ u := fun h => hBetween.1.ne (by rw [h])
  have hFU : f ≠ u := fun h => hBetween.2.ne (by rw [h])
  obtain ⟨hMin,hUKeep⟩ := hSpans u hu
  have hMax : col < max (P.pt u).1 (P.pt (B.next u)).1 := hx.1.trans hu.2
  have hNotLow : lowerHeight P B.next e col ≠ lowerHeight P B.next u col := fun h => hEU ((hContact u hu).1 h)
  have hNotHigh : lowerHeight P B.next f col ≠ lowerHeight P B.next u col := fun h => hFU ((hContact u hu).2 h)
  have hLow : lowerHeight P B.next e col < lowerHeight P B.next u col := (lt_or_gt_of_ne hNotLow).resolve_right fun hh =>
    hBetween.1.not_gt (side_order_after_endpoint B hGP hX hx.1.le hUKeep heKeep hh)
  have hHigh : lowerHeight P B.next u col < lowerHeight P B.next f col := (lt_or_gt_of_ne hNotHigh.symm).resolve_right fun hh =>
    hBetween.2.not_gt (side_order_after_endpoint B hGP hX hx.1.le hfKeep hUKeep hh)
  change lowerHeight P B.next e (P.pt v).1 < lowerHeight P B.next u (P.pt v).1 at hLow
  change lowerHeight P B.next u (P.pt v).1 < lowerHeight P B.next f (P.pt v).1 at hHigh
  rw [← hELo] at hLow
  rw [← hFHi] at hHigh
  rcases lt_or_eq_of_le hMin with hStrict | hEqual
  · exact prior_band_excludes_spanning_side B hX hLo hBand ⟨hStrict,hMax⟩ ⟨hLow,hHigh⟩
  · have hVertex : lowerHeight P B.next u (P.pt v).1 = (P.pt v).2 := by
      rcases le_total (P.pt u).1 (P.pt (B.next u)).1 with hu | hu
      · rw [min_eq_left hu] at hEqual
        change (P.pt u).1 = (P.pt v).1 at hEqual
        have hv : u = v := hX hEqual
        rw [← hEqual,lowerHeight,height_left,hv]
      · rw [min_eq_right hu] at hEqual
        change (P.pt (B.next u)).1 = (P.pt v).1 at hEqual
        have hv : B.next u = v := hX hEqual
        rw [← hEqual,lowerHeight,height_right (fun h => S.distinctEndpoints _ (B.outgoing u) (hX h.symm)),hv]
    rw [hVertex] at hLow hHigh
    exact hNoInside ⟨hLow,hHigh⟩

theorem consecutive_after_event (B : S.CyclicBoundary) (hLeft : S.LeftNeighborhood)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (v : Fin n) (hNotSplit : monotoneVertexKind P B.next v ≠ .split)
    {lo hi : ℝ} (hLo : lo < (P.pt v).1)
    (hNo : ∀ i, ¬ (P.pt i).1 ∈ Set.Ioo (P.pt v).1 hi)
    {a b c d : Point} (hBand : helperBand lo (P.pt v).1 a b c d ⊆ R)
    {e f : Fin n} (hELo : height a b (P.pt v).1 = lowerHeight P B.next e (P.pt v).1)
    (hFHi : height c d (P.pt v).1 = lowerHeight P B.next f (P.pt v).1)
    (hOrder : lowerHeight P B.next e (P.pt v).1 < lowerHeight P B.next f (P.pt v).1)
    {x : ℝ} (hx : x ∈ Set.Ioo (P.pt v).1 hi)
    (he : spansColumn P B.next x e) (hf : spansColumn P B.next x f)
    (hContact : ∀ u, spansColumn P B.next x u →
      (lowerHeight P B.next e (P.pt v).1 = lowerHeight P B.next u (P.pt v).1 → e = u) ∧
      (lowerHeight P B.next f (P.pt v).1 = lowerHeight P B.next u (P.pt v).1 → f = u)) :
    lowerHeight P B.next e x < lowerHeight P B.next f x ∧
      ∀ u, spansColumn P B.next x u →
        ¬ (lowerHeight P B.next e x < lowerHeight P B.next u x ∧
          lowerHeight P B.next u x < lowerHeight P B.next f x) :=
  consecutive_after_event_of_no_interior_contact B hGP hX v hLo hNo hBand
    (fun h => hNotSplit (interior_band_event_is_split B hLeft hGP hX v hLo hBand h.1 h.2))
    hELo hFHi hOrder hx he hf hContact

theorem consecutive_after_unrelated_event_of_no_interior_contact (B : S.CyclicBoundary)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (v : Fin n) {lo hi : ℝ} (hLo : lo < (P.pt v).1)
    (hNo : ∀ i, ¬ (P.pt i).1 ∈ Set.Ioo (P.pt v).1 hi)
    {e f : Fin n} (he : spansColumn P B.next (P.pt v).1 e) (hf : spansColumn P B.next (P.pt v).1 f)
    (hOrder : lowerHeight P B.next e (P.pt v).1 < lowerHeight P B.next f (P.pt v).1)
    (hBand : helperBand lo (P.pt v).1 (P.pt e) (P.pt (B.next e)) (P.pt f) (P.pt (B.next f)) ⊆ R)
    (hNoInside : ¬ (lowerHeight P B.next e (P.pt v).1 < (P.pt v).2 ∧ (P.pt v).2 < lowerHeight P B.next f (P.pt v).1))
    {x : ℝ} (hx : x ∈ Set.Ioo (P.pt v).1 hi) :
    spansColumn P B.next x e ∧ spansColumn P B.next x f ∧
      lowerHeight P B.next e x < lowerHeight P B.next f x ∧
      ∀ u, spansColumn P B.next x u →
        ¬ (lowerHeight P B.next e x < lowerHeight P B.next u x ∧
          lowerHeight P B.next u x < lowerHeight P B.next f x) := by
  have hKeep (u : Fin n) (hu : spansColumn P B.next (P.pt v).1 u) : spansColumn P B.next x u := by
    have hMax : hi ≤ max (P.pt u).1 (P.pt (B.next u)).1 := (lt_max_iff.mp hu.2).elim
      (fun hu => (le_of_not_gt fun hh => hNo _ ⟨hu,hh⟩).trans (le_max_left _ _))
      (fun hu => (le_of_not_gt fun hh => hNo _ ⟨hu,hh⟩).trans (le_max_right _ _))
    exact ⟨hu.1.trans hx.1,hx.2.trans_le hMax⟩
  have hContact (u k : Fin n) (hu : spansColumn P B.next x u) (hk : spansColumn P B.next (P.pt v).1 k) :
      lowerHeight P B.next k (P.pt v).1 = lowerHeight P B.next u (P.pt v).1 → k = u := by
    have hMin (i : Fin n) (h : (P.pt i).1 < x) : (P.pt i).1 ≤ (P.pt v).1 :=
      le_of_not_gt fun h' => hNo i ⟨h',h.trans hx.2⟩
    have hStart := (min_lt_iff.mp hu.1).elim
      (fun hu => (min_le_left _ _).trans (hMin _ hu)) (fun hu => (min_le_right _ _).trans (hMin _ hu))
    intro hEq
    by_contra hNe
    exact height_neq_at_open_side B hGP hX hNe hk ⟨hStart,hx.1.le.trans hu.2.le⟩ hEq
  exact ⟨hKeep e he,hKeep f hf,consecutive_after_event_of_no_interior_contact B hGP hX v hLo hNo hBand hNoInside rfl rfl
    hOrder hx (hKeep e he) (hKeep f hf) (fun u hu => ⟨hContact u e hu he,hContact u f hu hf⟩)⟩

theorem consecutive_after_unrelated_event (B : S.CyclicBoundary) (hLeft : S.LeftNeighborhood)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (v : Fin n) (hNotSplit : monotoneVertexKind P B.next v ≠ .split)
    {lo hi : ℝ} (hLo : lo < (P.pt v).1)
    (hNo : ∀ i, ¬ (P.pt i).1 ∈ Set.Ioo (P.pt v).1 hi)
    {e f : Fin n} (he : spansColumn P B.next (P.pt v).1 e) (hf : spansColumn P B.next (P.pt v).1 f)
    (hOrder : lowerHeight P B.next e (P.pt v).1 < lowerHeight P B.next f (P.pt v).1)
    (hBand : helperBand lo (P.pt v).1 (P.pt e) (P.pt (B.next e)) (P.pt f) (P.pt (B.next f)) ⊆ R)
    {x : ℝ} (hx : x ∈ Set.Ioo (P.pt v).1 hi) :
    spansColumn P B.next x e ∧ spansColumn P B.next x f ∧
      lowerHeight P B.next e x < lowerHeight P B.next f x ∧
      ∀ u, spansColumn P B.next x u →
        ¬ (lowerHeight P B.next e x < lowerHeight P B.next u x ∧
          lowerHeight P B.next u x < lowerHeight P B.next f x) :=
  consecutive_after_unrelated_event_of_no_interior_contact B hGP hX v hLo hNo he hf hOrder hBand
    (fun h => hNotSplit (interior_band_event_is_split B hLeft hGP hX v hLo hBand h.1 h.2)) hx

theorem unchanged_band_after_outside_vertex (B : S.CyclicBoundary) (hLeft : S.LeftNeighborhood)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (v : Fin n) {lo hi : ℝ} (hLo : lo < (P.pt v).1) (hHi : (P.pt v).1 < hi)
    (hNo : ∀ i, ¬ (P.pt i).1 ∈ Set.Ioo (P.pt v).1 hi)
    {e f : Fin n} (he : spansColumn P B.next (P.pt v).1 e) (hf : spansColumn P B.next (P.pt v).1 f)
    (hForward : (P.pt e).1 < (P.pt (B.next e)).1)
    (hOrder : lowerHeight P B.next e (P.pt v).1 < lowerHeight P B.next f (P.pt v).1)
    (hBand : helperBand lo (P.pt v).1 (P.pt e) (P.pt (B.next e)) (P.pt f) (P.pt (B.next f)) ⊆ R)
    (hOutside : (P.pt v).2 < lowerHeight P B.next e (P.pt v).1 ∨
      lowerHeight P B.next f (P.pt v).1 < (P.pt v).2) :
    helperBand (P.pt v).1 hi (P.pt e) (P.pt (B.next e)) (P.pt f) (P.pt (B.next f)) ⊆ R := by
  let x := ((P.pt v).1+hi)/2
  have hx : x ∈ Set.Ioo (P.pt v).1 hi := ⟨by dsimp [x]; linarith,by dsimp [x]; linarith⟩
  have hClear : ¬ (lowerHeight P B.next e (P.pt v).1 < (P.pt v).2 ∧ (P.pt v).2 < lowerHeight P B.next f (P.pt v).1) :=
    fun h => hOutside.elim h.1.not_gt h.2.not_gt
  obtain ⟨he',hf',hOrder',hConsecutive⟩ :=
    consecutive_after_unrelated_event_of_no_interior_contact B hGP hX v hLo hNo he hf hOrder hBand hClear hx
  exact helperBand_of_consecutive_sides B hLeft hX hx hNo hForward he' hf' hOrder' hConsecutive

theorem spans_after_event (P : Input n) (next : Fin n → Fin n) (v : Fin n) {hi x : ℝ}
    (hNo : ∀ i, ¬ (P.pt i).1 ∈ Set.Ioo (P.pt v).1 hi) (hx : x ∈ Set.Ioo (P.pt v).1 hi)
    {e : Fin n} (hMin : min (P.pt e).1 (P.pt (next e)).1 ≤ (P.pt v).1)
    (hMax : (P.pt v).1 < max (P.pt e).1 (P.pt (next e)).1) : spansColumn P next x e := by
  have hEnd (i : Fin n) (h : (P.pt v).1 < (P.pt i).1) : hi ≤ (P.pt i).1 :=
    le_of_not_gt fun h' => hNo i ⟨h,h'⟩
  refine ⟨hMin.trans_lt hx.1,?_⟩
  rcases lt_max_iff.mp hMax with h | h
  · exact (hx.2.trans_le (hEnd _ h)).trans_le (le_max_left _ _)
  · exact (hx.2.trans_le (hEnd _ h)).trans_le (le_max_right _ _)

private theorem closed_span_at_event (P : Input n) (next : Fin n → Fin n) (v : Fin n) {hi x : ℝ}
    (hNo : ∀ i, ¬ (P.pt i).1 ∈ Set.Ioo (P.pt v).1 hi) (hx : x ∈ Set.Ioo (P.pt v).1 hi)
    {u : Fin n} (hu : spansColumn P next x u) :
    min (P.pt u).1 (P.pt (next u)).1 ≤ (P.pt v).1 ∧ (P.pt v).1 < max (P.pt u).1 (P.pt (next u)).1 := by
  have hMin (i : Fin n) (h : (P.pt i).1 < x) : (P.pt i).1 ≤ (P.pt v).1 :=
    le_of_not_gt fun h' => hNo i ⟨h',h.trans hx.2⟩
  exact ⟨(min_lt_iff.mp hu.1).elim (fun hw => (min_le_left _ _).trans (hMin _ hw))
    (fun hw => (min_le_right _ _).trans (hMin _ hw)),hx.1.trans hu.2⟩

theorem endpoint_height_owner_of_open (B : S.CyclicBoundary) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) (v : Fin n) {hi x : ℝ}
    (hNo : ∀ i, ¬ (P.pt i).1 ∈ Set.Ioo (P.pt v).1 hi) (hx : x ∈ Set.Ioo (P.pt v).1 hi)
    {e u : Fin n} (he : spansColumn P B.next (P.pt v).1 e) (hu : spansColumn P B.next x u)
    (hEq : lowerHeight P B.next e (P.pt v).1 = lowerHeight P B.next u (P.pt v).1) : e = u := by
  obtain ⟨hMin,hMax⟩ := closed_span_at_event P B.next v hNo hx hu
  by_contra hNe
  exact height_neq_at_open_side B hGP hX hNe he ⟨hMin,hMax.le⟩ hEq

theorem endpoint_height_owner (B : S.CyclicBoundary) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) (v : Fin n) {hi x : ℝ}
    (hNo : ∀ i, ¬ (P.pt i).1 ∈ Set.Ioo (P.pt v).1 hi) (hx : x ∈ Set.Ioo (P.pt v).1 hi)
    {e u : Fin n} (he : spansColumn P B.next x e) (hu : spansColumn P B.next x u)
    (hIncident : (u = v ∨ B.next u = v) → u = e)
    (hEq : lowerHeight P B.next e (P.pt v).1 = lowerHeight P B.next u (P.pt v).1) : e = u := by
  obtain ⟨hE,hE'⟩ := closed_span_at_event P B.next v hNo hx he
  obtain ⟨hU,hU'⟩ := closed_span_at_event P B.next v hNo hx hu
  rcases lt_or_eq_of_le hU with hU | hU
  · by_contra hNe
    exact height_neq_at_open_side B hGP hX (fun h => hNe h.symm) ⟨hU,hU'⟩ ⟨hE,hE'.le⟩ hEq.symm
  · apply (hIncident ?_).symm
    rcases le_total (P.pt u).1 (P.pt (B.next u)).1 with h | h
    · rw [min_eq_left h] at hU
      exact Or.inl (hX hU)
    · rw [min_eq_right h] at hU
      exact Or.inr (hX hU)

end

end ConvexLean.PolygonVisibility.MonotoneStatus
