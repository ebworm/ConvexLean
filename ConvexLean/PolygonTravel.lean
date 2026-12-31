import ConvexLean.PolygonGeodesicCrossing

/-! Compact minimization of travel time in a polygonal region. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped Topology

noncomputable section

variable {n : ℕ} {R : Set Point}

private theorem euclideanDistance_nonneg (a b : Point) : 0 ≤ euclideanDistance a b :=
  Real.sqrt_nonneg _

private theorem euclideanDistance_self (a : Point) : euclideanDistance a a = 0 := by
  simp [euclideanDistance]

private theorem euclideanDistance_sq (a b : Point) :
    euclideanDistance a b ^ 2 = (b.1-a.1)^2+(b.2-a.2)^2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

private theorem eq_of_euclideanDistance_zero {a b : Point} (h : euclideanDistance a b = 0) : a = b := by
  have hSq := euclideanDistance_sq a b
  rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hSq
  apply Prod.ext
  · by_contra hn
    linarith only [hSq,sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hn)),sq_nonneg (b.2-a.2)]
  · by_contra hn
    linarith only [hSq,sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hn)),sq_nonneg (b.1-a.1)]

private theorem euclideanDistance_continuous : Continuous fun p : Point × Point => euclideanDistance p.1 p.2 := by
  unfold euclideanDistance
  fun_prop

private theorem dist_le_euclideanDistance (a b : Point) : dist a b ≤ euclideanDistance a b := by
  rw [Prod.dist_eq, max_le_iff]
  constructor
  · rw [Real.dist_eq, abs_sub_comm]
    apply (sq_le_sq₀ (abs_nonneg _) (euclideanDistance_nonneg a b)).mp
    rw [sq_abs,euclideanDistance_sq]
    linarith only [sq_nonneg (b.2-a.2)]
  · rw [Real.dist_eq, abs_sub_comm]
    apply (sq_le_sq₀ (abs_nonneg _) (euclideanDistance_nonneg a b)).mp
    rw [sq_abs,euclideanDistance_sq]
    linarith only [sq_nonneg (b.1-a.1)]

/-- A route remains in the region, starts at time zero and arrives by `T` at unit speed. -/
structure Travel (R : Set Point) (a b : Point) (T : ℝ) (f : ℝ → Point) : Prop where
  time_nonneg : 0 ≤ T
  starts : f 0 = a
  arrives : ∀ t, T < t → f t = b
  stays : ∀ t, f t ∈ R
  speed : ∀ s t, s ≤ t → euclideanDistance (f s) (f t) ≤ t-s

theorem Travel.arrivesAt {a b : Point} {T : ℝ} {f : ℝ → Point} (tr : Travel R a b T f) : f T = b := by
  by_contra hn
  let gap := euclideanDistance (f T) b
  have hPos : 0 < gap := lt_of_le_of_ne (euclideanDistance_nonneg _ _)
    (fun he => hn (eq_of_euclideanDistance_zero he.symm))
  have hAfter : T < T + gap/2 := by linarith
  have hLe := tr.speed T (T + gap/2) hAfter.le
  rw [tr.arrives _ hAfter] at hLe
  change gap ≤ T + gap/2 - T at hLe
  linarith

theorem Travel.continuous {a b : Point} {T : ℝ} {f : ℝ → Point} (tr : Travel R a b T f) : Continuous f := by
  apply (show LipschitzWith 1 f from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [NNReal.coe_one,one_mul,Real.dist_eq]
  rcases le_total s t with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    exact (dist_le_euclideanDistance _ _).trans (tr.speed s t h)
  · rw [abs_of_nonneg (sub_nonneg.mpr h),dist_comm]
    exact (dist_le_euclideanDistance _ _).trans (tr.speed t s h)

private def clockClamp (T u : ℝ) := max 0 (min u T)

private theorem clockClamp_abs (T u v : ℝ) : |clockClamp T u - clockClamp T v| ≤ |u-v| := by
  unfold clockClamp
  have hMin := abs_min_sub_min_le_max u T v T
  rw [sub_self,abs_zero,max_eq_left (abs_nonneg _)] at hMin
  have hMax := abs_max_sub_max_le_max 0 (min u T) 0 (min v T)
  rw [sub_self,abs_zero,max_eq_right (abs_nonneg (min u T-min v T))] at hMax
  exact hMax.trans hMin

private def linePoint (a b : Point) (u : ℝ) : Point := (1-u) • a + u • b

private theorem linePoint_distance (a b : Point) (u v : ℝ) :
    euclideanDistance (linePoint a b u) (linePoint a b v) = |v-u| * euclideanDistance a b := by
  unfold euclideanDistance
  have he : ((linePoint a b v).1-(linePoint a b u).1)^2 +
      ((linePoint a b v).2-(linePoint a b u).2)^2 = (v-u)^2 * ((b.1-a.1)^2+(b.2-a.2)^2) := by
    change ((1-v)*a.1+v*b.1-((1-u)*a.1+u*b.1))^2 +
      ((1-v)*a.2+v*b.2-((1-u)*a.2+u*b.2))^2 = _
    ring
  rw [he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

theorem travel_of_segment {a b : Point} (visible : Sees R a b) :
    ∃ f, Travel R a b (euclideanDistance a b) f := by
  let T := euclideanDistance a b
  have hNonneg := euclideanDistance_nonneg a b
  by_cases hZero : T = 0
  · have hSame := eq_of_euclideanDistance_zero hZero
    exact ⟨fun _ => a, hNonneg, rfl, fun _ _ => hSame,
      fun _ => visible (left_mem_segment ℝ a b), fun s t h => by
        rw [euclideanDistance_self]; exact sub_nonneg.mpr h⟩
  have hT : 0 < T := lt_of_le_of_ne hNonneg (Ne.symm hZero)
  let f := fun u => linePoint a b (clockClamp T u / T)
  refine ⟨f, hT.le, ?_, ?_, ?_, ?_⟩
  · simp [f,linePoint,clockClamp,min_eq_left hT.le]
  · intro u hu
    have hu' : T ≤ u := hu.le
    simp [f,linePoint,clockClamp,min_eq_right hu',max_eq_right hT.le,hT.ne']
  · intro u
    apply visible
    have hU : 0 ≤ clockClamp T u / T := div_nonneg (le_max_left _ _) hT.le
    have hMax : clockClamp T u ≤ T := max_le hT.le (min_le_right _ _)
    have hV : clockClamp T u / T ≤ 1 := (div_le_one hT).mpr hMax
    exact ⟨1-clockClamp T u/T,clockClamp T u/T,sub_nonneg.mpr hV,hU,by ring,rfl⟩
  · intro s t hSt
    change euclideanDistance (linePoint a b (clockClamp T s / T)) (linePoint a b (clockClamp T t / T)) ≤ t-s
    rw [linePoint_distance, ← sub_div, abs_div, abs_of_pos hT]
    change |clockClamp T t-clockClamp T s| / T * T ≤ t-s
    rw [div_mul_cancel₀ _ hT.ne']
    simpa [abs_of_nonneg (sub_nonneg.mpr hSt)] using clockClamp_abs T t s

theorem Travel.append {a b c : Point} {T U : ℝ} {f g : ℝ → Point} (h : Travel R a b T f)
    (k : Travel R b c U g) : ∃ w, Travel R a c (T+U) w := by
  let w := fun u => if u ≤ T then f u else g (u-T)
  refine ⟨w, add_nonneg h.time_nonneg k.time_nonneg, ?_, ?_, ?_, ?_⟩
  · simpa [w,h.time_nonneg] using h.starts
  · intro u hu
    have hLt : T < u := by linarith only [hu,k.time_nonneg]
    simpa only [w,ite_eq_right hLt.not_ge] using k.arrives (u-T) (by linarith)
  · intro u
    change (if u ≤ T then f u else g (u-T)) ∈ R
    split
    · exact h.stays u
    · exact k.stays (u-T)
  · intro s t hSt
    by_cases ht : t ≤ T
    · simpa [w,ht,hSt.trans ht] using h.speed s t hSt
    by_cases hs : s ≤ T
    · simp only [w,ite_eq_left hs,ite_eq_right ht]
      have hFirst := h.speed s T hs
      have hLast := k.speed 0 (t-T) (sub_nonneg.mpr (le_of_not_ge ht))
      rw [h.arrivesAt] at hFirst
      rw [k.starts] at hLast
      exact ((euclideanTriangle (f s) b (g (t-T))).1.trans (by linarith))
    · simp only [w,ite_eq_right hs,ite_eq_right ht]
      have hBound := k.speed (s-T) (t-T) (sub_le_sub_right hSt T)
      linarith

theorem Travel.restrictWithin {a b : Point} {T : ℝ} {f : ℝ → Point} (h : Travel R a b T f)
    {K : Set Point} {s t : ℝ} (hst : s ≤ t) (hK : ∀ u ∈ Set.Icc s t, f u ∈ K) :
    ∃ g, Travel K (f s) (f t) (t-s) g := by
  let g := fun u => f (s + clockClamp (t-s) u)
  have hDur : 0 ≤ t-s := sub_nonneg.mpr hst
  refine ⟨g,hDur,?_,?_,?_,?_⟩
  · simp [g,clockClamp,min_eq_left hDur]
  · intro u hu
    simp [g,clockClamp,min_eq_right hu.le,max_eq_right hDur]
  · intro u
    change f (s + clockClamp (t-s) u) ∈ K
    apply hK
    have hLower : 0 ≤ clockClamp (t-s) u := le_max_left _ _
    have hUpper : clockClamp (t-s) u ≤ t-s := max_le hDur (min_le_right _ _)
    exact ⟨by linarith,by linarith⟩
  · intro u v huv
    have hClock : clockClamp (t-s) u ≤ clockClamp (t-s) v :=
      max_le_max_left 0 (min_le_min_right _ huv)
    have hTimes : s + clockClamp (t-s) u ≤ s + clockClamp (t-s) v := by linarith
    have hBound := h.speed _ _ hTimes
    have hLip := clockClamp_abs (t-s) v u
    rw [abs_of_nonneg (sub_nonneg.mpr hClock),abs_of_nonneg (sub_nonneg.mpr huv)] at hLip
    change euclideanDistance (f (s + clockClamp (t-s) u)) (f (s + clockClamp (t-s) v)) ≤ v-u
    linarith

theorem Travel.restrict {a b : Point} {T : ℝ} {f : ℝ → Point} (h : Travel R a b T f)
    {s t : ℝ} (hst : s ≤ t) : ∃ g, Travel R (f s) (f t) (t-s) g :=
  h.restrictWithin hst (fun u _ => h.stays u)

theorem travel_of_pointWalk {a b : Point} {path : List Point} (w : PointWalk R a b path) (ha : a ∈ R) :
    ∃ f, Travel R a b (pointWalkDistance a path) f := by
  induction w with
  | nil =>
    exact ⟨fun _ => _, le_rfl, rfl, fun _ _ => rfl, fun _ => ha,
      fun s t h => by rw [euclideanDistance_self]; exact sub_nonneg.mpr h⟩
  | @cons a b c tail hEdge _ ih =>
    obtain ⟨f,hf⟩ := travel_of_segment hEdge
    obtain ⟨g,hg⟩ := ih (hEdge (right_mem_segment ℝ a b))
    exact hf.append hg

private def travelCandidates (R : Set Point) (a b : Point) (upper : ℝ) : Set (ℝ × (ℝ → Point)) :=
  {q | q.1 ≤ upper ∧ Travel R a b q.1 q.2}

set_option maxHeartbeats 1000000 in
private theorem travelCandidates_closed {a b : Point} (upper : ℝ) (hR : IsClosed R) :
    IsClosed (travelCandidates R a b upper) := by
  have evalContinuous (u : ℝ) : Continuous fun q : ℝ × (ℝ → Point) => q.2 u :=
    (continuous_apply u).comp continuous_snd
  have hEndpoint (u : ℝ) :
      IsClosed {q : ℝ × (ℝ → Point) | u ≤ q.1 ∨ q.2 u = b} := by
    exact (isClosed_le continuous_const continuous_fst).union
      (isClosed_eq (evalContinuous u) continuous_const)
  have hSpeed (s t : ℝ) : IsClosed {q : ℝ × (ℝ → Point) |
      euclideanDistance (q.2 s) (q.2 t) ≤ t-s} := by
    exact isClosed_le (euclideanDistance_continuous.comp ((evalContinuous s).prodMk (evalContinuous t)))
      continuous_const
  have hTime : IsClosed {q : ℝ × (ℝ → Point) | q.1 ∈ Set.Icc 0 upper} :=
    isClosed_Icc.preimage continuous_fst
  have hStart : IsClosed {q : ℝ × (ℝ → Point) | q.2 0 = a} :=
    isClosed_eq (evalContinuous 0) continuous_const
  have hStays : IsClosed {q : ℝ × (ℝ → Point) | ∀ u, q.2 u ∈ R} := by
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro u
    change IsClosed ((fun q : ℝ × (ℝ → Point) => q.2 u) ⁻¹' R)
    exact hR.preimage (evalContinuous u)
  have hArrival : IsClosed {q : ℝ × (ℝ → Point) | ∀ u, u ≤ q.1 ∨ q.2 u = b} := by
    simpa only [Set.ofPred_forall] using isClosed_iInter hEndpoint
  have hAllSpeed : IsClosed {q : ℝ × (ℝ → Point) | ∀ s t, s ≤ t →
      euclideanDistance (q.2 s) (q.2 t) ≤ t-s} := by
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro s
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro t
    by_cases h : s ≤ t
    · simpa only [h,true_implies] using hSpeed s t
    · simp [h]
  have he : travelCandidates R a b upper =
      {q | q.1 ∈ Set.Icc 0 upper} ∩ {q | q.2 0 = a} ∩ {q | ∀ u, q.2 u ∈ R} ∩
      {q | ∀ u, u ≤ q.1 ∨ q.2 u = b} ∩
      {q | ∀ s t, s ≤ t → euclideanDistance (q.2 s) (q.2 t) ≤ t-s} := by
    ext q
    constructor
    · rintro ⟨hUpper,h⟩
      refine ⟨⟨⟨⟨⟨h.time_nonneg,hUpper⟩,h.starts⟩,h.stays⟩,?_⟩,h.speed⟩
      intro u
      exact (le_or_gt u q.1).imp_right (h.arrives u)
    · rintro ⟨⟨⟨⟨⟨hNonneg,hUpper⟩,hStarts⟩,hStays⟩,hArrives⟩,hSpeed⟩
      exact ⟨hUpper,hNonneg,hStarts,fun u hu => (hArrives u).resolve_left hu.not_ge,hStays,hSpeed⟩
  rw [he]
  exact (((hTime.inter hStart).inter hStays).inter hArrival).inter hAllSpeed

/-- Whenever the endpoints can be joined, a compact region has a minimum-time route. -/
theorem travel_exists_minimum {a b : Point} {T : ℝ} {f : ℝ → Point}
    (hR : IsCompact R) (h : Travel R a b T f) :
    ∃ L g, Travel R a b L g ∧ ∀ U w, Travel R a b U w → L ≤ U := by
  let C := travelCandidates R a b T
  have hSup : C ⊆ Set.Icc 0 T ×ˢ Set.pi Set.univ (fun _ : ℝ => R) := by
    rintro ⟨time,route⟩ ⟨hle,hRoute⟩
    exact ⟨⟨hRoute.time_nonneg,hle⟩,fun u _ => hRoute.stays u⟩
  have hCompact : IsCompact C := (isCompact_Icc.prod (isCompact_univ_pi fun _ : ℝ => hR)).of_isClosed_subset
    (travelCandidates_closed T hR.isClosed) hSup
  have hNonempty : C.Nonempty := ⟨(T,f),le_rfl,h⟩
  obtain ⟨⟨L,g⟩,hC,hMin⟩ := hCompact.exists_isMinOn hNonempty continuous_fst.continuousOn
  obtain ⟨hL,hTravel⟩ := hC
  refine ⟨L,g,hTravel,?_⟩
  intro U w hw
  by_cases hU : U ≤ T
  · exact isMinOn_iff.mp hMin (U,w) ⟨hU,hw⟩
  · exact hL.trans (le_of_not_ge hU)

theorem Travel.distance_eq_duration_of_visible {a b : Point} {T : ℝ} {f : ℝ → Point}
    (h : Travel R a b T f) (optimal : ∀ U w, Travel R a b U w → T ≤ U)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (hSee : Sees R (f s) (f t)) :
    euclideanDistance (f s) (f t) = t-s := by
  obtain ⟨pre,hPre⟩ := h.restrict hs
  obtain ⟨post,hPost⟩ := h.restrict ht
  obtain ⟨line,hLine⟩ := travel_of_segment hSee
  rw [h.starts] at hPre
  rw [h.arrivesAt] at hPost
  obtain ⟨rest,hRest⟩ := hLine.append hPost
  obtain ⟨short,hShort⟩ := hPre.append hRest
  have hLe := optimal _ _ hShort
  have hDist := h.speed s t hst
  linarith

theorem Travel.injectiveOn_time {a b : Point} {T : ℝ} {f : ℝ → Point}
    (h : Travel R a b T f) (optimal : ∀ U w, Travel R a b U w → T ≤ U) :
    Set.InjOn f (Set.Icc 0 T) := by
  intro s hs t ht he
  have hEq {u v : ℝ} (hu : u ∈ Set.Icc 0 T) (hv : v ∈ Set.Icc 0 T) (huv : u ≤ v)
      (he : f u = f v) : u = v := by
    have hSee : Sees R (f u) (f v) := by
      rw [← he,Sees,segment_same]
      exact Set.singleton_subset_iff.mpr (h.stays u)
    have hLength := h.distance_eq_duration_of_visible optimal hu.1 huv hv.2 hSee
    rw [← he,euclideanDistance_self] at hLength
    linarith
  rcases le_total s t with hst | hts
  · exact hEq hs ht hst he
  · exact (hEq ht hs hts he.symm).symm

private theorem affine_of_durations (a b c : Point) {u v : ℝ}
    (hPos : 0 < u+v) (hAB : euclideanDistance a b = u+v)
    (hAC : euclideanDistance a c = u) (hCB : euclideanDistance c b = v) :
    c = linePoint a b (u/(u+v)) := by
  let k := u/(u+v)
  have hBC := (euclideanDistance_comm b c).trans hCB
  have hSq : euclideanDistance c (linePoint a b k)^2 =
      (1-k) * euclideanDistance a c^2 + k * euclideanDistance b c^2 -
        k*(1-k)*euclideanDistance a b^2 := by
    simp only [euclideanDistance_sq]
    change ((1-k)*a.1+k*b.1-c.1)^2+((1-k)*a.2+k*b.2-c.2)^2 = _
    ring
  have hZero : euclideanDistance c (linePoint a b k)^2 = 0 := by
    rw [hSq,hAC,hBC,hAB]
    dsimp [k]
    field_simp
    ring
  have he := (mul_eq_zero.mp (by simpa only [pow_two] using hZero)).elim id id
  exact eq_of_euclideanDistance_zero he

/-- A minimum-time route follows the straight segment between any visible pair of positions. -/
theorem Travel.affine_on_visible_interval {a b : Point} {T : ℝ} {f : ℝ → Point}
    (h : Travel R a b T f) (optimal : ∀ U w, Travel R a b U w → T ≤ U)
    {s t u : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) (hu : u ∈ Set.Icc s t)
    (hSee : Sees R (f s) (f t)) :
    f u = (1-(u-s)/(t-s)) • f s + ((u-s)/(t-s)) • f t := by
  have hST := h.distance_eq_duration_of_visible optimal hs hst.le ht hSee
  have hSU := h.speed s u hu.1
  have hUT := h.speed u t hu.2
  have hUpper := (euclideanTriangle (f s) (f u) (f t)).1
  have hLeft : euclideanDistance (f s) (f u) = u-s := by linarith
  have hRight : euclideanDistance (f u) (f t) = t-u := by linarith
  have hSum : u-s+(t-u) = t-s := by ring
  simpa only [hSum,linePoint] using
    affine_of_durations (f s) (f t) (f u) (u := u-s) (v := t-u)
      (by linarith) (hST.trans hSum.symm) hLeft hRight

theorem travel_affine_near_nonvertex {P : Input n} (S : PolygonSides P R) (hLeft : S.LeftNeighborhood)
    {a b : Point} {T : ℝ} {f : ℝ → Point} (h : Travel R a b T f)
    (optimal : ∀ U w, Travel R a b U w → T ≤ U) {t : ℝ} (ht : t ∈ Set.Ioo 0 T)
    (hNonvertex : ∀ v, f t ≠ P.pt v) :
    ∃ u v, 0 ≤ u ∧ u < t ∧ t < v ∧ v ≤ T ∧ ∀ s ∈ Set.Icc u v,
      f s = linePoint (f u) (f v) ((s-u)/(v-u)) := by
  obtain ⟨ε,hε,hConvex⟩ := polygon_locally_convex_away_from_vertices S hLeft (h.stays t) hNonvertex
  let δ := min (ε/2) (min (t/2) ((T-t)/2))
  have hδ : 0 < δ := lt_min (by linarith) (lt_min (by linarith [ht.1]) (by linarith [ht.2]))
  have hδE : δ ≤ ε/2 := min_le_left _ _
  have hδT : δ ≤ t/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδR : δ ≤ (T-t)/2 := (min_le_right _ _).trans (min_le_right _ _)
  let u := t-δ
  let v := t+δ
  have hu : 0 ≤ u := by dsimp [u]; linarith [ht.1]
  have hv : v ≤ T := by dsimp [v]; linarith [ht.2]
  have huv : u < v := by dsimp [u,v]; linarith
  refine ⟨u,v,hu,by dsimp [u]; linarith,by dsimp [v]; linarith,hv,?_⟩
  have hNear (s : ℝ) (hs : s ∈ Set.Icc u v) : f s ∈ Metric.ball (f t) ε ∩ R := by
    refine ⟨?_,h.stays s⟩
    change dist (f s) (f t) < ε
    rcases le_total s t with hs' | hs'
    · have hLe := (dist_le_euclideanDistance (f s) (f t)).trans (h.speed s t hs')
      linarith [hs.1]
    · rw [dist_comm]
      have hLe := (dist_le_euclideanDistance (f t) (f s)).trans (h.speed t s hs')
      linarith [hs.2]
  have hSee {s r : ℝ} (hs : s ∈ Set.Icc u v) (hr : r ∈ Set.Icc u v) : Sees R (f s) (f r) :=
    (hConvex.segment_subset (hNear s hs) (hNear r hr)).trans Set.inter_subset_right
  have hUV := h.distance_eq_duration_of_visible optimal hu huv.le hv
    (hSee (Set.left_mem_Icc.mpr huv.le) (Set.right_mem_Icc.mpr huv.le))
  intro s hs
  have hUS := h.distance_eq_duration_of_visible optimal hu hs.1 (hs.2.trans hv)
    (hSee (Set.left_mem_Icc.mpr huv.le) hs)
  have hSV := h.distance_eq_duration_of_visible optimal (hu.trans hs.1) hs.2 hv
    (hSee hs (Set.right_mem_Icc.mpr huv.le))
  have hSum : s-u+(v-s) = v-u := by ring
  simpa only [hSum] using affine_of_durations (f u) (f v) (f s) (u := s-u) (v := v-s)
    (by linarith) (hUV.trans hSum.symm) hUS hSV

private def affineFormula (c : Point × Point) (t : ℝ) : Point := t • c.1 + c.2

private theorem affineFormula_unique {c d : Point × Point} {x : ℝ}
    (h : affineFormula c =ᶠ[𝓝 x] affineFormula d) : c = d := by
  obtain ⟨ε,hε,hNear⟩ := Metric.mem_nhds_iff.mp h
  let y := x+ε/2
  have hy : y ∈ Metric.ball x ε := by
    rw [Metric.mem_ball,Real.dist_eq]
    change |x+ε/2-x| < ε
    rw [abs_of_nonneg (by linarith)]
    linarith
  have eqX := hNear (Metric.mem_ball_self hε)
  have eqY := hNear hy
  have hNe : y-x ≠ 0 := by dsimp [y]; linarith
  have firstX := congrArg Prod.fst eqX
  have firstY := congrArg Prod.fst eqY
  have secondX := congrArg Prod.snd eqX
  have secondY := congrArg Prod.snd eqY
  change x*c.1.1+c.2.1 = x*d.1.1+d.2.1 at firstX
  change y*c.1.1+c.2.1 = y*d.1.1+d.2.1 at firstY
  change x*c.1.2+c.2.2 = x*d.1.2+d.2.2 at secondX
  change y*c.1.2+c.2.2 = y*d.1.2+d.2.2 at secondY
  have hFirst : (y-x)*(c.1.1-d.1.1) = 0 := by linear_combination firstY-firstX
  have hSecond : (y-x)*(c.1.2-d.1.2) = 0 := by linear_combination secondY-secondX
  have hs₁ := sub_eq_zero.mp ((mul_eq_zero.mp hFirst).resolve_left hNe)
  have hs₂ := sub_eq_zero.mp ((mul_eq_zero.mp hSecond).resolve_left hNe)
  refine Prod.ext (Prod.ext hs₁ hs₂) (Prod.ext ?_ ?_)
  · rw [hs₁] at firstX
    exact add_left_cancel firstX
  · rw [hs₂] at secondX
    exact add_left_cancel secondX

private theorem linePoint_as_affine (a b : Point) (s t x : ℝ) :
    linePoint a b ((x-s)/(t-s)) =
      affineFormula ((t-s)⁻¹ • (b-a), a - (s*(t-s)⁻¹) • (b-a)) x := by
  apply Prod.ext
  · change (1-(x-s)/(t-s))*a.1+((x-s)/(t-s))*b.1 =
      x*((t-s)⁻¹*(b.1-a.1))+(a.1-(s*(t-s)⁻¹)*(b.1-a.1))
    rw [div_eq_mul_inv]
    ring
  · change (1-(x-s)/(t-s))*a.2+((x-s)/(t-s))*b.2 =
      x*((t-s)⁻¹*(b.2-a.2))+(a.2-(s*(t-s)⁻¹)*(b.2-a.2))
    rw [div_eq_mul_inv]
    ring

/-- Without an intervening vertex, a minimum-time route follows a straight segment. -/
theorem travel_visible_between_bends {P : Input n} (S : PolygonSides P R) (hLeft : S.LeftNeighborhood)
    {a b : Point} {T : ℝ} {f : ℝ → Point} (h : Travel R a b T f)
    (optimal : ∀ U w, Travel R a b U w → T ≤ U) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T)
    (hNonvertex : ∀ x ∈ Set.Ioo s t, ∀ v, f x ≠ P.pt v) : Sees R (f s) (f t) := by
  have hLocal (x : Set.Ioo s t) : ∃ c : Point × Point, f =ᶠ[𝓝 x.val] affineFormula c := by
    obtain ⟨u,v,_,hu,hv,_,hEq⟩ := travel_affine_near_nonvertex S hLeft h optimal
      ⟨hs.trans_lt x.2.1,x.2.2.trans_le ht⟩ (hNonvertex x x.2)
    have hNear : ∀ᶠ y in 𝓝 x.val, y ∈ Set.Ioo u v := isOpen_Ioo.mem_nhds ⟨hu,hv⟩
    exact ⟨_, hNear.mono fun y hy =>
      (hEq y ⟨hy.1.le,hy.2.le⟩).trans (linePoint_as_affine _ _ _ _ _)⟩
  obtain ⟨u,hu⟩ := exists_between hst
  obtain ⟨c,hInitial⟩ := hLocal ⟨u,hu⟩
  let U : Set ℝ := {x | f =ᶠ[𝓝 x] affineFormula c}
  let V : Set ℝ := {x | ∃ d ≠ c, f =ᶠ[𝓝 x] affineFormula d}
  have hU : IsOpen U := isOpen_iff_mem_nhds.mpr fun x hx =>
    (show f =ᶠ[𝓝 x] affineFormula c from hx).eventuallyEq_nhds
  have hV : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨d,hd,he⟩ := hx
    exact he.eventuallyEq_nhds.mono fun _ hNear => ⟨d,hd,hNear⟩
  have hDisj : Disjoint U V := Set.disjoint_left.mpr fun _ hX ⟨d,hd,hY⟩ =>
    hd (affineFormula_unique (hY.symm.trans hX))
  have hCover : Set.Ioo s t ⊆ U ∪ V := by
    intro x hx
    obtain ⟨d,hd⟩ := hLocal ⟨x,hx⟩
    by_cases he : d = c
    · subst d
      exact Or.inl hd
    · exact Or.inr ⟨d,he,hd⟩
  have hSub : Set.Ioo s t ⊆ U := by
    rcases isPreconnected_Ioo.subset_or_subset hU hV hDisj hCover with h | h
    · exact h
    · exact ((Set.disjoint_left.mp hDisj) hInitial (h hu)).elim
  have hInside : Set.EqOn f (affineFormula c) (Set.Ioo s t) := by
    intro x hx
    exact (show f =ᶠ[𝓝 x] affineFormula c from hSub hx).eq_of_nhds
  have hClosed : IsClosed {x | f x = affineFormula c x} := by
    apply isClosed_eq h.continuous
    unfold affineFormula
    fun_prop
  have hFull : Set.EqOn f (affineFormula c) (Set.Icc s t) := by
    rw [← closure_Ioo hst.ne]
    exact closure_minimal hInside hClosed
  intro p hp
  obtain ⟨r,q,hr,hq,hSum,rfl⟩ := hp
  let w := r*s+q*t
  have hW : w ∈ Set.Icc s t := by
    refine ⟨?_,?_⟩
    · calc
        s = r*s+q*s := by rw [← add_mul,hSum,one_mul]
        _ ≤ w := add_le_add le_rfl (mul_le_mul_of_nonneg_left hst.le hq)
    · calc
        w ≤ r*t+q*t := add_le_add (mul_le_mul_of_nonneg_left hst.le hr) le_rfl
        _ = t := by rw [← add_mul,hSum,one_mul]
  have hEq : r • f s + q • f t = f w := by
    rw [hFull (Set.left_mem_Icc.mpr hst.le),hFull (Set.right_mem_Icc.mpr hst.le),hFull hW]
    apply Prod.ext
    · change r*(s*c.1.1+c.2.1)+q*(t*c.1.1+c.2.1) = (r*s+q*t)*c.1.1+c.2.1
      rw [show r = 1-q from by linarith]
      ring
    · change r*(s*c.1.2+c.2.2)+q*(t*c.1.2+c.2.2) = (r*s+q*t)*c.1.2+c.2.2
      rw [show r = 1-q from by linarith]
      ring
  rw [hEq]
  exact h.stays w

/-- A minimum-time route between vertices can be read as a vertex walk of the same length. -/
theorem vertexWalk_of_minimum_travel {P : Input n} (S : PolygonSides P R) (hLeft : S.LeftNeighborhood)
    {a b : Fin n} {T : ℝ} {f : ℝ → Point} (h : Travel R (P.pt a) (P.pt b) T f)
    (optimal : ∀ U w, Travel R (P.pt a) (P.pt b) U w → T ≤ U) :
    ∃ path, VertexWalk P R a b path ∧ walkDistance P a path = T := by
  classical
  let B : Set ℝ := {t | t ∈ Set.Icc 0 T ∧ f t ∈ Set.range P.pt}
  have hImage : f '' B ⊆ Set.range P.pt := by
    rintro _ ⟨t,ht,rfl⟩
    exact ht.2
  have hFinite : B.Finite := ((Set.finite_range P.pt).subset hImage).of_finite_image
    (h.injectiveOn_time optimal |>.mono (fun _ ht => ht.1))
  let between (s t : ℝ) := hFinite.toFinset.filter fun u => u ∈ Set.Ioo s t
  have hMem (u s t : ℝ) : u ∈ between s t ↔ u ∈ B ∧ u ∈ Set.Ioo s t := by simp [between]
  have hSmaller (s t u v w : ℝ) (hs : s ≤ u) (ht : v ≤ t) (hw : w ∈ between s t)
      (hw' : w ∉ Set.Ioo u v) : (between u v).card < (between s t).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
    · intro x hx
      obtain ⟨hB,hx⟩ := (hMem x u v).mp hx
      exact (hMem x s t).mpr ⟨hB,hs.trans_lt hx.1,hx.2.trans_le ht⟩
    · intro he
      exact hw' ((hMem w u v).mp (he.symm ▸ hw)).2
  have hSubpath (count : ℕ) : ∀ {s t : ℝ} {p q : Fin n}, (between s t).card = count →
      0 ≤ s → s ≤ t → t ≤ T → f s = P.pt p → f t = P.pt q →
      ∃ path, VertexWalk P R p q path ∧ walkDistance P p path = t-s := by
    induction count using Nat.strong_induction_on with
    | ind count ih =>
      intro s t p q hCount hs hst ht hP hQ
      rcases lt_or_eq_of_le hst with hLt | rfl
      · by_cases hBend : ∃ u ∈ Set.Ioo s t, f u ∈ Set.range P.pt
        · obtain ⟨u,hu,⟨r,hr⟩⟩ := hBend
          have hU : u ∈ between s t := (hMem u s t).mpr ⟨⟨⟨hs.trans hu.1.le,hu.2.le.trans ht⟩,⟨r,hr⟩⟩,hu⟩
          have hSmaller₁ : (between s u).card < count := hCount ▸
            hSmaller s t s u u le_rfl hu.2.le hU (by simp)
          have hSmaller₂ : (between u t).card < count := hCount ▸
            hSmaller s t u t u hu.1.le le_rfl hU (by simp)
          obtain ⟨left,hLeftPath,hLeftDist⟩ := ih _ hSmaller₁ rfl hs hu.1.le (hu.2.le.trans ht) hP hr.symm
          obtain ⟨right,hRightPath,hRightDist⟩ := ih _ hSmaller₂ rfl (hs.trans hu.1.le) hu.2.le ht hr.symm hQ
          refine ⟨left++right,hLeftPath.append hRightPath,?_⟩
          rw [walkDistance_append hLeftPath,hLeftDist,hRightDist]
          ring
        · have hNonVertex (u : ℝ) (hu : u ∈ Set.Ioo s t) (r : Fin n) : f u ≠ P.pt r :=
            fun he => hBend ⟨u,hu,r,he.symm⟩
          have hSee := travel_visible_between_bends S hLeft h optimal hs hLt ht hNonVertex
          have hLen := h.distance_eq_duration_of_visible optimal hs hLt.le ht hSee
          rw [hP,hQ] at hSee hLen
          exact ⟨[q],.cons hSee (.nil _),by simpa [walkDistance] using hLen⟩
      · have he : p = q := P.distinct (hP.symm.trans hQ)
        subst q
        exact ⟨[],.nil _,by simp [walkDistance]⟩
  obtain ⟨path,hPath,hLen⟩ := hSubpath _ rfl le_rfl h.time_nonneg le_rfl h.starts h.arrivesAt
  exact ⟨path,hPath,by simpa using hLen⟩

theorem RootPaths.pointOptimal_of_compact {P : Input n} {root : Fin n} (F : RootPaths P R root)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R) : F.PointOptimal := by
  intro target ys hWalk
  have hRoot : P.pt root ∈ R := by
    simpa only [S.closed.closure_eq] using frontier_subset_closure (S.vertices root)
  obtain ⟨f,hTravel⟩ := travel_of_pointWalk hWalk hRoot
  obtain ⟨T,g,hMin,optimal⟩ := travel_exists_minimum hCompact hTravel
  obtain ⟨path,hPath,hLength⟩ := vertexWalk_of_minimum_travel S hLeft hMin optimal
  refine (F.shortest target path hPath).trans ?_
  rw [hLength]
  exact optimal _ _ hTravel

theorem RootPaths.geometrically_noncrossing_of_compact {P : Input n} {root : Fin n} (F : RootPaths P R root)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    (hGP : Projection.GeneralPosition P) {a b c d : Fin n} (ab : F.TreeEdge a b) (cd : F.TreeEdge c d) :
    ¬ VisibilityTest.Crosses (P.pt a) (P.pt b) (P.pt c) (P.pt d) :=
  F.geometrically_noncrossing S hGP (F.pointOptimal_of_compact S hLeft hCompact) ab cd

end
end ConvexLean.PolygonVisibility.ParentJournal
