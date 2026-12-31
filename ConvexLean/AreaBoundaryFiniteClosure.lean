import ConvexLean.AreaBoundaryClosure
import ConvexLean.AreaBoundaryOrdinate
import ConvexLean.AreaBridgeCharge
import ConvexLean.FiniteStability

/-! Extend computed open-strip boundary slices to the exceptional ordinates. -/
namespace ConvexLean.AreaEnvelope

open AreaBuckets (StrictSupport)
open Filter Topology

noncomputable section

private def ordinateLerp (a b : Point) (t : ℝ) : Point :=
  ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2)

private theorem ordinateLerp_continuous (a b : Point) : Continuous (ordinateLerp a b) := by
  unfold ordinateLerp
  fun_prop

private theorem ordinateLerp_zero (a b : Point) : ordinateLerp a b 0 = a := by simp [ordinateLerp]
private theorem ordinateLerp_one (a b : Point) : ordinateLerp a b 1 = b := by simp [ordinateLerp]

private theorem ordinateLerp_mem {A : Set Point} (hA : Convex ℝ A) {a b : Point} (ha : a ∈ A) (hb : b ∈ A)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) : ordinateLerp a b t ∈ A :=
  hA ha hb (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

private theorem ordinateLerp_open {lo hi : Option ℝ} {a b : Point} {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (ha : afterOrdinate lo a.2 ∧ beforeOrdinate hi a.2)
    (hb : atOrAfterOrdinate lo b.2 ∧ WithinEnd hi b.2) :
    afterOrdinate lo (ordinateLerp a b t).2 ∧ beforeOrdinate hi (ordinateLerp a b t).2 := by
  have hOne : 0 < 1 - t := sub_pos.mpr ht.2
  constructor
  · intro z hz
    have hL := mul_pos hOne (sub_pos.mpr (ha.1 z hz))
    have hR := mul_nonneg ht.1.le (sub_nonneg.mpr (hb.1 z hz))
    change z < (1 - t) * a.2 + t * b.2
    nlinarith only [hL, hR]
  · intro z hz
    have hLe : b.2 ≤ z := by simpa [WithinEnd, hz] using hb.2
    have hL := mul_pos hOne (sub_pos.mpr (ha.2 z hz))
    have hR := mul_nonneg ht.1.le (sub_nonneg.mpr hLe)
    change (1 - t) * a.2 + t * b.2 < z
    nlinarith only [hL, hR]

private theorem eventually_lerp_ordinary (bad : Finset ℝ) (a b : Point) (hY : a.2 ≠ b.2) (t : ℝ) :
    ∀ᶠ u in 𝓝[<] t, (ordinateLerp a b u).2 ∉ bad := by
  have hInj : Function.Injective fun u : ℝ => (ordinateLerp a b u).2 := by
    intro u v e
    have hProd : (u-v) * (b.2-a.2) = 0 := by
      change (1-u)*a.2+u*b.2 = (1-v)*a.2+v*b.2 at e
      linear_combination e
    exact sub_eq_zero.mp ((mul_eq_zero.mp hProd).resolve_right (sub_ne_zero.mpr (Ne.symm hY)))
  have hContinuous : Continuous (fun u : ℝ => (ordinateLerp a b u).2) := continuous_snd.comp (ordinateLerp_continuous a b)
  have h := finite_eventually bad (fun e u => (ordinateLerp a b u).2 ≠ e) (fun e _ => by
    by_cases he : (ordinateLerp a b t).2 = e
    · filter_upwards [self_mem_nhdsWithin (s := Set.Iio t)] with u hu huEq
      exact hu.ne (hInj (huEq.trans he.symm))
    · have hOpen : IsOpen {u : ℝ | (ordinateLerp a b u).2 ≠ e} := isOpen_ne_fun hContinuous continuous_const
      exact Filter.Eventually.filter_mono nhdsWithin_le_nhds (hOpen.mem_nhds he))
  filter_upwards [h] with u hu he
  exact hu _ he rfl

private theorem strictSupport_open {S : Set Lift} (hFinite : S.Finite) (a : Lift) :
    IsOpen {q : Point | StrictSupport S a q} := by
  classical
  let others : (S \ {a}).Finite := hFinite.subset Set.sdiff_subset
  let D := others.toFinset
  have he : {q : Point | StrictSupport S a q} = ⋂ w ∈ D, {q : Point | value q w < value q a} := by
    ext q
    simp [D, StrictSupport]
  rw [he]
  apply isOpen_biInter_finset
  intro w _
  exact isOpen_lt (by unfold value; fun_prop) (by unfold value; fun_prop)

private def strictPieceRegion {V : Type*} (p : BoundaryPiece V) : Set Point :=
  {q | beforeOrdinate p.endsAt q.2 ∧
    (∀ w, p.west = some w → w.line.eval q.2 < q.1) ∧
    (∀ e, p.east = some e → q.1 < e.line.eval q.2)}

private theorem strictPieceRegion_open {V : Type*} (p : BoundaryPiece V) : IsOpen (strictPieceRegion p) := by
  have hTop : IsOpen {q : Point | beforeOrdinate p.endsAt q.2} := by
    cases h : p.endsAt with
    | none => simp [beforeOrdinate]
    | some z =>
      have ho : IsOpen {q : Point | q.2 < z} := isOpen_lt continuous_snd continuous_const
      simpa [h, beforeOrdinate] using ho
  have hWest : IsOpen {q : Point | ∀ w, p.west = some w → w.line.eval q.2 < q.1} := by
    cases h : p.west with
    | none => simp
    | some w =>
      have hC : Continuous (fun q : Point => w.line.eval q.2) := by unfold AffineLine.eval; fun_prop
      simpa [h] using isOpen_lt hC continuous_fst
  have hEast : IsOpen {q : Point | ∀ e, p.east = some e → q.1 < e.line.eval q.2} := by
    cases h : p.east with
    | none => simp
    | some e =>
      have hC : Continuous (fun q : Point => e.line.eval q.2) := by unfold AffineLine.eval; fun_prop
      simpa [h] using isOpen_lt continuous_fst hC
  exact hTop.inter (hWest.inter hEast)

private theorem strictPieceRegion_allows {V : Type*} {p : BoundaryPiece V} {q : Point} (hq : q ∈ strictPieceRegion p) :
    p.allows q.2 q.1 := by
  constructor
  · cases h : p.endsAt with
    | none => simp [WithinEnd]
    | some z => simpa [WithinEnd, h] using (hq.1 z h).le
  · constructor
    · cases h : p.west with
      | none => simp [BoundaryPiece.westAllows, h]
      | some w => simpa [BoundaryPiece.westAllows, h] using (hq.2.1 w h).le
    · cases h : p.east with
      | none => simp [BoundaryPiece.eastAllows, h]
      | some e => simpa [BoundaryPiece.eastAllows, h] using (hq.2.2 e h).le

private theorem strictPieceRegion_lerp {V : Type*} {p : BoundaryPiece V} {a b : Point} (ha : a ∈ strictPieceRegion p)
    (hb : p.allows b.2 b.1) {t : ℝ} (ht : t ∈ Set.Ico 0 1) : ordinateLerp a b t ∈ strictPieceRegion p := by
  have hOne : 0 < 1 - t := sub_pos.mpr ht.2
  have hAffine (line : AffineLine) : line.eval (ordinateLerp a b t).2 = (1-t) * line.eval a.2 + t * line.eval b.2 := by
    simp only [ordinateLerp, AffineLine.eval]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have hLe : b.2 ≤ z := by simpa [WithinEnd, hz] using hb.1
    have hL := mul_pos hOne (sub_pos.mpr (ha.1 z hz))
    have hR := mul_nonneg ht.1 (sub_nonneg.mpr hLe)
    change (1 - t) * a.2 + t * b.2 < z
    nlinarith only [hL, hR]
  · intro w hw
    have hLe : w.line.eval b.2 ≤ b.1 := by simpa [BoundaryPiece.westAllows, hw] using hb.2.1
    have hL := mul_pos hOne (sub_pos.mpr (ha.2.1 w hw))
    have hR := mul_nonneg ht.1 (sub_nonneg.mpr hLe)
    rw [hAffine]
    change _ < (1 - t) * a.1 + t * b.1
    linarith only [hL, hR]
  · intro e he
    have hLe : b.1 ≤ e.line.eval b.2 := by simpa [BoundaryPiece.eastAllows, he] using hb.2.2
    have hL := mul_pos hOne (sub_pos.mpr (ha.2.2 e he))
    have hR := mul_nonneg ht.1 (sub_nonneg.mpr hLe)
    rw [hAffine]
    change (1 - t) * a.1 + t * b.1 < _
    linarith only [hL, hR]

def upperOptimal (S : Set Lift) (a : Lift) (q : Point) : Prop :=
  ∀ w ∈ S, value q w ≤ value q a

private theorem optimal_closed (S : Set Lift) (a : Lift) : IsClosed {q | upperOptimal S a q} := by
  have h : {q | upperOptimal S a q} = Cell Set.univ S a := by ext q; simp [upperOptimal, Cell]
  rw [h]
  exact cell_closed isClosed_univ S a

private theorem optimal_convex (S : Set Lift) (a : Lift) : Convex ℝ {q | upperOptimal S a q} := by
  have h : {q | upperOptimal S a q} = Cell Set.univ S a := by ext q; simp [upperOptimal, Cell]
  rw [h]
  exact cell_convex convex_univ S a

private theorem optimum_of_strict {S : Set Lift} {a : Lift} {q : Point} (h : StrictSupport S a q) : upperOptimal S a q := by
  intro w hw
  by_cases he : w = a
  · rw [he]
  · exact (h w hw he).le

private def shiftHoriz (q : Point) (d : ℝ) : Point := (q.1 + d, q.2)

private theorem horizontal_optima_strict {S : Set Lift} {a : Lift} {q : Point}
    (hX : Set.InjOn (fun z : Lift => z.1.1) S) (ha : a ∈ S) {d : ℝ} (hd : 0 < d)
    (hLeft : upperOptimal S a (shiftHoriz q (-d))) (hRight : upperOptimal S a (shiftHoriz q d)) : StrictSupport S a q := by
  intro w hw hNe
  have hDiff : w.1.1 ≠ a.1.1 := fun he => hNe (hX hw ha he)
  by_contra! hBad
  rcases lt_or_gt_of_ne hDiff with h | h
  · have hMul := mul_pos hd (sub_pos.mpr h)
    have hL := hLeft w hw
    simp only [shiftHoriz, value] at hL hBad
    nlinarith only [hL, hBad, hMul]
  · have hMul := mul_pos hd (sub_pos.mpr h)
    have hR := hRight w hw
    simp only [shiftHoriz, value] at hR hBad
    nlinarith only [hR, hBad, hMul]

private theorem lerp_prefix_optimal {S : Set Lift} {a : Lift} {p q : Point}
    (hp : upperOptimal S a p) {z : ℝ} (hz : 0 < z) (hAt : upperOptimal S a (ordinateLerp p q z))
    {t : ℝ} (ht : t ∈ Set.Icc 0 z) : upperOptimal S a (ordinateLerp p q t) := by
  have hFrac : t / z ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 hz.le, (div_le_one hz).mpr ht.2⟩
  have he : ordinateLerp p (ordinateLerp p q z) (t / z) = ordinateLerp p q t := by
    ext <;> simp only [ordinateLerp] <;> field_simp [hz.ne'] <;> ring
  exact he ▸ ordinateLerp_mem (optimal_convex S a) hp hAt hFrac

theorem boundaryPiece_exact_finitelyExceptional {V : Type*} (lift : V → Lift) (S : Set Lift) (i : V)
    (hFinite : S.Finite) (hX : Set.InjOn (fun z : Lift => z.1.1) S) (hi : lift i ∈ S)
    (hLift : Function.Injective lift) (bad : Finset ℝ) (low : Option ℝ) (p : BoundaryPiece V)
    (middle q : Point) (hMidLo : afterOrdinate low middle.2) (hMidEnd : beforeOrdinate p.endsAt middle.2)
    (hMidOrd : middle.2 ∉ bad) (hMid : StrictSupport S (lift i) middle)
    (hQlo : atOrAfterOrdinate low q.2) (hQhi : WithinEnd p.endsAt q.2)
    (hOrdinary : ∀ y, afterOrdinate low y → beforeOrdinate p.endsAt y → y ∉ bad →
      (∃ x, upperOptimal S (lift i) (x, y)) → BoundarySlice lift S i p y) :
    p.allows q.2 q.1 ↔ upperOptimal S (lift i) q := by
  have hMidOpt := optimum_of_strict hMid
  have hSample := hOrdinary middle.2 hMidLo hMidEnd hMidOrd ⟨middle.1, by simpa using hMidOpt⟩
  by_cases hEqual : middle.2 = q.2
  · rw [← hEqual]
    simpa only [hEqual, Prod.mk.eta, upperOptimal] using hSample.exactAt q.1
  have hInside : middle ∈ strictPieceRegion p := by
    have h := hSample.strictAllows_of_support lift hLift (by simpa using hMid)
    exact ⟨hMidEnd, h.2⟩
  let path := ordinateLerp middle q
  have hCont : Continuous path := ordinateLerp_continuous _ _
  have hOpen (t : ℝ) (ht : t ∈ Set.Ioo 0 1) :=
    ordinateLerp_open ht ⟨hMidLo, hMidEnd⟩ ⟨hQlo, hQhi⟩
  have hBefore (t : ℝ) (ht : 0 < t) : ∀ᶠ u in 𝓝[<] t, u ∈ Set.Ioo 0 t := by
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds (Ioi_mem_nhds ht), self_mem_nhdsWithin (s := Set.Iio t)]
      with u hu hu' using ⟨hu, hu'⟩
  constructor
  · intro hQ
    let times := Set.Icc (0 : ℝ) 1 ∩ path ⁻¹' {z | upperOptimal S (lift i) z}
    have hCompact : IsCompact times := isCompact_Icc.inter_right ((optimal_closed S (lift i)).preimage hCont)
    have hNonempty : times.Nonempty := ⟨0, ⟨⟨le_rfl, zero_le_one⟩, by simpa [path, ordinateLerp_zero] using hMidOpt⟩⟩
    obtain ⟨stop, hStop, hMax⟩ := hCompact.exists_isMaxOn hNonempty continuous_id.continuousOn
    have hs : stop ∈ Set.Icc (0 : ℝ) 1 := hStop.1
    have hsOpt : upperOptimal S (lift i) (path stop) := hStop.2
    by_cases hent : stop = 1
    · simpa only [hent, path, ordinateLerp_one] using hsOpt
    have hsTop : stop < 1 := hs.2.lt_of_ne hent
    have hStrict : StrictSupport S (lift i) (path stop) := by
      rcases hs.1.eq_or_lt with hZero | hPos
      · simpa only [← hZero, path, ordinateLerp_zero] using hMid
      have hPiece : path stop ∈ strictPieceRegion p := strictPieceRegion_lerp hInside hQ ⟨hs.1, hsTop⟩
      have hShiftCont : Continuous (fun d : ℝ => shiftHoriz (path stop) d) := by unfold shiftHoriz; fun_prop
      have hShiftOpen := (strictPieceRegion_open p).preimage hShiftCont
      have hShiftZero : (0 : ℝ) ∈ (fun d => shiftHoriz (path stop) d) ⁻¹' strictPieceRegion p := by
        simpa [shiftHoriz] using hPiece
      obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (hShiftOpen.mem_nhds hShiftZero)
      let d := ε / 2
      have hd : 0 < d := half_pos hε
      have hLeft : -d ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hd]
        exact half_lt_self hε
      have hRight : d ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hd]
        exact half_lt_self hε
      have hShift (z : ℝ) (hz : shiftHoriz (path stop) z ∈ strictPieceRegion p) :
          upperOptimal S (lift i) (shiftHoriz (path stop) z) := by
        let probe := fun t => shiftHoriz (path t) z
        have hProbe : Continuous probe := by unfold probe shiftHoriz; fun_prop
        have hLocal : ∀ᶠ u in 𝓝[<] stop, probe u ∈ strictPieceRegion p :=
          hProbe.continuousAt.continuousWithinAt.eventually ((strictPieceRegion_open p).mem_nhds hz)
        have hEventually : ∀ᶠ u in 𝓝[<] stop, probe u ∈ {w | upperOptimal S (lift i) w} := by
          filter_upwards [hLocal, hBefore stop hPos, eventually_lerp_ordinary bad middle q hEqual stop] with u hu hTime hGood
          have hU : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hTime.1, hTime.2.trans hsTop⟩
          obtain ⟨hLo, hHi⟩ := hOpen u hU
          have hOpt := lerp_prefix_optimal hMidOpt hPos hsOpt ⟨hTime.1.le, hTime.2.le⟩
          have hSlice := hOrdinary (path u).2 hLo hHi hGood ⟨(path u).1, by simpa using hOpt⟩
          exact (hSlice.exactAt (probe u).1).mp (strictPieceRegion_allows hu)
        exact (optimal_closed S (lift i)).mem_of_tendsto hProbe.continuousAt.continuousWithinAt hEventually
      exact horizontal_optima_strict hX hi hd (hShift (-d) (hBall hLeft)) (hShift d (hBall hRight))
    have hOpenTime := (strictSupport_open hFinite (lift i)).preimage hCont
    obtain ⟨δ, hδ, hNear⟩ := Metric.mem_nhds_iff.mp (hOpenTime.mem_nhds hStrict)
    let next := stop + min δ (1 - stop) / 2
    have hPos : 0 < min δ (1 - stop) := lt_min hδ (sub_pos.mpr hsTop)
    have hGrow : stop < next := by dsimp [next]; linarith
    have hDist : next ∈ Metric.ball stop δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hGrow)]
      dsimp [next]
      linarith only [hPos, min_le_left δ (1 - stop)]
    have hRange : next ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨hs.1.trans hGrow.le, ?_⟩
      dsimp [next]
      linarith only [hsTop, min_le_right δ (1 - stop)]
    exact (not_lt_of_ge (hMax (show next ∈ times from ⟨hRange, optimum_of_strict (hNear hDist)⟩)) hGrow).elim
  · intro hQ
    have hEventually : ∀ᶠ t in 𝓝[<] (1 : ℝ), path t ∈ {z | p.allows z.2 z.1} := by
      filter_upwards [hBefore 1 zero_lt_one, eventually_lerp_ordinary bad middle q hEqual 1] with t ht hGood
      obtain ⟨hLo, hHi⟩ := hOpen t ht
      have hOpt := ordinateLerp_mem (optimal_convex S (lift i)) hMidOpt hQ ⟨ht.1.le, ht.2.le⟩
      have hSlice := hOrdinary (path t).2 hLo hHi hGood ⟨(path t).1, by simpa using hOpt⟩
      exact (hSlice.exactAt (path t).1).mpr hOpt
    have h := (boundaryPiece_region_closed p).mem_of_tendsto hCont.continuousAt.continuousWithinAt hEventually
    change p.allows (path 1).2 (path 1).1 at h
    simpa only [path, ordinateLerp_one] using h

private theorem eventually_after_before (lo hi : Option ℝ) {y : ℝ}
    (hLo : afterOrdinate lo y) (hHi : beforeOrdinate hi y) :
    ∀ᶠ z in 𝓝 y, afterOrdinate lo z ∧ beforeOrdinate hi z := by
  have heLo : ∀ᶠ z in 𝓝 y, afterOrdinate lo z := by
    cases h : lo with
    | none => simp [afterOrdinate]
    | some a =>
      have he : ∀ᶠ z in 𝓝 y, a < z := Ioi_mem_nhds (hLo a h)
      simpa [afterOrdinate] using he
  have heHi : ∀ᶠ z in 𝓝 y, beforeOrdinate hi z := by
    cases h : hi with
    | none => simp [beforeOrdinate]
    | some b =>
      have he : ∀ᶠ z in 𝓝 y, z < b := Iio_mem_nhds (hHi b h)
      simpa [beforeOrdinate] using he
  exact heLo.and heHi

private theorem affineLine_agree_of_two (a b : AffineLine) {y z : ℝ} (hne : y ≠ z)
    (hy : a.eval y = b.eval y) (hz : a.eval z = b.eval z) (t : ℝ) : a.eval t = b.eval t := by
  have hm : (a.slope - b.slope) * (y - z) = 0 := by
    simp only [AffineLine.eval] at hy hz
    linear_combination hy - hz
  have hs := sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr hne))
  have hi : a.intercept = b.intercept := by simpa [AffineLine.eval, hs] using hy
  simp [AffineLine.eval, hs, hi]

private theorem strict_ordinary_near_sample (S : Set Lift) (a : Lift) (hFinite : S.Finite)
    (bad : Finset ℝ) (low high : Option ℝ) (middle : Point) (hMidLo : afterOrdinate low middle.2)
    (hMidEnd : beforeOrdinate high middle.2) (hMid : StrictSupport S a middle) :
    ∀ᶠ t in 𝓝[<] middle.2, t < middle.2 ∧ t ∉ bad ∧
      (afterOrdinate low t ∧ beforeOrdinate high t) ∧ StrictSupport S a (middle.1,t) := by
  have hOpen := (strictSupport_open hFinite a).preimage (show Continuous (fun t : ℝ => (middle.1,t)) by fun_prop)
  have hStrict : ∀ᶠ t in 𝓝 middle.2, StrictSupport S a (middle.1,t) := hOpen.mem_nhds (by simpa using hMid)
  have hAvoid : ∀ᶠ t in 𝓝[<] middle.2, t ∉ bad := by
    simpa [ordinateLerp] using eventually_lerp_ordinary bad (middle.1,0) (middle.1,1) (by norm_num) middle.2
  filter_upwards [self_mem_nhdsWithin (s := Set.Iio middle.2), hAvoid,
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (eventually_after_before low high hMidLo hMidEnd),
    Filter.Eventually.filter_mono nhdsWithin_le_nhds hStrict] with t ht ht' hBounds hOpt
  exact ⟨ht, ht', hBounds, hOpt⟩

theorem exists_ordinary_strict_support {S : Set Lift} {a : Lift} (hFinite : S.Finite) (bad : Finset ℝ)
    (h : ∃ q, StrictSupport S a q) : ∃ q : Point, q.2 ∉ bad ∧ StrictSupport S a q := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨t, _, hOrd, _, hStrict⟩ := (strict_ordinary_near_sample S a hFinite bad none none q
    (by simp [afterOrdinate]) (by simp [beforeOrdinate]) hq).exists
  exact ⟨(q.1,t), hOrd, hStrict⟩

theorem boundaryPiece_slice_finitelyExceptional {V : Type*} (lift : V → Lift) (S : Set Lift) (i : V)
    (hFinite : S.Finite) (hX : Set.InjOn (fun z : Lift => z.1.1) S) (hi : lift i ∈ S)
    (hLift : Function.Injective lift) (bad : Finset ℝ) (low : Option ℝ) (p : BoundaryPiece V)
    (middle : Point) (hMidLo : afterOrdinate low middle.2) (hMidEnd : beforeOrdinate p.endsAt middle.2)
    (hMidOrd : middle.2 ∉ bad) (hMid : StrictSupport S (lift i) middle)
    (hOrdinary : ∀ y, afterOrdinate low y → beforeOrdinate p.endsAt y → y ∉ bad →
      (∃ x, upperOptimal S (lift i) (x, y)) → BoundarySlice lift S i p y)
    {y : ℝ} (hLow : atOrAfterOrdinate low y) (hEnd : WithinEnd p.endsAt y) : BoundarySlice lift S i p y := by
  have hMiddle := hOrdinary middle.2 hMidLo hMidEnd hMidOrd ⟨middle.1, by simpa using optimum_of_strict hMid⟩
  obtain ⟨t, ht, hGood, hBounds, hOpt⟩ := (strict_ordinary_near_sample S (lift i) hFinite bad low p.endsAt middle
    hMidLo hMidEnd hMid).exists
  have hOther := hOrdinary t hBounds.1 hBounds.2 hGood ⟨middle.1, optimum_of_strict hOpt⟩
  have hTie (bound : BoundaryLimit V) (hIn : lift bound.neighbor ∈ S) (hNe : bound.neighbor ≠ i)
      (hm : value (bound.line.eval middle.2, middle.2) (lift bound.neighbor) = value (bound.line.eval middle.2, middle.2) (lift i))
      (htie : value (bound.line.eval t, t) (lift bound.neighbor) = value (bound.line.eval t, t) (lift i)) :
      value (bound.line.eval y, y) (lift bound.neighbor) = value (bound.line.eval y, y) (lift i) := by
    have hSlope : (lift i).1.1 ≠ (lift bound.neighbor).1.1 := fun he => hNe (hLift (hX hi hIn he).symm)
    have he := affineLine_agree_of_two bound.line (bridgeLine (lift i) (lift bound.neighbor)) ht.ne'
      (bridgeLine_unique _ _ hSlope hm.symm) (bridgeLine_unique _ _ hSlope htie.symm) y
    rw [he]
    exact (bridgeLine_tie _ _ hSlope y).symm
  refine ⟨fun x => boundaryPiece_exact_finitelyExceptional lift S i hFinite hX hi hLift bad low p middle (x,y)
    hMidLo hMidEnd hMidOrd hMid hLow hEnd hOrdinary, ?_, ?_⟩
  · intro bound hb
    obtain ⟨hne, hin, hm⟩ := hMiddle.westLabel bound hb
    exact ⟨hne, hin, hTie bound hin hne hm (hOther.westLabel bound hb).2.2⟩
  · intro bound hb
    obtain ⟨hne, hin, hm⟩ := hMiddle.eastLabel bound hb
    exact ⟨hne, hin, hTie bound hin hne hm (hOther.eastLabel bound hb).2.2⟩

private theorem label_optimal_at_strict_slice {V : Type*} (lift : V → Lift) (S : Set Lift) (i : V)
    (hLift : Function.Injective lift) (p : BoundaryPiece V) (x y : ℝ) (slice : BoundarySlice lift S i p y)
    (hStrict : StrictSupport S (lift i) (x, y)) (bound : BoundaryLimit V)
    (hLabel : p.west = some bound ∨ p.east = some bound) :
    upperOptimal S (lift i) (bound.line.eval y, y) := by
  have hInside := slice.strictAllows_of_support lift hLift hStrict
  apply (slice.exactAt _).mp
  rcases hLabel with hWest | hEast
  · refine ⟨hInside.1, by simp [BoundaryPiece.westAllows, hWest], ?_⟩
    cases he : p.east with
    | none => simp [BoundaryPiece.eastAllows, he]
    | some e =>
      have hLt := (hInside.2.1 bound hWest).trans (hInside.2.2 e he)
      simpa [BoundaryPiece.eastAllows, he] using hLt.le
  · refine ⟨hInside.1, ?_, by simp [BoundaryPiece.eastAllows, hEast]⟩
    cases hw : p.west with
    | none => simp [BoundaryPiece.westAllows, hw]
    | some w =>
      have hLt := (hInside.2.1 w hw).trans (hInside.2.2 bound hEast)
      simpa [BoundaryPiece.westAllows, hw] using hLt.le

theorem boundaryPiece_labels_finitelyExceptional {V : Type*} (lift : V → Lift) (S : Set Lift) (i : V)
    (hFinite : S.Finite) (hX : Set.InjOn (fun z : Lift => z.1.1) S) (hi : lift i ∈ S)
    (hLift : Function.Injective lift) (bad : Finset ℝ) (low : Option ℝ) (p : BoundaryPiece V)
    (middle : Point) (hMidLo : afterOrdinate low middle.2) (hMidEnd : beforeOrdinate p.endsAt middle.2)
    (hMidOrd : middle.2 ∉ bad) (hMid : StrictSupport S (lift i) middle)
    (hOrdinary : ∀ y, afterOrdinate low y → beforeOrdinate p.endsAt y → y ∉ bad →
      (∃ x, upperOptimal S (lift i) (x, y)) → BoundarySlice lift S i p y)
    (hTurn : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, u ≠ v → u ≠ w → v ≠ w → orient u.1 v.1 w.1 ≠ 0)
    (bound : BoundaryLimit V) (hLabel : p.west = some bound ∨ p.east = some bound) :
    bound.neighbor ≠ i ∧ lift bound.neighbor ∈ S ∧ UpperHullEdge S (lift i) (lift bound.neighbor) := by
  have hMiddle := hOrdinary middle.2 hMidLo hMidEnd hMidOrd ⟨middle.1, by simpa using optimum_of_strict hMid⟩
  obtain ⟨t, ht, hGood, hBounds, hOpt⟩ := (strict_ordinary_near_sample S (lift i) hFinite bad low p.endsAt middle
    hMidLo hMidEnd hMid).exists
  have hOther := hOrdinary t hBounds.1 hBounds.2 hGood ⟨middle.1, optimum_of_strict hOpt⟩
  have hLabelAt (y : ℝ) (slice : BoundarySlice lift S i p y) :=
    hLabel.elim (slice.westLabel bound) (slice.eastLabel bound)
  obtain ⟨hne, hin, hm⟩ := hLabelAt middle.2 hMiddle
  have hx : (lift i).1.1 ≠ (lift bound.neighbor).1.1 := fun he => hne (hLift (hX hi hin he).symm)
  have hNe : lift i ≠ lift bound.neighbor := fun he => hx (congrArg (fun z : Lift => z.1.1) he)
  have hAt (y : ℝ) (slice : BoundarySlice lift S i p y) (hStrict : StrictSupport S (lift i) (middle.1,y)) :
      upperOptimal S (lift i) ((bridgeLine (lift i) (lift bound.neighbor)).eval y, y) := by
    have he := bridgeLine_unique _ _ hx (hLabelAt y slice).2.2.symm
    rw [← he]
    exact label_optimal_at_strict_slice lift S i hLift p middle.1 y slice hStrict bound hLabel
  exact ⟨hne, hin, upperHullEdge_of_bridge_interval hx
    (fun w hw hU hV => hTurn _ hi _ hin w hw hNe hU.symm hV.symm) ht (hAt t hOther hOpt)
      (hAt middle.2 hMiddle (by simpa using hMid))⟩

end
end ConvexLean.AreaEnvelope
