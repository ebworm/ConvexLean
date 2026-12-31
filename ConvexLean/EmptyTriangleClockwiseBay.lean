import ConvexLean.EmptyTriangleClockwiseTiming

namespace ConvexLean.EmptyTriangleClockwiseIndex

open EmptyTriangleDualBayGeometry

variable {n : Nat} {P : Input n}

private theorem crossing_swap (P : Input n) (a b : Fin n) : crossing P a b = crossing P b a := slope_symm _ _

private theorem extend_bay {F : Frontier P} (hChron : F.chronological) {a d p : Fin n}
    (hAhead : F.ahead a d) (hStop : F.UpperStop d p)
    (hAbove : ordinate P d (crossing P d p) ≤ ordinate P a (crossing P d p))
    {result : Option (Fin n)} (hBay : F.BayResult a p result) : F.BayResult a d result := by
  have hFail : (P.pt d).1 < (P.pt a).1 ∨ crossing P d p ≤ crossing P a d := by
    rcases lt_trichotomy (P.pt d).1 (P.pt a).1 with hx | he | hx
    · exact Or.inl hx
    · have hEq := F.distinctSlopes he
      exact (Nat.lt_irrefl _ (hEq ▸ hAhead)).elim
    · exact Or.inr ((ordinate_le_before P hx _).mp hAbove)
  have hSplit (v : Fin n) : F.ahead v p ∨ p = v ∨ F.ahead p v := by
    rcases lt_trichotomy (F.position v) (F.position p) with hp | he | hv
    · exact Or.inl hp
    · exact Or.inr (Or.inl (F.positionsDistinct he.symm))
    · exact Or.inr (Or.inr hv)
  cases result with
  | none =>
    intro v hv hx
    rcases hSplit v with hp | hp
    · have hSkip := Frontier.upperBay_skip hChron hAhead hStop hv hp hFail hx
      exact hBay p (Or.inl rfl) hSkip.1
    · exact hBay v hp hx
  | some q =>
    obtain ⟨hLoc,hSteep,hMinimum⟩ := hBay
    have hQ : F.ahead d q := by
      rcases hLoc with rfl | hLoc
      · exact hStop.ahead
      · exact hStop.ahead.trans hLoc
    refine ⟨Or.inr hQ,hSteep,fun v hv hx => ?_⟩
    rcases hSplit v with hp | hp
    · have hSkip := Frontier.upperBay_skip hChron hAhead hStop hv hp hFail hx
      exact (hMinimum p (Or.inl rfl) hSkip.1).trans hSkip.2
    · exact hMinimum v hp hx

theorem At.propagate_above {F : Frontier P} (hChron : F.chronological)
    {t : Index n} {edge : Edge n} {shape : Shape n} {a p : Fin n} {right : Option ℝ}
    (hShape : At t edge (some p) shape) (hTimed : shape.Timed P (some p) right)
    (hAhead : ∀ i, some i ∈ shape.leaves → F.ahead a i)
    (hStops : ∀ i j, (t.joints.get i).stop = some j → F.UpperStop i j)
    (hHigh : right.elim ((P.pt p).1 ≤ (P.pt a).1) (fun r => ordinate P p r ≤ ordinate P a r))
    {result : Option (Fin n)} (hBay : F.BayResult a p result) :
    ∃ c, shape.first = some c ∧ F.BayResult a c result := by
  induction shape generalizing edge p right with
  | dummy => cases hShape
  | leaf i =>
    cases hShape
    exact ⟨_,rfl,hBay⟩
  | fork i u l ihUpper _ =>
    cases hShape with
    | fork hChild hStop hUpper hLower =>
      clear hChild
      have hs := hStops i p hStop
      have hAheadI : F.ahead a i := by
        apply hAhead i
        have hLast := u.last_mem
        rw [hUpper.last_eq_line] at hLast
        exact List.mem_append_left _ hLast
      have hAheadP : F.ahead a p := by
        apply hAhead p
        have hLast := l.last_mem
        rw [hLower.last_eq_line] at hLast
        exact List.mem_append_right _ hLast
      have hAbove : ordinate P p (crossing P i p) ≤ ordinate P a (crossing P i p) := by
        have hNeverEq : (P.pt p).1 ≠ (P.pt a).1 := fun he => (Nat.lt_irrefl _) ((F.distinctSlopes he) ▸ hAheadP)
        rcases lt_or_gt_of_ne hNeverEq with hx | hx
        · have ht := hChron p a i (Or.inr ⟨hAheadP,hx⟩) (Or.inr ⟨hs.ahead,hs.steeper⟩)
          rw [crossing_swap P p i] at ht
          exact (ordinate_le_after P hx _).mpr ht.le
        · cases right with
          | none => exact (hx.not_ge hHigh).elim
          | some x =>
            have hl : crossing P i p < x := hTimed.1
            exact (ordinate_le_before P hx _).mpr (hl.le.trans ((ordinate_le_before P hx _).mp hHigh))
      rw [← ordinate_at_crossing P hs.steeper] at hAbove
      exact ihUpper hUpper hTimed.2.1 (fun k hk => hAhead k (List.mem_append_left _ hk)) hAbove
        (extend_bay hChron hAheadI hs hAbove hBay)

theorem bay_hit_below_right {F : Frontier P} (hChron : F.chronological) {a p : Fin n}
    (hAhead : F.ahead a p) (hx : (P.pt a).1 < (P.pt p).1) (right : ℝ)
    (hRight : crossing P a p ≤ right)
    (hDominates : ∀ j, F.ahead p j → ordinate P j right ≤ ordinate P p right) :
    F.BayResult a p (some p) := by
  refine ⟨Or.inl rfl,hx,fun j hLoc hSteep => ?_⟩
  rcases hLoc with rfl | hLoc
  · exact le_rfl
  apply (ordinate_le_before P hSteep _).mp
  rw [ordinate_at_crossing P hx]
  rcases lt_trichotomy (P.pt p).1 (P.pt j).1 with hl | he | hl
  · exact (ordinate_le_before P hl _).mpr (hRight.trans ((ordinate_le_before P hl _).mp (hDominates j hLoc)))
  · exact (Nat.lt_irrefl _ ((F.distinctSlopes he) ▸ hLoc)).elim
  · have hTime := hChron p j a (Or.inl ⟨hLoc,hl⟩) (Or.inr ⟨hAhead,hx⟩)
    rw [crossing_swap P p j, crossing_swap P p a] at hTime
    exact (ordinate_le_after P hl _).mpr hTime.le

def RightBoundary (F : Frontier P) (a p : Fin n) : Option (Fin n) → Prop
  | none => (P.pt a).1 < (P.pt p).1 ∧ F.noUpperStop p
  | some q => F.future p q ∧ ordinate P a (crossing P p q) < ordinate P p (crossing P p q) ∧
      ∀ j, F.ahead p j → ordinate P j (crossing P p q) ≤ ordinate P p (crossing P p q)

theorem RightBoundary.bay {F : Frontier P} (hChron : F.chronological) {a p : Fin n}
    (hAhead : F.ahead a p) {right : Option (Fin n)} (hRight : RightBoundary F a p right) :
    (P.pt a).1 < (P.pt p).1 ∧ F.BayResult a p (some p) := by
  cases right with
  | none =>
    exact ⟨hRight.1,Or.inl rfl,hRight.1,fun d hd hx =>
      Frontier.upperBay_hit hChron hAhead hRight.1 hd hx (Or.inl hRight.2)⟩
  | some q =>
    have h := before_right_from_below hChron hAhead hRight.1 hRight.2.1
    exact ⟨h.1,bay_hit_below_right hChron hAhead h.1 _ h.2.le hRight.2.2⟩

open EmptyTriangleDualSweep (Lines)

theorem At.descend_finite_certified {F : Frontier P} (hChron : F.chronological)
    (hGP : Projection.GeneralPosition P) (L : Lines n)
    (hSlope : ∀ a b, L.slope a < L.slope b ↔ (P.pt a).1 < (P.pt b).1)
    (hTurn : ∀ a b c, L.leftTurn a b c = true ↔ 0 < orient (P.pt a) (P.pt b) (P.pt c))
    {t : Index n} {edge : Edge n} {shape : Shape n} {a p : Fin n} {right : Option (Fin n)} {fuel : Nat}
    (hShape : At t edge (some p) shape)
    (hTimed : shape.Timed P (some p) (right.map (crossing P p)))
    (hAhead : ∀ i, some i ∈ shape.leaves → F.ahead a i)
    (hStops : ∀ i j, (t.joints.get i).stop = some j → F.UpperStop i j)
    (hRight : RightBoundary F a p right) (hFuel : shape.upperDepth < fuel) :
    ∃ hit c, (descend L t a fuel edge (some p)).out = some hit ∧
      shape.first = some c ∧ F.BayResult a c hit.stop ∧
      HitWindow P a hit shape edge (some p) (right.map (crossing P p)) := by
  have hAP : F.ahead a p := hAhead p (by simpa only [hShape.last_eq_line] using shape.last_mem)
  have ⟨hX,hBay⟩ := hRight.bay hChron hAP
  have hBound : Earlier (some (crossing P a p)) (right.map (crossing P p)) := by
    cases right with
    | none => trivial
    | some q => exact (before_right_from_below hChron hAP hRight.1 hRight.2.1).2
  have hInt : L.slope a < L.slope p := (hSlope a p).mpr hX
  induction shape generalizing p edge right fuel with
  | dummy => cases hShape
  | leaf i =>
    cases hShape with
    | leaf hChild =>
      cases fuel with
      | zero => exact (Nat.not_lt_zero _ hFuel).elim
      | succ fuel =>
        exact ⟨⟨edge,some i⟩,i,by simp [descend,hChild,reaches,hInt],rfl,hBay,.here rfl rfl hBound True.intro⟩
  | fork i upper lower ihU _ =>
    cases hShape with
    | fork hChild hStop hUpper hLower =>
      cases fuel with
      | zero => exact (Nat.not_lt_zero _ hFuel).elim
      | succ fuel =>
        have hs := hStops i p hStop
        by_cases hOn : L.leftTurn a p i = true
        · have hLeft := (turn_left_stop hX hs.steeper).mp ((hTurn a p i).mp hOn)
          have hWithin : (Shape.fork i upper lower).Timed P (some p) (some (crossing P a p)) :=
            ⟨hLeft,hTimed.2⟩
          have hHigh : ordinate P p (crossing P a p) ≤ ordinate P a (crossing P a p) :=
            (ordinate_at_crossing P hX).ge
          obtain ⟨c,hFirst,hCorrect⟩ := (At.fork hChild hStop hUpper hLower).propagate_above hChron
            hWithin hAhead hStops hHigh hBay
          exact ⟨⟨edge,some p⟩,c,by simp [descend,hChild,reaches,hInt,hOn],hFirst,hCorrect,.here rfl rfl hBound hWithin⟩
        · have hAI : F.ahead a i := by
            apply hAhead i
            have hl := upper.last_mem
            rw [hUpper.last_eq_line] at hl
            exact List.mem_append_left _ hl
          have hNe : a ≠ i := fun he => (Nat.lt_irrefl _) (he ▸ hAI)
          have hBelow := below_next_of_miss hGP hX hs.steeper hNe (fun h => hOn ((hTurn a p i).mpr h))
          have hNext : RightBoundary F a i (some p) :=
            ⟨Or.inl ⟨hs.ahead,hs.steeper⟩,hBelow,fun j hj => Frontier.upperStop_dominates hChron hs hj⟩
          have hN : upper.upperDepth < fuel := by
            simp only [Shape.upperDepth] at hFuel
            omega
          have ⟨hNextSlope,hNextBay⟩ := hNext.bay hChron hAI
          have hNextBound : Earlier (some (crossing P a i)) (some (crossing P i p)) :=
            (before_right_from_below hChron hAI hNext.1 hNext.2.1).2
          have hNextInt : L.slope a < L.slope i := (hSlope a i).mpr hNextSlope
          obtain ⟨hit,c,hHit,hFirst,hCorrect,hWindow⟩ := ihU hUpper hTimed.2.1
            (fun j hj => hAhead j (List.mem_append_left _ hj)) hNext hN hAI hNextSlope hNextBay hNextBound hNextInt
          refine ⟨hit,c,?_,hFirst,hCorrect,.down hWindow⟩
          simpa [descend,hChild,reaches,hInt,hOn] using hHit

theorem At.descend_dummy_certified {F : Frontier P} (hChron : F.chronological)
    (hGP : Projection.GeneralPosition P) (L : Lines n)
    (hSlope : ∀ a b, L.slope a < L.slope b ↔ (P.pt a).1 < (P.pt b).1)
    (hTurn : ∀ a b c, L.leftTurn a b c = true ↔ 0 < orient (P.pt a) (P.pt b) (P.pt c))
    {t : Index n} {edge : Edge n} {shape : Shape n} {a : Fin n} {fuel : Nat}
    (hShape : At t edge none shape) (hTimed : shape.Timed P none none)
    (hAhead : ∀ i, some i ∈ shape.leaves → F.ahead a i)
    (hStops : ∀ i j, (t.joints.get i).stop = some j → F.UpperStop i j)
    (hRays : ∀ i, (t.joints.get i).stop = none → F.noUpperStop i)
    (hFuel : shape.upperDepth < fuel) :
    ∃ hit, (descend L t a fuel edge none).out = some hit ∧
      (match shape.first with | none => hit.stop = none | some c => F.BayResult a c hit.stop) ∧
      HitWindow P a hit shape edge none none := by
  cases fuel with
  | zero => exact (Nat.not_lt_zero _ hFuel).elim
  | succ fuel =>
    cases hShape with
    | dummy hChild => exact ⟨⟨edge,none⟩,by simp [descend,hChild,reaches],rfl,.here rfl rfl True.intro True.intro⟩
    | fork hChild hStop hUpper hLower =>
      rename_i i upper lower
      have hAI : F.ahead a i := by
        apply hAhead i
        have hl := upper.last_mem
        rw [hUpper.last_eq_line] at hl
        exact List.mem_append_left _ hl
      have hn : (P.pt a).1 ≠ (P.pt i).1 := fun he => (Nat.lt_irrefl _) ((F.distinctSlopes he) ▸ hAI)
      rcases lt_or_gt_of_ne hn with hl | hl
      · have hInt : L.slope a < L.slope i := (hSlope a i).mpr hl
        have hFuel' : upper.upperDepth < fuel := by
          simp only [Shape.upperDepth] at hFuel
          omega
        have hNext : RightBoundary F a i none := ⟨hl,hRays i hStop⟩
        obtain ⟨hit,c,hHit,hFirst,hBay,hWindow⟩ := hUpper.descend_finite_certified hChron hGP L hSlope hTurn
          hTimed.2.1 (fun j hj => hAhead j (List.mem_append_left _ hj)) hStops hNext hFuel'
        exact ⟨hit,by simpa [descend,hChild,reaches,hInt.not_gt] using hHit,
          by simpa [Shape.first,hFirst] using hBay,.down hWindow⟩
      · have hInt : L.slope i < L.slope a := (hSlope i a).mpr hl
        have hNo : F.BayResult a i none := fun j hj => Frontier.upperBay_exhausted hl.le hj (hRays i hStop)
        obtain ⟨c,hFirst,hBay⟩ := hUpper.propagate_above hChron hTimed.2.1
          (fun j hj => hAhead j (List.mem_append_left _ hj)) hStops hl.le hNo
        exact ⟨⟨edge,none⟩,by simp [descend,hChild,reaches,hInt],by simpa [Shape.first,hFirst] using hBay,
          .here rfl rfl True.intro hTimed⟩

theorem At.descend_ready_certified {F : Frontier P} (hChron : F.chronological)
    (hGP : Projection.GeneralPosition P) (L : Lines n)
    (hSlope : ∀ a b, L.slope a < L.slope b ↔ (P.pt a).1 < (P.pt b).1)
    (hTurn : ∀ a b c, L.leftTurn a b c = true ↔ 0 < orient (P.pt a) (P.pt b) (P.pt c))
    {t : Index n} {shape : Shape n} {a b : Fin n} {fuel : Nat}
    (hReady : F.Ready a b)
    (hShape : At t (.lower b) (t.joints.get b).stop shape)
    (hTimed : shape.Timed P (t.joints.get b).stop ((t.joints.get b).stop.map (crossing P b)))
    (hAhead : ∀ i, some i ∈ shape.leaves → F.ahead a i)
    (hStops : ∀ i j, (t.joints.get i).stop = some j → F.UpperStop i j)
    (hRays : ∀ i, (t.joints.get i).stop = none → F.noUpperStop i)
    (hFuel : shape.upperDepth < fuel) :
    ∃ hit, (descend L t a fuel (.lower b) (t.joints.get b).stop).out = some hit ∧
      (match shape.first with | none => hit.stop = none | some c => F.BayResult a c hit.stop) ∧
      HitWindow P a hit shape (.lower b) (t.joints.get b).stop ((t.joints.get b).stop.map (crossing P b)) := by
  cases hb : (t.joints.get b).stop with
  | none =>
    exact At.descend_dummy_certified hChron hGP L hSlope hTurn (by simpa [hb] using hShape)
      (by simpa [hb] using hTimed) hAhead hStops hRays hFuel
  | some p =>
    have hp := hStops b p hb
    have hRight : RightBoundary F a p (some b) := by
      refine ⟨Or.inr ⟨hp.ahead,hp.steeper⟩,?_,?_⟩
      · rw [crossing_swap P p b]
        exact initial_below_of_ready hReady hp
      · intro j hj
        rw [crossing_swap P p b,← ordinate_at_crossing P hp.steeper]
        exact Frontier.upperStop_dominates hChron hp (hp.ahead.trans hj)
    have hShape' : At t (.lower b) (some p) shape := by simpa [hb] using hShape
    have hTimed' : shape.Timed P (some p) ((some b).map (crossing P p)) := by
      simpa [hb,crossing_swap P p b] using hTimed
    obtain ⟨hit,c,hHit,hFirst,hBay,hWindow⟩ := hShape'.descend_finite_certified hChron hGP L hSlope hTurn
      hTimed' hAhead hStops hRight hFuel
    exact ⟨hit,hHit,by simpa [hFirst] using hBay,by simpa [crossing_swap P p b] using hWindow⟩

theorem bay_result_unique {F : Frontier P} (hGP : Projection.GeneralPosition P) {a c : Fin n}
    {l r : Option (Fin n)} (hl : F.BayResult a c l) (hr : F.BayResult a c r) : l = r := by
  cases l with
  | none =>
    cases r with
    | none => rfl
    | some q => exact (hl q hr.1 hr.2.1).elim
  | some p =>
    cases r with
    | none => exact (hr p hl.1 hl.2.1).elim
    | some q =>
      have hTime := le_antisymm (hl.2.2 q hr.1 hr.2.1) (hr.2.2 p hl.1 hl.2.1)
      have hAP : a ≠ p := fun he => hl.2.1.ne (congrArg (fun i => (P.pt i).1) he)
      have hAQ : a ≠ q := fun he => hr.2.1.ne (congrArg (fun i => (P.pt i).1) he)
      congr 1
      by_contra hNe
      apply hGP a p q hAP hAQ hNe
      have hPosP : Projection.dx (P.pt a) (P.pt p) ≠ 0 := sub_ne_zero.mpr hl.2.1.ne.symm
      have hPosQ : Projection.dx (P.pt a) (P.pt q) ≠ 0 := sub_ne_zero.mpr hr.2.1.ne.symm
      rw [Projection.orient_anchor_eq hPosP hPosQ]
      change Projection.dx (P.pt a) (P.pt p)*Projection.dx (P.pt a) (P.pt q)*
        (crossing P a q-crossing P a p) = 0
      rw [hTime,sub_self,mul_zero]

theorem At.descend_refines_bayStop {F : Frontier P} (hChron : F.chronological)
    (hGP : Projection.GeneralPosition P) (L : Lines n)
    (hSlope : ∀ a b, L.slope a < L.slope b ↔ (P.pt a).1 < (P.pt b).1)
    (hTurn : ∀ a b c, L.leftTurn a b c = true ↔ 0 < orient (P.pt a) (P.pt b) (P.pt c))
    {t : Index n} {shape : Shape n} {a b : Fin n} {fuel : Nat}
    (hReady : F.Ready a b)
    (hShape : At t (.lower b) (t.joints.get b).stop shape)
    (hTimed : shape.Timed P (t.joints.get b).stop ((t.joints.get b).stop.map (crossing P b)))
    (hAhead : ∀ i, some i ∈ shape.leaves → F.ahead a i)
    (hStops : ∀ i j, (t.joints.get i).stop = some j → F.UpperStop i j)
    (hRays : ∀ i, (t.joints.get i).stop = none → F.noUpperStop i)
    (hFuel : shape.upperDepth < fuel)
    (parents : EmptyTriangleDualSweep.Parents n) (hParents : F.upperParentModel parents) :
    ∃ hit, (descend L t a fuel (.lower b) (t.joints.get b).stop).out = some hit ∧
      hit.stop = (EmptyTriangleDualSweep.bayStop L true parents a (n+1) shape.first).out := by
  obtain ⟨hit,hHit,hBay,_⟩ := hShape.descend_ready_certified hChron hGP L hSlope hTurn hReady hTimed hAhead hStops hRays hFuel
  refine ⟨hit,hHit,?_⟩
  cases hFirst : shape.first with
  | none => simpa only [hFirst,EmptyTriangleDualSweep.bayStop] using hBay
  | some c =>
    have hAheadC : F.ahead a c := hAhead c (by simpa only [hFirst] using shape.first_mem)
    have hOther := bayStop_upper_correct F hChron L hSlope hTurn parents hParents a c hAheadC (n+1) (by omega)
    exact bay_result_unique hGP (by simpa only [hFirst] using hBay) hOther

end ConvexLean.EmptyTriangleClockwiseIndex
