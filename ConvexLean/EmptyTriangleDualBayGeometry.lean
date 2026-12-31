import ConvexLean.EmptyTriangleDualSweep

/-! Geometric comparisons for progressing down an upper horizon path. -/
namespace ConvexLean.EmptyTriangleDualBayGeometry

variable {n : Nat}

noncomputable section

def ordinate (P : Input n) (a : Fin n) (t : ℝ) : ℝ := (P.pt a).1*t-(P.pt a).2

def crossing (P : Input n) (a b : Fin n) : ℝ := slope (P.pt a) (P.pt b)

private theorem crossing_comm (P : Input n) (a b : Fin n) : crossing P a b = crossing P b a := slope_symm _ _

private theorem ordinate_gap (P : Input n) (a b : Fin n) (hn : (P.pt a).1 ≠ (P.pt b).1) (t : ℝ) :
    ordinate P a t-ordinate P b t = ((P.pt b).1-(P.pt a).1)*(crossing P a b-t) := by
  have he := slope_mul_dx (a := P.pt a) (b := P.pt b) hn.symm
  unfold ordinate crossing
  linear_combination -he

theorem ordinate_le_before (P : Input n) {a b : Fin n} (h : (P.pt a).1 < (P.pt b).1) (t : ℝ) :
    ordinate P b t ≤ ordinate P a t ↔ t ≤ crossing P a b := by
  rw [← sub_nonneg, ordinate_gap P a b h.ne, mul_nonneg_iff_of_pos_left (sub_pos.mpr h), sub_nonneg]

theorem ordinate_le_after (P : Input n) {a b : Fin n} (h : (P.pt a).1 < (P.pt b).1) (t : ℝ) :
    ordinate P a t ≤ ordinate P b t ↔ crossing P a b ≤ t := by
  rw [← sub_nonpos, ordinate_gap P a b h.ne, ← sub_nonpos (a := crossing P a b)]
  constructor
  · intro hProd
    by_contra! hPos
    exact (mul_pos (sub_pos.mpr h) hPos).not_ge hProd
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.le)

theorem ordinate_at_crossing (P : Input n) {a b : Fin n} (h : (P.pt a).1 < (P.pt b).1) :
    ordinate P a (crossing P a b) = ordinate P b (crossing P a b) := by
  exact le_antisymm ((ordinate_le_after P h _).mpr le_rfl) ((ordinate_le_before P h _).mpr le_rfl)

structure Frontier (P : Input n) where
  position : Fin n → Nat
  positionsDistinct : Function.Injective position
  positionBound : ∀ a, position a < n
  distinctSlopes : Function.Injective fun i => (P.pt i).1

def Frontier.ahead {P : Input n} (F : Frontier P) (a b : Fin n) : Prop := F.position a < F.position b

def Frontier.future {P : Input n} (F : Frontier P) (a b : Fin n) : Prop :=
  (F.ahead a b ∧ (P.pt a).1 < (P.pt b).1) ∨ (F.ahead b a ∧ (P.pt b).1 < (P.pt a).1)

def Frontier.past {P : Input n} (F : Frontier P) (a b : Fin n) : Prop :=
  (F.ahead a b ∧ (P.pt b).1 < (P.pt a).1) ∨ (F.ahead b a ∧ (P.pt a).1 < (P.pt b).1)

def Frontier.chronological {P : Input n} (F : Frontier P) : Prop :=
  ∀ a b c, F.past a b → F.future a c → crossing P a b < crossing P a c

structure Frontier.UpperStop {P : Input n} (F : Frontier P) (c u : Fin n) : Prop where
  ahead : F.ahead c u
  steeper : (P.pt c).1 < (P.pt u).1
  first : ∀ d, F.ahead c d → (P.pt c).1 < (P.pt d).1 → crossing P c u ≤ crossing P c d

theorem Frontier.upperStop_dominates {P : Input n} {F : Frontier P} (hChron : F.chronological)
    {c u d : Fin n} (hStop : F.UpperStop c u) (hCD : F.ahead c d) :
    ordinate P d (crossing P c u) ≤ ordinate P c (crossing P c u) := by
  rcases lt_trichotomy (P.pt c).1 (P.pt d).1 with hLess | hEq | hGreater
  · exact (ordinate_le_before P hLess _).mpr (hStop.first d hCD hLess)
  · have he := F.distinctSlopes hEq
    exact (Nat.lt_irrefl _ (he ▸ hCD)).elim
  · have hTime := hChron c d u (Or.inl ⟨hCD,hGreater⟩) (Or.inl ⟨hStop.ahead,hStop.steeper⟩)
    exact (ordinate_le_after P hGreater _).mpr ((crossing_comm P d c).trans_le hTime.le)

theorem Frontier.upperStop_steeper_than_skipped {P : Input n} {F : Frontier P} (hChron : F.chronological)
    {c u d : Fin n} (hStop : F.UpperStop c u) (hCD : c = d ∨ F.ahead c d) (hDU : F.ahead d u) :
    (P.pt d).1 < (P.pt u).1 := by
  rcases hCD with rfl | hCD
  · exact hStop.steeper
  rcases lt_trichotomy (P.pt d).1 (P.pt u).1 with hd | he | hu
  · exact hd
  · have he' := F.distinctSlopes he
    exact (Nat.lt_irrefl _ (he' ▸ hDU)).elim
  · have hTime := hChron u d c (Or.inr ⟨hDU,hu⟩) (Or.inr ⟨hStop.ahead,hStop.steeper⟩)
    rw [crossing_comm P u c] at hTime
    have hBelow := Frontier.upperStop_dominates hChron hStop hCD
    rw [ordinate_at_crossing P hStop.steeper] at hBelow
    exact (hTime.not_ge ((ordinate_le_before P hu _).mp hBelow)).elim

/-- If the moving line does not hit the current horizon segment, no line
    skipped on the way to its parent can cross the moving line earlier than
    that parent. -/
theorem Frontier.upperBay_skip {P : Input n} {F : Frontier P} (hChron : F.chronological)
    {a c u d : Fin n} (hAC : F.ahead a c) (hStop : F.UpperStop c u)
    (hCD : c = d ∨ F.ahead c d) (hDU : F.ahead d u)
    (hFail : (P.pt c).1 < (P.pt a).1 ∨ crossing P c u ≤ crossing P a c)
    (hAD : (P.pt a).1 < (P.pt d).1) :
    (P.pt a).1 < (P.pt u).1 ∧ crossing P a u ≤ crossing P a d := by
  have hDUx := Frontier.upperStop_steeper_than_skipped hChron hStop hCD hDU
  have hAU := hAD.trans hDUx
  have hCrossEq := ordinate_at_crossing P hStop.steeper
  have hLower : ordinate P d (crossing P c u) ≤ ordinate P u (crossing P c u) := by
    rw [← hCrossEq]
    rcases hCD with rfl | hd
    · exact le_rfl
    · exact Frontier.upperStop_dominates hChron hStop hd
  have hCNe : a ≠ c := fun he => by subst c; exact (Nat.lt_irrefl _) hAC
  have hXNe : (P.pt a).1 ≠ (P.pt c).1 := fun he => hCNe (F.distinctSlopes he)
  have hUpper : ordinate P u (crossing P c u) ≤ ordinate P a (crossing P c u) := by
    rw [← hCrossEq]
    rcases lt_or_gt_of_ne hXNe with hac | hca
    · refine (ordinate_le_before P hac _).mpr ?_
      exact hFail.resolve_left (not_lt_of_ge hac.le)
    · have hPast : F.past c a := Or.inr ⟨hAC,hca⟩
      have hFuture : F.future c u := Or.inl ⟨hStop.ahead,hStop.steeper⟩
      have hTime := hChron c a u hPast hFuture
      exact (ordinate_le_after P hca _).mpr hTime.le
  have hLate := (ordinate_le_before P hAU _).mp hUpper
  have hd := (ordinate_le_after P hDUx _).mp hLower
  have hDu := (ordinate_le_after P hDUx (crossing P a u)).mpr (hd.trans hLate)
  rw [← ordinate_at_crossing P hAU] at hDu
  exact ⟨hAU,(ordinate_le_before P hAD _).mp hDu⟩

def Frontier.noUpperStop {P : Input n} (F : Frontier P) (c : Fin n) : Prop :=
  ∀ d, F.ahead c d → ¬ (P.pt c).1 < (P.pt d).1

/-- When the moving line meets the current segment before the upper
    horizon stops, that crossing is first among every remaining candidate. -/
theorem Frontier.upperBay_hit {P : Input n} {F : Frontier P} (hChron : F.chronological)
    {a c d : Fin n} (hAC : F.ahead a c) (hACx : (P.pt a).1 < (P.pt c).1)
    (hCD : c = d ∨ F.ahead c d) (hAD : (P.pt a).1 < (P.pt d).1)
    (hHit : F.noUpperStop c ∨ ∃ u, F.UpperStop c u ∧ crossing P a c < crossing P c u) :
    crossing P a c ≤ crossing P a d := by
  rcases hCD with rfl | hCD
  · exact le_rfl
  apply (ordinate_le_before P hAD _).mp
  rw [ordinate_at_crossing P hACx]
  rcases lt_trichotomy (P.pt c).1 (P.pt d).1 with hCDx | he | hDCx
  · rcases hHit with hNone | ⟨u,hStop,hFirst⟩
    · exact (hNone d hCD hCDx).elim
    · exact (ordinate_le_before P hCDx _).mpr (hFirst.le.trans (hStop.first d hCD hCDx))
  · have he' := F.distinctSlopes he
    exact (Nat.lt_irrefl _ (he' ▸ hCD)).elim
  · have hTime := hChron c d a (Or.inl ⟨hCD,hDCx⟩) (Or.inr ⟨hAC,hACx⟩)
    rw [crossing_comm P c a, crossing_comm P c d] at hTime
    exact (ordinate_le_after P hDCx _).mpr hTime.le

theorem Frontier.upperBay_exhausted {P : Input n} {F : Frontier P} {a c d : Fin n}
    (hACx : (P.pt c).1 ≤ (P.pt a).1) (hCD : c = d ∨ F.ahead c d)
    (hNone : F.noUpperStop c) : ¬ (P.pt a).1 < (P.pt d).1 := by
  rcases hCD with rfl | hCD
  · exact not_lt_of_ge hACx
  · intro hd
    exact hNone d hCD (hACx.trans_lt hd)

def Frontier.upperParentModel {P : Input n} (F : Frontier P) (parents : EmptyTriangleDualSweep.Parents n) : Prop :=
  ∀ c, match parents.get c with
  | none => F.noUpperStop c
  | some u => F.UpperStop c u

def Frontier.BayResult {P : Input n} (F : Frontier P) (a c : Fin n) : Option (Fin n) → Prop
  | none => ∀ d, (c = d ∨ F.ahead c d) → ¬ (P.pt a).1 < (P.pt d).1
  | some u => (c = u ∨ F.ahead c u) ∧ (P.pt a).1 < (P.pt u).1 ∧
      ∀ d, (c = d ∨ F.ahead c d) → (P.pt a).1 < (P.pt d).1 → crossing P a u ≤ crossing P a d

private theorem Frontier.bayResult_propagate {P : Input n} {F : Frontier P} (hChron : F.chronological)
    {a c u : Fin n} (hAC : F.ahead a c) (hStop : F.UpperStop c u)
    (hFail : (P.pt c).1 < (P.pt a).1 ∨ crossing P c u ≤ crossing P a c)
    (result : Option (Fin n)) (h : F.BayResult a u result) : F.BayResult a c result := by
  have hSplit (d : Fin n) : F.ahead d u ∨ u = d ∨ F.ahead u d := by
    rcases lt_trichotomy (F.position d) (F.position u) with hDU | he | hUD
    · exact Or.inl hDU
    · exact Or.inr (Or.inl (F.positionsDistinct he.symm))
    · exact Or.inr (Or.inr hUD)
  cases result with
  | none =>
    intro d hd hx
    rcases hSplit d with hDU | hUD
    · exact h u (Or.inl rfl) (Frontier.upperBay_skip hChron hAC hStop hd hDU hFail hx).1
    · exact h d hUD hx
  | some best =>
    obtain ⟨hu,hx,hMin⟩ := h
    have hc : F.ahead c best := by
      rcases hu with rfl | hu
      · exact hStop.ahead
      · exact Nat.lt_trans hStop.ahead hu
    refine ⟨Or.inr hc,hx,?_⟩
    intro d hd hxD
    rcases hSplit d with hDU | hUD
    · obtain ⟨hxU,hSkip⟩ := Frontier.upperBay_skip hChron hAC hStop hd hDU hFail hxD
      exact (hMin u (Or.inl rfl) hxU).trans hSkip
    · exact hMin d hUD hxD

theorem bayStop_upper_correct {P : Input n} (F : Frontier P) (hChron : F.chronological)
    (L : EmptyTriangleDualSweep.Lines n) (hSlope : ∀ a b, L.slope a < L.slope b ↔ (P.pt a).1 < (P.pt b).1)
    (hTurn : ∀ a b c, L.leftTurn a b c = true ↔ 0 < orient (P.pt a) (P.pt b) (P.pt c))
    (parents : EmptyTriangleDualSweep.Parents n) (hParents : F.upperParentModel parents)
    (a c : Fin n) (hAC : F.ahead a c) (fuel : Nat) (hFuel : n-F.position c ≤ fuel) :
    F.BayResult a c (EmptyTriangleDualSweep.bayStop L true parents a fuel (some c)).out := by
  induction fuel generalizing c with
  | zero => have hBound := F.positionBound c; omega
  | succ fuel ih =>
    have hCompare : L.slope a < L.slope c ↔ (P.pt a).1 < (P.pt c).1 := hSlope a c
    have hNe : (P.pt a).1 ≠ (P.pt c).1 := by
      intro he
      have he' := F.distinctSlopes he
      subst c
      exact (Nat.lt_irrefl _) hAC
    cases hp : parents.get c with
    | none =>
      have hNone : F.noUpperStop c := by simpa [Frontier.upperParentModel,hp] using hParents c
      by_cases hx : (P.pt a).1 < (P.pt c).1
      · simpa [EmptyTriangleDualSweep.bayStop,hp,hCompare,hx,Frontier.BayResult] using
          (show (c = c ∨ F.ahead c c) ∧ (P.pt a).1 < (P.pt c).1 ∧
            (∀ d, (c = d ∨ F.ahead c d) → (P.pt a).1 < (P.pt d).1 → crossing P a c ≤ crossing P a d)
            from ⟨Or.inl rfl,hx,fun d hd hxd => Frontier.upperBay_hit hChron hAC hx hd hxd (Or.inl hNone)⟩)
      · have hCa := le_of_not_gt hx
        have hEmpty : (EmptyTriangleDualSweep.bayStop L true parents a fuel none).out = none := by cases fuel <;> rfl
        simp [EmptyTriangleDualSweep.bayStop,hp,hCompare,hx,hEmpty,Frontier.BayResult]
        exact fun d hd => le_of_not_gt (Frontier.upperBay_exhausted hCa hd hNone)
    | some u =>
      have hStop : F.UpperStop c u := by simpa [Frontier.upperParentModel,hp] using hParents c
      have hPos : F.position c < F.position u := hStop.ahead
      have hU : F.ahead a u := Nat.lt_trans hAC hStop.ahead
      have hBound := F.positionBound u
      have hMore : n-F.position u ≤ fuel := by omega
      have hRest := ih u hU hMore
      by_cases hx : (P.pt a).1 < (P.pt c).1
      · have hCmp : L.leftTurn a c u = true ↔ crossing P a c < crossing P c u :=
          (hTurn a c u).trans (orient_pos_iff_slope_lt hx hStop.steeper)
        by_cases ht : L.leftTurn a c u = true
        · simp [EmptyTriangleDualSweep.bayStop,hp,hCompare,hx,ht,Frontier.BayResult]
          intro d hd hxd
          exact Frontier.upperBay_hit hChron hAC hx hd hxd (Or.inr ⟨u,hStop,hCmp.mp ht⟩)
        · simp [EmptyTriangleDualSweep.bayStop,hp,hCompare,hx,ht]
          have hFail : crossing P c u ≤ crossing P a c := le_of_not_gt (fun he => ht (hCmp.mpr he))
          exact Frontier.bayResult_propagate hChron hAC hStop (Or.inr hFail) _ hRest
      · simp [EmptyTriangleDualSweep.bayStop,hp,hCompare,hx]
        exact Frontier.bayResult_propagate hChron hAC hStop (Or.inl (lt_of_le_of_ne (le_of_not_gt hx) hNe.symm)) _ hRest

structure Frontier.LowerStop {P : Input n} (F : Frontier P) (c u : Fin n) : Prop where
  ahead : F.ahead u c
  shallower : (P.pt u).1 < (P.pt c).1
  first : ∀ d, F.ahead d c → (P.pt d).1 < (P.pt c).1 → crossing P c u ≤ crossing P c d

def Frontier.noLowerStop {P : Input n} (F : Frontier P) (c : Fin n) : Prop :=
  ∀ d, F.ahead d c → ¬ (P.pt d).1 < (P.pt c).1

def Frontier.lowerParentModel {P : Input n} (F : Frontier P) (parents : EmptyTriangleDualSweep.Parents n) : Prop :=
  ∀ c, match parents.get c with
  | none => F.noLowerStop c
  | some u => F.LowerStop c u

def Frontier.LowerBayResult {P : Input n} (F : Frontier P) (a c : Fin n) : Option (Fin n) → Prop
  | none => ∀ d, (c = d ∨ F.ahead d c) → ¬ (P.pt d).1 < (P.pt a).1
  | some u => (c = u ∨ F.ahead u c) ∧ (P.pt u).1 < (P.pt a).1 ∧
      ∀ d, (c = d ∨ F.ahead d c) → (P.pt d).1 < (P.pt a).1 → crossing P a u ≤ crossing P a d

private def antipodal (P : Input n) : Input n := by
  refine ⟨fun a => (-(P.pt a).1,-(P.pt a).2),?_⟩
  intro a b hEq
  apply P.distinct
  exact Prod.ext (neg_injective (congrArg Prod.fst hEq)) (neg_injective (congrArg Prod.snd hEq))

@[simp] private theorem antipodal_crossing (P : Input n) (a b : Fin n) :
    crossing (antipodal P) a b = crossing P a b := by
  unfold crossing slope antipodal
  rw [show -(P.pt b).2 - -(P.pt a).2 = -((P.pt b).2-(P.pt a).2) by ring,
    show -(P.pt b).1 - -(P.pt a).1 = -((P.pt b).1-(P.pt a).1) by ring, neg_div_neg_eq]

@[simp] private theorem antipodal_orient (P : Input n) (a b c : Fin n) :
    orient ((antipodal P).pt a) ((antipodal P).pt b) ((antipodal P).pt c) = orient (P.pt a) (P.pt b) (P.pt c) := by
  unfold antipodal orient
  ring

private def Frontier.turnAround {P : Input n} (F : Frontier P) : Frontier (antipodal P) where
  position := fun a => n-1-F.position a
  positionsDistinct := fun a b h => F.positionsDistinct (by
    change n-1-F.position a = n-1-F.position b at h
    have hA := F.positionBound a
    have hB := F.positionBound b
    omega)
  positionBound := fun a => by have h := F.positionBound a; omega
  distinctSlopes := fun a b h => F.distinctSlopes (neg_injective h)

@[simp] private theorem Frontier.turnAround_ahead {P : Input n} (F : Frontier P) (a b : Fin n) :
    F.turnAround.ahead a b ↔ F.ahead b a := by
  have ha := F.positionBound a
  have hb := F.positionBound b
  change n-1-F.position a < n-1-F.position b ↔ F.position b < F.position a
  omega

private theorem Frontier.turnAround_chronological {P : Input n} {F : Frontier P} (h : F.chronological) :
    F.turnAround.chronological := by
  intro a b c hPast hFuture
  simp only [Frontier.past,Frontier.future,Frontier.turnAround_ahead] at hPast hFuture
  simp only [antipodal,neg_lt_neg_iff] at hPast hFuture
  rw [antipodal_crossing,antipodal_crossing]
  exact h a b c hPast.symm hFuture.symm

@[simp] private theorem Frontier.turnAround_upperParentModel {P : Input n} (F : Frontier P)
    (parents : EmptyTriangleDualSweep.Parents n) : F.turnAround.upperParentModel parents ↔ F.lowerParentModel parents := by
  unfold Frontier.upperParentModel Frontier.lowerParentModel
  apply forall_congr'
  intro c
  cases hp : parents.get c with
  | none =>
    simp only [Frontier.noUpperStop,Frontier.noLowerStop,Frontier.turnAround_ahead]
    simp [antipodal]
  | some u =>
    constructor
    · rintro ⟨ha,hx,hFirst⟩
      exact ⟨(F.turnAround_ahead c u).mp ha, by simpa [antipodal] using hx,
        fun d hd hdx => by simpa using hFirst d ((F.turnAround_ahead c d).mpr hd) (by simpa [antipodal] using hdx)⟩
    · rintro ⟨ha,hx,hFirst⟩
      exact ⟨(F.turnAround_ahead c u).mpr ha, by simpa [antipodal] using hx,
        fun d hd hdx => by simpa using hFirst d ((F.turnAround_ahead c d).mp hd) (by simpa [antipodal] using hdx)⟩

private theorem bayStop_negSlope (L : EmptyTriangleDualSweep.Lines n) (parents : EmptyTriangleDualSweep.Parents n)
    (a : Fin n) (fuel : Nat) (start : Option (Fin n)) :
    EmptyTriangleDualSweep.bayStop ⟨fun i => -L.slope i,L.leftTurn⟩ true parents a fuel start =
      EmptyTriangleDualSweep.bayStop L false parents a fuel start := by
  induction fuel generalizing start with
  | zero => rfl
  | succ fuel ih =>
    cases start with
    | none => rfl
    | some i => simp [EmptyTriangleDualSweep.bayStop,ih]

theorem bayStop_lower_correct {P : Input n} (F : Frontier P) (hChron : F.chronological)
    (L : EmptyTriangleDualSweep.Lines n) (hSlope : ∀ a b, L.slope a < L.slope b ↔ (P.pt a).1 < (P.pt b).1)
    (hTurn : ∀ a b c, L.leftTurn a b c = true ↔ 0 < orient (P.pt a) (P.pt b) (P.pt c))
    (parents : EmptyTriangleDualSweep.Parents n) (hParents : F.lowerParentModel parents)
    (a c : Fin n) (hCA : F.ahead c a) (fuel : Nat) (hFuel : n-F.turnAround.position c ≤ fuel) :
    F.LowerBayResult a c (EmptyTriangleDualSweep.bayStop L false parents a fuel (some c)).out := by
  let L' : EmptyTriangleDualSweep.Lines n := ⟨fun i => -L.slope i,L.leftTurn⟩
  have hSlope' (a b : Fin n) : L'.slope a < L'.slope b ↔ ((antipodal P).pt a).1 < ((antipodal P).pt b).1 := by
    change -L.slope a < -L.slope b ↔ -(P.pt a).1 < -(P.pt b).1
    rw [neg_lt_neg_iff,neg_lt_neg_iff,hSlope]
  have hTurn' (a b c : Fin n) : L'.leftTurn a b c = true ↔ 0 < orient ((antipodal P).pt a) ((antipodal P).pt b) ((antipodal P).pt c) := by
    simpa only [L',antipodal_orient] using hTurn a b c
  have h := bayStop_upper_correct F.turnAround (Frontier.turnAround_chronological hChron) L' hSlope' hTurn' parents
    ((F.turnAround_upperParentModel parents).mpr hParents) a c ((F.turnAround_ahead a c).mpr hCA) fuel hFuel
  rw [show EmptyTriangleDualSweep.bayStop L' true parents a fuel (some c) =
      EmptyTriangleDualSweep.bayStop L false parents a fuel (some c) from bayStop_negSlope L parents a fuel (some c)] at h
  cases hResult : (EmptyTriangleDualSweep.bayStop L false parents a fuel (some c)).out <;>
    rw [hResult] at h <;>
    simp only [Frontier.BayResult,Frontier.LowerBayResult,Frontier.turnAround_ahead,antipodal_crossing] at h ⊢ <;>
    simpa [antipodal] using h

end

end ConvexLean.EmptyTriangleDualBayGeometry
