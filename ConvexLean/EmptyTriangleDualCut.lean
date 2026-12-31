import ConvexLean.EmptyTriangleDualBayGeometry

/-! An adjacent pair ready on both lines advances the arrangement cut. Only
    that crossing changes its processed status. -/
namespace ConvexLean.EmptyTriangleDualBayGeometry

variable {n : Nat} {P : Input n}

def Frontier.exchange (F : Frontier P) (a b : Fin n) : Frontier P where
  position := F.position ∘ Equiv.swap a b
  positionsDistinct := F.positionsDistinct.comp (Equiv.swap a b).injective
  positionBound := fun c => F.positionBound ((Equiv.swap a b) c)
  distinctSlopes := F.distinctSlopes

def SwappedPair (a b c d : Fin n) : Prop := (c = a ∧ d = b) ∨ (c = b ∧ d = a)

theorem Frontier.ahead_exchange (F : Frontier P) {a b : Fin n}
    (hAdjacent : F.position b = F.position a+1) (c d : Fin n) :
    (F.exchange a b).ahead c d ↔ (c = b ∧ d = a) ∨ (F.ahead c d ∧ ¬ (c = a ∧ d = b)) := by
  have hPos (x y : Fin n) : F.position x = F.position y ↔ x = y :=
    ⟨fun h => F.positionsDistinct h,congrArg F.position⟩
  have hab : a ≠ b := by intro he; rw [he] at hAdjacent; omega
  have hcPa := hPos c a
  have hcPb := hPos c b
  have hdPa := hPos d a
  have hdPb := hPos d b
  by_cases hcA : c = a <;> by_cases hcB : c = b <;> by_cases hdA : d = a <;> by_cases hdB : d = b <;>
    simp [Frontier.ahead,Frontier.exchange,Equiv.swap_apply_def,hcA,hcB,hdA,hdB,hab,hab.symm] <;>
    simp [hcA,hcB,hdA,hdB] at hcPa hcPb hdPa hdPb <;> omega

private theorem Frontier.ahead_exchange_other (F : Frontier P) {a b : Fin n}
    (hAdjacent : F.position b = F.position a+1) {c d : Fin n} (hOther : ¬ SwappedPair a b c d) :
    (F.exchange a b).ahead c d ↔ F.ahead c d := by
  rw [F.ahead_exchange hAdjacent]
  unfold SwappedPair at hOther
  tauto

theorem Frontier.past_exchange (F : Frontier P) {a b : Fin n}
    (hAdjacent : F.position b = F.position a+1) (hAB : (P.pt a).1 < (P.pt b).1) (c d : Fin n) :
    (F.exchange a b).past c d ↔ F.past c d ∨ SwappedPair a b c d := by
  by_cases hPair : SwappedPair a b c d
  · rcases hPair with ⟨hc,hd⟩ | ⟨hc,hd⟩
    · subst c; subst d
      have hFlip := (F.ahead_exchange hAdjacent b a).mpr (Or.inl ⟨rfl,rfl⟩)
      exact ⟨fun _ => Or.inr (Or.inl ⟨rfl,rfl⟩), fun _ => Or.inr ⟨hFlip,hAB⟩⟩
    · subst c; subst d
      have hFlip := (F.ahead_exchange hAdjacent b a).mpr (Or.inl ⟨rfl,rfl⟩)
      exact ⟨fun _ => Or.inr (Or.inr ⟨rfl,rfl⟩), fun _ => Or.inl ⟨hFlip,hAB⟩⟩
  · have hOther : ¬ SwappedPair a b d c := by unfold SwappedPair at *; tauto
    simp only [Frontier.past,F.ahead_exchange_other hAdjacent hPair,F.ahead_exchange_other hAdjacent hOther]
    tauto

theorem Frontier.future_exchange (F : Frontier P) {a b : Fin n}
    (hAdjacent : F.position b = F.position a+1) (hAB : (P.pt a).1 < (P.pt b).1) (c d : Fin n) :
    (F.exchange a b).future c d ↔ F.future c d ∧ ¬ SwappedPair a b c d := by
  by_cases hPair : SwappedPair a b c d
  · have hNe : a ≠ b := fun he => hAB.ne (congrArg (fun p => (P.pt p).1) he)
    have hFlip : ¬ (F.exchange a b).ahead a b := by
      rw [F.ahead_exchange hAdjacent]
      simp [hNe]
    rcases hPair with ⟨hc,hd⟩ | ⟨hc,hd⟩
    · subst c; subst d
      simp [Frontier.future,SwappedPair,hFlip,hAB,hAB.not_gt]
    · subst c; subst d
      simp [Frontier.future,SwappedPair,hFlip,hAB,hAB.not_gt]
  · have hOther : ¬ SwappedPair a b d c := by unfold SwappedPair at *; tauto
    simp only [Frontier.future,F.ahead_exchange_other hAdjacent hPair,F.ahead_exchange_other hAdjacent hOther]
    tauto

structure Frontier.Ready (F : Frontier P) (a b : Fin n) : Prop where
  adjacent : F.position b = F.position a+1
  steeper : (P.pt a).1 < (P.pt b).1
  firstA : ∀ d, d ≠ b → F.future a d → crossing P a b < crossing P a d
  firstB : ∀ d, d ≠ a → F.future b d → crossing P b a < crossing P b d

theorem Frontier.exchange_chronological {F : Frontier P} {a b : Fin n} (hReady : F.Ready a b)
    (hChron : F.chronological) : (F.exchange a b).chronological := by
  intro c d e hPast hFuture
  obtain ⟨hFuture',hNot⟩ := (F.future_exchange hReady.adjacent hReady.steeper c e).mp hFuture
  rcases (F.past_exchange hReady.adjacent hReady.steeper c d).mp hPast with hOld | hPair
  · exact hChron c d e hOld hFuture'
  · rcases hPair with ⟨hc,hd⟩ | ⟨hc,hd⟩
    · subst c; subst d
      exact hReady.firstA e (fun he => hNot (Or.inl ⟨rfl,he⟩)) hFuture'
    · subst c; subst d
      exact hReady.firstB e (fun he => hNot (Or.inr ⟨rfl,he⟩)) hFuture'

theorem Frontier.upperCandidate_exchange (F : Frontier P) {a b : Fin n}
    (hAdjacent : F.position b = F.position a+1) (hAB : (P.pt a).1 < (P.pt b).1) (c d : Fin n) :
    ((F.exchange a b).ahead c d ∧ (P.pt c).1 < (P.pt d).1) ↔
      (F.ahead c d ∧ (P.pt c).1 < (P.pt d).1) ∧ ¬ (c = a ∧ d = b) := by
  rw [F.ahead_exchange hAdjacent]
  by_cases hPair : c = b ∧ d = a
  · obtain ⟨hc,hd⟩ := hPair
    subst c; subst d
    simp [hAB.not_gt]
  · tauto

theorem Frontier.upperStop_exchange_other {F : Frontier P} {a b c u : Fin n}
    (hReady : F.Ready a b) (hc : c ≠ a) : (F.exchange a b).UpperStop c u ↔ F.UpperStop c u := by
  have hCand (d : Fin n) : ((F.exchange a b).ahead c d ∧ (P.pt c).1 < (P.pt d).1) ↔
      (F.ahead c d ∧ (P.pt c).1 < (P.pt d).1) := by
    rw [F.upperCandidate_exchange hReady.adjacent hReady.steeper]
    simp [hc]
  constructor
  · intro h
    obtain ⟨hAhead,hSteeper⟩ := (hCand u).mp ⟨h.ahead,h.steeper⟩
    refine ⟨hAhead,hSteeper,?_⟩
    intro d ha hx
    obtain ⟨ha,hx⟩ := (hCand d).mpr ⟨ha,hx⟩
    exact h.first d ha hx
  · intro h
    obtain ⟨hAhead,hSteeper⟩ := (hCand u).mpr ⟨h.ahead,h.steeper⟩
    refine ⟨hAhead,hSteeper,?_⟩
    intro d ha hx
    obtain ⟨ha,hx⟩ := (hCand d).mp ⟨ha,hx⟩
    exact h.first d ha hx

theorem Frontier.noUpperStop_exchange_other {F : Frontier P} {a b c : Fin n}
    (hReady : F.Ready a b) (hc : c ≠ a) : (F.exchange a b).noUpperStop c ↔ F.noUpperStop c := by
  have hCand (d : Fin n) : ((F.exchange a b).ahead c d ∧ (P.pt c).1 < (P.pt d).1) ↔
      (F.ahead c d ∧ (P.pt c).1 < (P.pt d).1) := by
    rw [F.upperCandidate_exchange hReady.adjacent hReady.steeper]
    simp [hc]
  constructor
  · intro h d ha hx
    obtain ⟨ha,hx⟩ := (hCand d).mpr ⟨ha,hx⟩
    exact h d ha hx
  · intro h d ha hx
    obtain ⟨ha,hx⟩ := (hCand d).mp ⟨ha,hx⟩
    exact h d ha hx

private theorem crossing_comm' (P : Input n) (a b : Fin n) : crossing P a b = crossing P b a := slope_symm _ _

private theorem crossing_ne {F : Frontier P} (hGP : Projection.GeneralPosition P) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : crossing P a b ≠ crossing P a c := by
  intro he
  have hAB : Projection.dx (P.pt a) (P.pt b) ≠ 0 := sub_ne_zero.mpr (fun he => hab (F.distinctSlopes he.symm))
  have hAC : Projection.dx (P.pt a) (P.pt c) ≠ 0 := sub_ne_zero.mpr (fun he => hac (F.distinctSlopes he.symm))
  apply hGP a b c hab hac hbc
  rw [Projection.orient_anchor_eq hAB hAC]
  change Projection.dx (P.pt a) (P.pt b)*Projection.dx (P.pt a) (P.pt c)*
    (crossing P a c-crossing P a b) = 0
  rw [he,sub_self,mul_zero]

private theorem ahead_above_at {F : Frontier P} {c d : Fin n} (hAhead : F.ahead c d) (t : ℝ)
    (hBefore : (P.pt c).1 < (P.pt d).1 → t < crossing P c d)
    (hAfter : (P.pt d).1 < (P.pt c).1 → crossing P c d < t) : ordinate P d t < ordinate P c t := by
  rcases lt_trichotomy (P.pt c).1 (P.pt d).1 with hCD | he | hDC
  · exact lt_of_not_ge (fun hn => (hBefore hCD).not_ge ((ordinate_le_after P hCD t).mp hn))
  · have he' := F.distinctSlopes he
    exact (Nat.lt_irrefl _ (he' ▸ hAhead)).elim
  · exact lt_of_not_ge (fun hn => (hAfter hDC).not_ge (by
      rw [← crossing_comm' P d c]
      exact (ordinate_le_before P hDC t).mp hn))

theorem Frontier.ready_of_minimum {F : Frontier P} (hChron : F.chronological)
    (hGP : Projection.GeneralPosition P) {a b : Fin n} (hAB : F.ahead a b)
    (hx : (P.pt a).1 < (P.pt b).1)
    (hMin : ∀ c d, F.future c d → crossing P a b ≤ crossing P c d) : F.Ready a b := by
  have hFutureAB : F.future a b := Or.inl ⟨hAB,hx⟩
  have hFutureBA : F.future b a := Or.inr ⟨hAB,hx⟩
  have haNe : a ≠ b := fun he => hx.ne (congrArg (fun i => (P.pt i).1) he)
  have hSelf (x y : Fin n) (hFuture : F.future x y) : x ≠ y := by
    intro he
    subst y
    exact hFuture.elim (fun h => (Nat.lt_irrefl _) h.1) (fun h => (Nat.lt_irrefl _) h.1)
  have hA (d : Fin n) (hd : d ≠ b) (h : F.future a d) : crossing P a b < crossing P a d :=
    lt_of_le_of_ne (hMin a d h) (crossing_ne (F := F) hGP haNe (hSelf a d h) hd.symm)
  have hB (d : Fin n) (hd : d ≠ a) (h : F.future b d) : crossing P b a < crossing P b d :=
    lt_of_le_of_ne ((crossing_comm' P b a).trans_le (hMin b d h))
      (crossing_ne (F := F) hGP haNe.symm (hSelf b d h) hd.symm)
  refine ⟨?_,hx,hA,hB⟩
  by_contra hGap
  let rank (i : Fin n) : Fin n := ⟨F.position i,F.positionBound i⟩
  have hRank : Function.Injective rank := fun _ _ he => F.positionsDistinct (congrArg Fin.val he)
  have hSurj : Function.Surjective rank := Finite.surjective_of_injective hRank
  have hABpos : F.position a < F.position b := hAB
  have hNext : F.position a+1 < F.position b := by omega
  obtain ⟨c,hc⟩ := hSurj ⟨F.position a+1,hNext.trans (F.positionBound b)⟩
  have hPos : F.position c = F.position a+1 := congrArg Fin.val hc
  have hAC : F.ahead a c := by change F.position a < F.position c; omega
  have hCB : F.ahead c b := by change F.position c < F.position b; omega
  have hcb : c ≠ b := fun he => by subst c; exact (Nat.lt_irrefl _) hCB
  have hca : c ≠ a := fun he => by subst c; exact (Nat.lt_irrefl _) hAC
  let t := crossing P a b
  have hAboveC : ordinate P c t < ordinate P a t := by
    apply ahead_above_at hAC t
    · exact fun ha => hA c hcb (Or.inl ⟨hAC,ha⟩)
    · exact fun hc => hChron a c b (Or.inl ⟨hAC,hc⟩) hFutureAB
  have hAboveB : ordinate P b t < ordinate P c t := by
    apply ahead_above_at hCB t
    · intro hc
      rw [show t = crossing P b a from crossing_comm' P a b,crossing_comm' P c b]
      exact hB c hca (Or.inr ⟨hCB,hc⟩)
    · intro hb
      rw [show t = crossing P b a from crossing_comm' P a b,crossing_comm' P c b]
      exact hChron b c a (Or.inr ⟨hCB,hb⟩) hFutureBA
  exact (hAboveB.trans hAboveC).ne (ordinate_at_crossing P hx).symm

theorem Frontier.ready_exists {F : Frontier P} (hChron : F.chronological) (hGP : Projection.GeneralPosition P)
    (pending : ∃ a b, F.future a b) : ∃ a b, F.Ready a b := by
  classical
  let eligible : Finset (Fin n × Fin n) := Finset.univ.filter fun e => F.ahead e.1 e.2 ∧ (P.pt e.1).1 < (P.pt e.2).1
  have hMem (x y : Fin n) (h : F.ahead x y ∧ (P.pt x).1 < (P.pt y).1) : (x,y) ∈ eligible :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  have hNe : eligible.Nonempty := by
    obtain ⟨a,b,hab⟩ := pending
    rcases hab with h | h
    · exact ⟨(a,b),hMem a b h⟩
    · exact ⟨(b,a),hMem b a h⟩
  obtain ⟨⟨a,b⟩,hab,hMin⟩ := eligible.exists_min_image (fun e => crossing P e.1 e.2) hNe
  obtain ⟨hAB,hx⟩ := (Finset.mem_filter.mp hab).2
  refine ⟨a,b,Frontier.ready_of_minimum hChron hGP hAB hx ?_⟩
  intro c d h
  rcases h with h | h
  · exact hMin (c,d) (hMem c d h)
  · exact (hMin (d,c) (hMem d c h)).trans_eq (crossing_comm' P d c)

def Frontier.NextModel (F : Frontier P) (a : Fin n) : Option (Fin n) → Prop
  | none => ∀ b, ¬ F.future a b
  | some b => F.future a b ∧ ∀ c, F.future a c → crossing P a b ≤ crossing P a c

private theorem crossing_between_sides {l a u : Fin n}
    (hla : (P.pt l).1 < (P.pt a).1) (hau : (P.pt a).1 < (P.pt u).1) :
    0 < orient (P.pt a) (P.pt l) (P.pt u) ↔ crossing P a u < crossing P a l := by
  rw [orient_swap,neg_pos,RaySearch.orient_eq_slope_difference hla hau,crossing_comm' P a l]
  change _ ↔ slope (P.pt a) (P.pt u) < slope (P.pt l) (P.pt a)
  have hPos := mul_pos (sub_pos.mpr hla) (sub_pos.mpr hau)
  constructor
  · intro h
    apply lt_of_not_ge
    intro hn
    exact (mul_nonneg hPos.le (sub_nonneg.mpr hn)).not_gt h
  · exact fun h => mul_neg_of_pos_of_neg hPos (sub_neg.mpr h)

theorem nextCrossing_model (F : Frontier P) (L : EmptyTriangleDualSweep.Lines n)
    (hTurn : ∀ a b c, L.leftTurn a b c = true ↔ 0 < orient (P.pt a) (P.pt b) (P.pt c))
    (s : EmptyTriangleDualSweep.State n) (hUpper : F.upperParentModel s.upper) (hLower : F.lowerParentModel s.lower)
    (a : Fin n) : F.NextModel a (EmptyTriangleDualSweep.nextCrossing L s a) := by
  cases hu : s.upper.get a with
  | none =>
    have hUp : F.noUpperStop a := by simpa [Frontier.upperParentModel,hu] using hUpper a
    cases hl : s.lower.get a with
    | none =>
      have hLow : F.noLowerStop a := by simpa [Frontier.lowerParentModel,hl] using hLower a
      simp only [EmptyTriangleDualSweep.nextCrossing,hu,hl,Frontier.NextModel]
      intro c hc
      rcases hc with h | h
      · exact hUp c h.1 h.2
      · exact hLow c h.1 h.2
    | some l =>
      have hLow : F.LowerStop a l := by simpa [Frontier.lowerParentModel,hl] using hLower a
      simp only [EmptyTriangleDualSweep.nextCrossing,hu,hl,Frontier.NextModel]
      refine ⟨Or.inr ⟨hLow.ahead,hLow.shallower⟩,?_⟩
      intro c hc
      rcases hc with h | h
      · exact (hUp c h.1 h.2).elim
      · exact hLow.first c h.1 h.2
  | some u =>
    have hUp : F.UpperStop a u := by simpa [Frontier.upperParentModel,hu] using hUpper a
    cases hl : s.lower.get a with
    | none =>
      have hLow : F.noLowerStop a := by simpa [Frontier.lowerParentModel,hl] using hLower a
      simp only [EmptyTriangleDualSweep.nextCrossing,hu,hl,Frontier.NextModel]
      refine ⟨Or.inl ⟨hUp.ahead,hUp.steeper⟩,?_⟩
      intro c hc
      rcases hc with h | h
      · exact hUp.first c h.1 h.2
      · exact (hLow c h.1 h.2).elim
    | some l =>
      have hLow : F.LowerStop a l := by simpa [Frontier.lowerParentModel,hl] using hLower a
      have hCmp := (hTurn a l u).trans (crossing_between_sides hLow.shallower hUp.steeper)
      by_cases ht : L.leftTurn a l u = true
      · simp only [EmptyTriangleDualSweep.nextCrossing,hu,hl,ite_eq_left ht,Frontier.NextModel]
        refine ⟨Or.inl ⟨hUp.ahead,hUp.steeper⟩,?_⟩
        intro c hc
        rcases hc with h | h
        · exact hUp.first c h.1 h.2
        · exact (hCmp.mp ht).le.trans (hLow.first c h.1 h.2)
      · simp only [EmptyTriangleDualSweep.nextCrossing,hu,hl,ite_eq_right ht,Frontier.NextModel]
        refine ⟨Or.inr ⟨hLow.ahead,hLow.shallower⟩,?_⟩
        intro c hc
        rcases hc with h | h
        · exact (le_of_not_gt (fun he => ht (hCmp.mpr he))).trans (hUp.first c h.1 h.2)
        · exact hLow.first c h.1 h.2

private theorem Frontier.future_ne {F : Frontier P} {a b : Fin n} (h : F.future a b) : a ≠ b := by
  intro he
  subst b
  exact h.elim (fun he => (Nat.lt_irrefl _) he.1) (fun he => (Nat.lt_irrefl _) he.1)

private theorem Frontier.nextModel_strict {F : Frontier P} (hGP : Projection.GeneralPosition P) {a b : Fin n}
    (h : F.NextModel a (some b)) : ∀ d, d ≠ b → F.future a d → crossing P a b < crossing P a d := by
  intro d hd hdF
  exact lt_of_le_of_ne (h.2 d hdF) (crossing_ne (F := F) hGP (Frontier.future_ne h.1) (Frontier.future_ne hdF) hd.symm)

theorem ready_iff (F : Frontier P) (L : EmptyTriangleDualSweep.Lines n)
    (hSlope : ∀ a b, L.slope a < L.slope b ↔ (P.pt a).1 < (P.pt b).1)
    (hTurn : ∀ a b c, L.leftTurn a b c = true ↔ 0 < orient (P.pt a) (P.pt b) (P.pt c))
    (hGP : Projection.GeneralPosition P) (s : EmptyTriangleDualSweep.State n)
    (hUpper : F.upperParentModel s.upper) (hLower : F.lowerParentModel s.lower)
    {a b : Fin n} (hAdjacent : F.position b = F.position a+1) :
    EmptyTriangleDualSweep.ready L s a b = true ↔ F.Ready a b := by
  have hX : L.slope a < L.slope b ↔ (P.pt a).1 < (P.pt b).1 := hSlope a b
  have hNextA := nextCrossing_model F L hTurn s hUpper hLower a
  have hNextB := nextCrossing_model F L hTurn s hUpper hLower b
  simp only [EmptyTriangleDualSweep.ready,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,hX]
  constructor
  · rintro ⟨⟨hSteep,hA⟩,hB⟩
    rw [hA] at hNextA
    rw [hB] at hNextB
    exact ⟨hAdjacent,hSteep,Frontier.nextModel_strict hGP hNextA,Frontier.nextModel_strict hGP hNextB⟩
  · intro h
    have hBefore : F.ahead a b := by change F.position a < F.position b; omega
    refine ⟨⟨h.steeper,?_⟩,?_⟩
    · cases he : EmptyTriangleDualSweep.nextCrossing L s a with
      | none =>
        rw [he] at hNextA
        exact (hNextA b (Or.inl ⟨hBefore,h.steeper⟩)).elim
      | some c =>
        rw [he] at hNextA
        by_cases hc : c = b
        · simp [hc]
        · exact ((h.firstA c hc hNextA.1).not_ge (hNextA.2 b (Or.inl ⟨hBefore,h.steeper⟩))).elim
    · cases he : EmptyTriangleDualSweep.nextCrossing L s b with
      | none =>
        rw [he] at hNextB
        exact (hNextB a (Or.inr ⟨hBefore,h.steeper⟩)).elim
      | some c =>
        rw [he] at hNextB
        by_cases hc : c = a
        · simp [hc]
        · exact ((h.firstB c hc hNextB.1).not_ge (hNextB.2 a (Or.inr ⟨hBefore,h.steeper⟩))).elim

end ConvexLean.EmptyTriangleDualBayGeometry
