import ConvexLean.DriverInvariant

/-! A minimum cannot be skipped by the dynamic event driver. Coverage uses
    the actual status tree, strictly earlier activation, and domination of
    a predecessor that was removed at an earlier parameter. -/
noncomputable section
namespace ConvexLean.DynamicSweep

open scoped List
open ChainReplacement (Layer Entry Threshold key get candidate layer step lineAt)
open MeetingTree (Before After timeOf)
open BalancedStatus (size)
open Directions (Rightward edgeSlope)
open Cost (Counted)

variable {n : Nat}

private def ClockBound (s : Machine n) (time : ℝ) : Prop :=
  ∀ c, s.clock = some c → c.time ≤ time

private theorem sublist_either {α : Type} {u v : α} {xs : List α}
    (hu : u ∈ xs) (hv : v ∈ xs) (hne : u ≠ v) : [u, v] <+ xs ∨ [v, u] <+ xs := by
  induction xs with
  | nil => simp at hu
  | cons a xs ih =>
    rcases List.mem_cons.mp hu with huEq | huTail
    · subst a
      have hv' := (List.mem_cons.mp hv).resolve_left hne.symm
      exact Or.inl ((List.singleton_sublist.mpr hv').cons_cons u)
    · rcases List.mem_cons.mp hv with hvEq | hvTail
      · subst a
        exact Or.inr ((List.singleton_sublist.mpr huTail).cons_cons v)
      · exact (ih huTail hvTail).imp (fun hs => hs.cons a) (fun hs => hs.cons a)

private theorem active_pair_detected {P : Input n} {A : Finset (Fin n)} {t : Layer n} {s : Machine n}
    {u q : Fin n} {ru rq time : ℝ} (hx : Function.Injective fun i => (P.pt i).1)
    (inv : Invariant P A t s) (hClock : ClockBound s time) (hRoot : (time : WithTop ℝ) ≤ timeOf s.status.active.root.next)
    (hu : u ∈ s.status.active.lines) (hq : q ∈ s.status.active.lines) (hX : Rightward P (u, q))
    (hru : threshold t u = some ru) (hrq : threshold t q = some rq) (hEarlyU : ru < time) (hEarlyQ : rq < time)
    (hTie : lineAt P u time = lineAt P q time) : timeOf s.status.active.root.next = (time : WithTop ℝ) := by
  have hne : u ≠ q := fun he => hX.ne (congrArg (fun v => (P.pt v).1) he)
  have hWhen := inv.timing
  have hBefore : s.status.active.lines.Pairwise (Before P time) := by
    cases hc : s.clock with
    | none =>
      rw [Timing, hc] at hWhen
      rw [hWhen] at hu
      simp at hu
    | some c =>
      rcases lt_or_eq_of_le (hClock c hc) with hLater | hSame
      · exact before_when_advancing hx inv hc hLater hRoot
      · rw [Timing, hc] at hWhen
        rcases c with ⟨oldTime, phase⟩
        cases phase with
        | meetings => exact hSame ▸ hWhen.2.1
        | activations =>
          have hDistinct : OldSeparated P t time s.status.active.lines := hSame ▸ hWhen.2.2.2
          exact (hDistinct u hu q hq hne ru rq hru hrq hEarlyU hEarlyQ hTie).elim
  have hSub : [u, q] <+ s.status.active.lines := by
    rcases sublist_either hu hq hne with h | h
    · exact h
    · have hRev := (List.pairwise_cons.mp (hBefore.sublist h)).1 u (by simp)
      exact (hX.not_gt (hRev.2 hTie.symm)).elim
  exact MeetingTree.root_detects inv.balanced.valid hBefore hSub hTie

private theorem active_when_no_earlier_pending {P : Input n} {A : Finset (Fin n)} {t : Layer n} {s : Machine n}
    (inv : Invariant P A t s) {u : Fin n} {r : ℝ} (hr : threshold t u = some r)
    (hn : get s.status.answers u = none) (hPending : ∀ a ∈ s.pending, r < a.time) :
    u ∈ s.status.active.lines := by
  rcases inv.classified u r hr hn with hu | hu
  · exact hu
  · exact (lt_irrefl _ (hPending ⟨u, r⟩ hu)).elim

private theorem pick_cannot_skip {P : Input n} {A : Finset (Fin n)} {t : Layer n} {s : Machine n}
    {u q : Fin n} {ru rq time : ℝ} {e : Event n} (hx : Function.Injective fun i => (P.pt i).1)
    (inv : Invariant P A t s) (hClock : ClockBound s time)
    (hNoneU : get s.status.answers u = none) (hNoneQ : get s.status.answers q = none)
    (hX : Rightward P (u, q)) (hru : threshold t u = some ru) (hrq : threshold t q = some rq)
    (hEarlyU : ru < time) (hEarlyQ : rq < time) (hPairTime : edgeSlope P (u, q) = time)
    (hPick : pick s = some e) : e.time ≤ time := by
  apply le_of_not_gt
  intro hLater
  have hU := active_when_no_earlier_pending inv hru hNoneU (fun a ha => (hEarlyU.trans hLater).trans_le
    (pick_le_pending hPick inv.waiting_order ha))
  have hQ := active_when_no_earlier_pending inv hrq hNoneQ (fun a ha => (hEarlyQ.trans hLater).trans_le
    (pick_le_pending hPick inv.waiting_order ha))
  have hRoot := pick_le_root hPick
  have hLe : (time : WithTop ℝ) ≤ e.time := WithTop.coe_le_coe.mpr hLater.le
  rw [active_pair_detected hx inv hClock (hLe.trans hRoot) hU hQ hX hru hrq hEarlyU hEarlyQ
    ((ChainReplacement.meeting_iff hX).mpr hPairTime)] at hRoot
  exact hLater.not_ge (WithTop.coe_le_coe.mp hRoot)

private theorem halt_cannot_leave_open {P : Input n} {A : Finset (Fin n)} {t : Layer n} {s : Machine n}
    {u q : Fin n} {ru rq time : ℝ} (hx : Function.Injective fun i => (P.pt i).1)
    (inv : Invariant P A t s) (hClock : ClockBound s time)
    (hNoneU : get s.status.answers u = none) (hNoneQ : get s.status.answers q = none)
    (hX : Rightward P (u, q)) (hru : threshold t u = some ru) (hrq : threshold t q = some rq)
    (hEarlyU : ru < time) (hEarlyQ : rq < time) (hPairTime : edgeSlope P (u, q) = time)
    (hStop : pick s = none) : False := by
  obtain ⟨hEmpty, hNoMeeting⟩ := pick_none hStop
  have hU := active_when_no_earlier_pending inv hru hNoneU (by simp [hEmpty])
  have hQ := active_when_no_earlier_pending inv hrq hNoneQ (by simp [hEmpty])
  have hRoot : (time : WithTop ℝ) ≤ timeOf s.status.active.root.next := by simp [hNoMeeting, timeOf]
  have hTie := (ChainReplacement.meeting_iff hX).mpr hPairTime
  have h := active_pair_detected hx inv hClock hRoot hU hQ hX hru hrq hEarlyU hEarlyQ hTie
  simp [hNoMeeting, timeOf] at h

private theorem keeps_answer {P : Input n} {A : Finset (Fin n)} {t : Layer n} {s : Machine n}
    {q : Fin n} {c : Entry n} {e : Event n} (hx : Function.Injective fun i => (P.pt i).1)
    (inv : Invariant P A t s) (he : pick s = some e) (hOld : get s.status.answers q = some c) :
    get (dispatch P s e).out.status.answers q = some c := by
  cases e with
  | activate a => exact hOld
  | meet m =>
    obtain ⟨hBefore, _⟩ := meeting_ready hx inv he
    obtain ⟨pre, keep, removed, post, hLines, _, _, _, _, _, _, _, hAnswer, _⟩ :=
      StatusEvents.collide_spec inv.balanced (pick_meeting he).1 hBefore
    have hAbsent : q ∉ removed := by
      intro hq
      have hOldActive : q ∈ s.status.active.lines := by rw [hLines]; simp [hq]
      have hNone := (inv.active q hOldActive).1
      rw [hOld] at hNone
      cases hNone
    change get (StatusEvents.collide P m s.status).out.answers q = some c
    simp [hAnswer, hAbsent, hOld]

private theorem entry_minimal {P : Input n} {A : Finset (Fin n)} {t : Layer n}
    {q u : Fin n} {c chosen : Entry n} (hStep : get (step P A t) q = some chosen)
    (hc : candidate P A t q u = some c) : chosen.last ≤ c.last := by
  obtain ⟨old, hold, hq, hX, hL, rfl⟩ := (ChainReplacement.candidate_iff _ _ _ _ _ _).mp hc
  obtain ⟨v, hv, hm⟩ := ChainReplacement.step_min hold hq hX hL
  rw [hStep] at hv
  exact (Option.some.inj hv).symm ▸ hm

private def Protected (s : Machine n) (u q : Fin n) (time : ℝ) : Prop :=
  (∃ c, get s.status.answers q = some c ∧ c.last = (time : Threshold)) ∨
    (get s.status.answers u = none ∧ get s.status.answers q = none ∧ ClockBound s time)

private theorem preserve_minimum {P : Input n} {A : Finset (Fin n)} {t : Layer n} {s : Machine n}
    {u q : Fin n} {ru rq time : ℝ} {e : Event n} {chosen : Entry n}
    (hx : Function.Injective fun i => (P.pt i).1) (allowed : AllowedLayer A t)
    (inv : Invariant P A t s) (h : Protected s u q time) (he : pick s = some e)
    (hStep : get (step P A t) q = some chosen) (hBest : chosen.last = (time : Threshold))
    (hX : Rightward P (u, q)) (hru : threshold t u = some ru) (hrq : threshold t q = some rq)
    (hEarlyU : ru < time) (hEarlyQ : rq < time) (hPairTime : edgeSlope P (u, q) = time) :
    Protected (dispatch P s e).out u q time := by
  rcases h with ⟨c, hc, ht⟩ | ⟨hNoneU, hNoneQ, hClock⟩
  · exact Or.inl ⟨c, keeps_answer hx inv he hc, ht⟩
  have hTime := pick_cannot_skip hx inv hClock hNoneU hNoneQ hX hru hrq hEarlyU hEarlyQ hPairTime he
  cases e with
  | activate a =>
    refine Or.inr ⟨hNoneU, hNoneQ, fun c hc => ?_⟩
    change some (⟨a.time, .activations⟩ : Clock) = some c at hc
    obtain rfl := Option.some.inj hc
    exact hTime
  | meet m =>
    obtain ⟨hBefore, _⟩ := meeting_ready hx inv he
    obtain ⟨pre, keep, removed, post, hLines, _, hPre, hBlock, hPost, hKeep, _, _, hAnswer, _⟩ :=
      StatusEvents.collide_spec inv.balanced (pick_meeting he).1 hBefore
    let next := (dispatch P s (.meet m)).out
    have hGet (v : Fin n) : get next.status.answers v =
        if v ∈ removed then some ⟨(m.time : ℝ), some keep⟩ else get s.status.answers v := hAnswer v
    have hInv : Invariant P A t next := (meeting_transition hx allowed inv he).invariant
    have hMt : m.time ≤ time := hTime
    by_cases hqRemoved : q ∈ removed
    · have hActual : get next.status.answers q = some ⟨(m.time : ℝ), some keep⟩ := by simp [hGet, hqRemoved]
      obtain ⟨v, hv⟩ := hInv.sound q _ hActual
      have hLower := entry_minimal hStep hv
      rw [hBest] at hLower
      have hEq := hMt.antisymm (WithBot.coe_le_coe.mp hLower)
      exact Or.inl ⟨_, hActual, by simp [hEq]⟩
    · refine Or.inr ⟨?_, ?_, fun c hc => ?_⟩
      · have huNot : u ∉ removed := by
          intro huRemoved
          rcases lt_or_eq_of_le hMt with hPrior | hSame
          · have hPay : get next.status.answers u = some ⟨(m.time : ℝ), some keep⟩ := by simp [hGet, huRemoved]
            obtain ⟨v, hCand⟩ := hInv.sound u _ hPay
            obtain ⟨old, ho, _, hTwoX, hLow, hRecorded⟩ :=
              (ChainReplacement.candidate_iff _ _ _ _ _ _).mp hCand
            have hMeetKey : (m.time : Threshold) = key P (v, u) := congrArg Entry.last hRecorded
            have hFirst : key P (v, u) < key P (u, q) := by
              rw [← hMeetKey]
              simp [key, hPairTime, hPrior]
            obtain ⟨hChord, hCan, hBetter⟩ := ChainReplacement.removed_tail_dominated hTwoX hX hLow hFirst
            have he' := (ChainReplacement.candidate_iff P A t q v ⟨key P (v, q), some v⟩).mpr
              ⟨old, ho, allowed q rq hrq, hChord, hCan, rfl⟩
            have hMin := entry_minimal hStep he'
            rw [hBest] at hMin
            exact hBetter.not_ge (by simpa [key, hPairTime] using hMin)
          · have hActiveQ := active_when_no_earlier_pending inv hrq hNoneQ (fun a ha =>
              hEarlyQ.trans_le (hSame ▸ pick_le_pending he inv.waiting_order ha))
            have hTie := (ChainReplacement.meeting_iff (time := m.time) hX).mpr (hPairTime.trans hSame.symm)
            have hBlockQ := hTie.symm.trans (hBlock u (List.mem_cons_of_mem _ huRemoved))
            rw [hLines] at hActiveQ
            rcases List.mem_append.mp hActiveQ with hActiveQ | hActiveQ
            · rcases List.mem_append.mp hActiveQ with hActiveQ | hActiveQ
              · exact (hPre q hActiveQ).ne hBlockQ
              · rcases List.mem_cons.mp hActiveQ with he | hRemoved
                · exact hX.not_gt (he.symm ▸ hKeep u huRemoved)
                · exact hqRemoved hRemoved
            · exact (hPost q hActiveQ).ne hBlockQ.symm
        change get next.status.answers u = none
        rw [hGet, ite_eq_right huNot]
        exact hNoneU
      · change get next.status.answers q = none
        rw [hGet, ite_eq_right hqRemoved]
        exact hNoneQ
      · change some (⟨m.time, .meetings⟩ : Clock) = some c at hc
        obtain rfl := Option.some.inj hc
        exact hMt

private theorem execute_protects {P : Input n} {A : Finset (Fin n)} {t : Layer n} {s : Machine n}
    {u q : Fin n} {ru rq time : ℝ} {chosen : Entry n} (fuel : Nat)
    (hx : Function.Injective fun i => (P.pt i).1) (allowed : AllowedLayer A t)
    (inv : Invariant P A t s) (h : Protected s u q time)
    (hStep : get (step P A t) q = some chosen) (hBest : chosen.last = (time : Threshold))
    (hX : Rightward P (u, q)) (hru : threshold t u = some ru) (hrq : threshold t q = some rq)
    (hEarlyU : ru < time) (hEarlyQ : rq < time) (hPairTime : edgeSlope P (u, q) = time) :
    Protected (execute P fuel s).out u q time := by
  induction fuel generalizing s with
  | zero => exact h
  | succ fuel ih =>
    cases he : pick s with
    | none => simpa [execute, he] using h
    | some e =>
      simp only [execute, he]
      exact ih (dispatch_transition hx allowed inv he).invariant
        (preserve_minimum hx allowed inv h he hStep hBest hX hru hrq hEarlyU hEarlyQ hPairTime)

private theorem positive_entry_real {P : Input n} {A : Finset (Fin n)} {p q : Fin n}
    {θ : Threshold} {l : Nat} (hPositive : 0 < l) {c : Entry n}
    (h : get (layer P A p θ l) q = some c) : ∃ time : ℝ, c.last = (time : Threshold) := by
  cases l with
  | zero => simp at hPositive
  | succ l =>
    rw [ChainReplacement.layer_succ] at h
    obtain ⟨u, old, hget, hq, hx, hs, rfl⟩ := ChainReplacement.step_chosen h
    exact ⟨edgeSlope P (u, q), rfl⟩

theorem run_sound {P : Input n} {A : Finset (Fin n)} {t : Layer n} {q : Fin n} {c : Entry n}
    (hx : Function.Injective fun i => (P.pt i).1) (allowed : AllowedLayer A t)
    (h : get (run P t).out q = some c) : ∃ u, candidate P A t q u = some c := by
  let s := initial (prepare t).out
  have hMass : mass s ≤ 2 * n + 1 := by
    have hn := prepare_size t
    change 2 * (prepare t).out.length + size (MeetingTree.Tree.nil : MeetingTree.Tree n) ≤ _
    simp only [BalancedStatus.size_nil, Nat.add_zero]
    omega
  have hInit : Invariant P A t s := initial_invariant P A t
  exact ((execute_spec _ hx allowed hInit hMass).1.sound q c h)

theorem run_attains_dynamic {P : Input n} {A : Finset (Fin n)} {p q : Fin n} {θ : Threshold} {l : Nat}
    (hx : Function.Injective fun i => (P.pt i).1) (hPositive : 0 < l) {chosen : Entry n}
    (hStep : get (step P A (layer P A p θ l)) q = some chosen) :
    ∃ c, get (run P (layer P A p θ l)).out q = some c ∧ c.last = chosen.last := by
  let t := layer P A p θ l
  let s := initial (prepare t).out
  let fuel := 2 * n + 1
  obtain ⟨u, old, ho, hq, hX, hLast, hChosen⟩ := ChainReplacement.step_chosen hStep
  let time := edgeSlope P (u, q)
  have hBest : chosen.last = (time : Threshold) := by rw [hChosen]; rfl
  have hAllowed : AllowedLayer A t := layer_allowed P A p θ l
  obtain ⟨ru, hRU⟩ := positive_entry_real hPositive ho
  obtain ⟨target, hTarget, hTargetActive⟩ := ChainReplacement.target_activated hPositive ho hq hX hLast
  obtain ⟨rq, hRQ⟩ := positive_entry_real hPositive hTarget
  have hru : threshold t u = some ru := threshold_iff.mpr ⟨old, ho, hRU⟩
  have hrq : threshold t q = some rq := threshold_iff.mpr ⟨target, hTarget, hRQ⟩
  have hEarlyU : ru < time := by rw [hRU] at hLast; exact WithBot.coe_lt_coe.mp hLast
  have hEarlyQ : rq < time := by rw [hRQ] at hTargetActive; exact WithBot.coe_lt_coe.mp hTargetActive
  have hInit : Invariant P A t s := initial_invariant P A t
  have hSafe : Protected s u q time := by
    apply Or.inr
    simp [s, initial, ChainReplacement.get, ClockBound]
  have hRun := execute_protects fuel hx hAllowed hInit hSafe hStep hBest hX hru hrq hEarlyU hEarlyQ rfl
  have hMass : mass s ≤ fuel := by
    have hn := prepare_size t
    change 2 * (prepare t).out.length + size (MeetingTree.Tree.nil : MeetingTree.Tree n) ≤ 2 * n + 1
    simp only [BalancedStatus.size_nil, Nat.add_zero]
    omega
  obtain ⟨hInv, hHalt, _⟩ := execute_spec fuel hx hAllowed hInit hMass
  rcases hRun with ⟨c, hc, hr⟩ | ⟨hU, hQ, hClock⟩
  · exact ⟨c, hc, hr.trans hBest.symm⟩
  · exact (halt_cannot_leave_open hx hInv hClock hU hQ hX hru hrq hEarlyU hEarlyQ rfl hHalt).elim

theorem run_score_dynamic {P : Input n} {A : Finset (Fin n)} {p q : Fin n} {θ : Threshold} {l : Nat}
    (hx : Function.Injective fun i => (P.pt i).1) (hPositive : 0 < l) :
    (get (run P (layer P A p θ l)).out q).map Entry.last =
      (get (layer P A p θ (l + 1)) q).map Entry.last := by
  rw [ChainReplacement.layer_succ]
  cases hs : get (step P A (layer P A p θ l)) q with
  | none =>
    cases hr : get (run P (layer P A p θ l)).out q with
    | none => rfl
    | some c =>
      obtain ⟨u, hu⟩ := run_sound hx (layer_allowed P A p θ l) hr
      obtain ⟨old, hold, hq, hX, hLast, _⟩ := (ChainReplacement.candidate_iff _ _ _ _ _ _).mp hu
      obtain ⟨best, hb, _⟩ := ChainReplacement.step_min hold hq hX hLast
      rw [hs] at hb
      cases hb
  | some c =>
    obtain ⟨actual, hActual, hLast⟩ := run_attains_dynamic hx hPositive hs
    simp [hActual, hLast]

/-- Both clauses are about the same dynamic execution of a positive layer. -/
theorem positive_layer_verified {P : Input n} {A : Finset (Fin n)} {p : Fin n} {θ : Threshold} {l : Nat}
    (hx : Function.Injective fun i => (P.pt i).1) (hPositive : 0 < l) :
    (∀ q, (get (run P (layer P A p θ l)).out q).map Entry.last =
      (get (layer P A p θ (l + 1)) q).map Entry.last) ∧
    (∀ q c, get (run P (layer P A p θ l)).out q = some c →
        ∃ u, candidate P A (layer P A p θ l) q u = some c) ∧
    (run P (layer P A p θ l)).steps ≤ 2100 * (n + 1) * ((n + 1).log2 + 1) :=
  ⟨fun _ => run_score_dynamic hx hPositive, fun _ _ => run_sound hx (layer_allowed P A p θ l),
    run_steps hx (layer_allowed P A p θ l)⟩

/-- Lemma 6.3's layer operation. It consumes the supplied layer, using the
    direct one-predecessor scan at zero and the dynamic AVL driver later. -/
def nextLayer (P : Input n) (A : Finset (Fin n)) (p : Fin n) (θ : Threshold) (l : Nat)
    (provided : Layer n) : Counted (Layer n) :=
  match l with
  | 0 => ⟨ChainReplacement.firstLayer P A p θ, 64 * n + 32⟩
  | _ + 1 => run P provided

/-- Given a correct old layer, the concrete layer operation computes every
    minimum and a feasible minimizing predecessor within a uniform charge. -/
theorem nextLayer_verified {P : Input n} {A : Finset (Fin n)} {p : Fin n} {θ : Threshold} {l : Nat}
    {provided : Layer n} (hx : Function.Injective fun i => (P.pt i).1)
    (hOld : provided = layer P A p θ l) :
    let computed := nextLayer P A p θ l provided
    (∀ q, (get computed.out q).map Entry.last = (get (layer P A p θ (l + 1)) q).map Entry.last) ∧
    (∀ q c, get computed.out q = some c → ∃ u, candidate P A provided q u = some c) ∧
    computed.steps ≤ 2100 * (n + 1) * ((n + 1).log2 + 1) := by
  subst provided
  cases l with
  | zero =>
    refine ⟨fun q => congrArg (Option.map Entry.last) (ChainReplacement.firstLayer_correct P A p q θ), ?_, ?_⟩
    · intro q c hc
      have ht : get (step P A (layer P A p θ 0)) q = some c := by
        change get (ChainReplacement.firstLayer P A p θ) q = some c at hc
        simpa using (ChainReplacement.firstLayer_correct P A p q θ).symm.trans hc
      obtain ⟨u, old, hGet, hq, hX, hLast, hEntry⟩ := ChainReplacement.step_chosen ht
      exact ⟨u, (ChainReplacement.candidate_iff _ _ _ _ _ _).mpr ⟨old, hGet, hq, hX, hLast, hEntry⟩⟩
    · change 64 * n + 32 ≤ _
      have hBound := Nat.mul_le_mul_left (2100 * (n + 1)) (show 1 ≤ (n + 1).log2 + 1 by omega)
      omega
  | succ l => exact positive_layer_verified hx (Nat.succ_pos l)

end ConvexLean.DynamicSweep
