import ConvexLean.DynamicSweep

/-! State invariants for the dynamic driver. The clock distinguishes
    meetings from activations at the same parameter. -/
noncomputable section
namespace ConvexLean.DynamicSweep

open BalancedStatus (Balanced size)
open ChainReplacement (Layer Entry Threshold key get candidate layer lineAt)
open MeetingTree (Meeting Before After timeOf)
open Cost (Counted)

variable {n : Nat}

def Earlier (t : Layer n) (time : ℝ) (xs : List (Fin n)) : Prop :=
  ∀ u ∈ xs, ∀ r, threshold t u = some r → r < time

def UpTo (t : Layer n) (time : ℝ) (xs : List (Fin n)) : Prop :=
  ∀ u ∈ xs, ∀ r, threshold t u = some r → r ≤ time

def OldSeparated (P : Input n) (t : Layer n) (time : ℝ) (xs : List (Fin n)) : Prop :=
  ∀ u ∈ xs, ∀ v ∈ xs, u ≠ v → ∀ ru rv,
    threshold t u = some ru → threshold t v = some rv → ru < time → rv < time →
      lineAt P u time ≠ lineAt P v time

def Timing (P : Input n) (t : Layer n) (s : Machine n) : Prop :=
  match s.clock with
  | none => s.status.active.lines = []
  | some c =>
    (∀ a ∈ s.pending, c.time ≤ a.time) ∧
      match c.phase with
      | .meetings => s.status.active.lines.Pairwise (Before P c.time) ∧ Earlier t c.time s.status.active.lines
      | .activations => s.status.active.lines.Pairwise (After P c.time) ∧ UpTo t c.time s.status.active.lines ∧
          OldSeparated P t c.time s.status.active.lines

structure Invariant (P : Input n) (A : Finset (Fin n)) (t : Layer n) (s : Machine n) : Prop where
  balanced : Balanced P s.status.active
  nodup : s.status.active.lines.Nodup
  waiting_order : s.pending.Pairwise fun a b => a.time ≤ b.time
  waiting_nodup : (s.pending.map Activation.vertex).Nodup
  waiting_threshold : ∀ a ∈ s.pending, threshold t a.vertex = some a.time
  waiting_disjoint : ∀ a ∈ s.pending, a.vertex ∉ s.status.active.lines ∧ get s.status.answers a.vertex = none
  active : ∀ u ∈ s.status.active.lines, get s.status.answers u = none ∧ ∃ r, threshold t u = some r
  classified : ∀ u time, threshold t u = some time → get s.status.answers u = none →
    u ∈ s.status.active.lines ∨ (⟨u, time⟩ : Activation n) ∈ s.pending
  sound : ∀ q c, get s.status.answers q = some c → ∃ u, candidate P A t q u = some c
  timing : Timing P t s

theorem initial_invariant (P : Input n) (A : Finset (Fin n)) (t : Layer n) :
    Invariant P A t (initial (prepare t).out) := by
  refine ⟨.nil, List.nodup_nil, prepare_order t, prepare_nodup t, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · exact fun a ha => (prepare_membership t a).mp ha
  · intro a _
    simp [initial, MeetingTree.Tree.lines, ChainReplacement.get]
  · simp [initial, MeetingTree.Tree.lines]
  · intro u time ht _
    exact Or.inr ((prepare_membership t ⟨u, time⟩).mpr ht)
  · intro q c hc
    simp [initial, ChainReplacement.get] at hc

private theorem pending_head_le {as : List (Activation n)} {a b : Activation n}
    (h : (a :: as).Pairwise fun u v => u.time ≤ v.time) (hb : b ∈ a :: as) : a.time ≤ b.time := by
  rcases List.mem_cons.mp hb with rfl | hb
  · exact le_rfl
  · exact (List.pairwise_cons.mp h).1 b hb

theorem pick_le_pending {s : Machine n} {e : Event n} {a : Activation n}
    (h : pick s = some e) (hOrder : s.pending.Pairwise fun u v => u.time ≤ v.time)
    (ha : a ∈ s.pending) : e.time ≤ a.time := by
  cases e with
  | activate first =>
    obtain ⟨rest, hPending, _⟩ := pick_activation h
    rw [hPending] at hOrder ha
    exact pending_head_le hOrder ha
  | meet m =>
    have hHead := (pick_meeting h).2
    cases hPending : s.pending with
    | nil => simp [hPending] at ha
    | cons first rest =>
      rw [hPending] at hOrder ha hHead
      exact (hHead first (by simp) rfl).trans (pending_head_le hOrder ha)

theorem pick_le_root {s : Machine n} {e : Event n} (h : pick s = some e) :
    (e.time : WithTop ℝ) ≤ timeOf s.status.active.root.next := by
  cases e with
  | meet m => simp [(pick_meeting h).1, Event.time, timeOf]
  | activate a => exact (pick_activation h).choose_spec.2.le

private theorem root_strictly_after {P : Input n} {s : Machine n} {time : ℝ}
    (h : Balanced P s.status.active) (ord : s.status.active.lines.Pairwise (After P time)) :
    (time : WithTop ℝ) < timeOf s.status.active.root.next := by
  cases hm : s.status.active.root.next with
  | none => simp [hm, timeOf]
  | some m =>
    obtain ⟨he, ht⟩ := (MeetingTree.root_spec h.valid).2.2.2 m hm
    have hh := MeetingTree.strictly_future_candidate ord m.pair he
    rwa [ht] at hh

theorem clock_le_picked {P : Input n} {A : Finset (Fin n)} {t : Layer n} {s : Machine n}
    {c : Clock} {e : Event n} (inv : Invariant P A t s) (hc : s.clock = some c)
    (he : pick s = some e) : c.time ≤ e.time := by
  have hWhen := inv.timing
  rw [Timing, hc] at hWhen
  cases e with
  | activate a =>
    obtain ⟨rest, hPending, _⟩ := pick_activation he
    exact hWhen.1 a (by simp [hPending])
  | meet m =>
    have hm := (pick_meeting he).1
    rcases c with ⟨time, phase⟩
    cases phase with
    | meetings =>
      have hBefore := hWhen.2.1
      have hLower := MeetingTree.le_root_time inv.balanced.valid (time : WithTop ℝ)
        (MeetingTree.no_past_candidate hBefore)
      simpa [hm, timeOf, Event.time] using hLower
    | activations =>
      have hs := root_strictly_after inv.balanced hWhen.2.1
      simpa [hm, timeOf, Event.time] using hs.le

theorem before_when_advancing {P : Input n} {A : Finset (Fin n)} {t : Layer n} {s : Machine n}
    {c : Clock} {time : ℝ} (hx : Function.Injective fun i => (P.pt i).1)
    (inv : Invariant P A t s) (hc : s.clock = some c) (hTime : c.time < time)
    (hRoot : (time : WithTop ℝ) ≤ timeOf s.status.active.root.next) :
    s.status.active.lines.Pairwise (Before P time) := by
  have hWhen := inv.timing
  rw [Timing, hc] at hWhen
  have hOrder : s.status.active.lines.Pairwise (After P c.time) := by
    rcases c with ⟨previous, phase⟩
    cases phase with
    | meetings =>
      have hr : (previous : WithTop ℝ) < timeOf s.status.active.root.next :=
        (show (previous : WithTop ℝ) < time by simpa using hTime).trans_le hRoot
      exact (MeetingTree.strict_after_meetings inv.balanced.valid hWhen.2.1 hr).imp
        (fun ht => ⟨ht.le, fun he => (ht.ne he).elim⟩)
    | activations => exact hWhen.2.1
  exact MeetingTree.advance_before inv.balanced.valid hx inv.nodup hOrder hTime hRoot

theorem meeting_ready {P : Input n} {A : Finset (Fin n)} {t : Layer n} {s : Machine n} {m : Meeting n}
    (hx : Function.Injective fun i => (P.pt i).1) (inv : Invariant P A t s) (h : pick s = some (.meet m)) :
    s.status.active.lines.Pairwise (Before P m.time) ∧ Earlier t m.time s.status.active.lines := by
  have hWhen := inv.timing
  cases hc : s.clock with
  | none => simp only [Timing, hc] at hWhen; simp [hWhen, Earlier]
  | some c =>
    rw [Timing, hc] at hWhen
    have hTime : c.time ≤ m.time := clock_le_picked inv hc h
    rcases lt_or_eq_of_le hTime with hLater | hSame
    · refine ⟨before_when_advancing hx inv hc hLater (pick_le_root h), ?_⟩
      have hUpTo : UpTo t c.time s.status.active.lines := by
        rcases c with ⟨time, phase⟩
        cases phase with
        | meetings => exact fun u hu r hr => (hWhen.2.2 u hu r hr).le
        | activations => exact hWhen.2.2.1
      exact fun u hu r hr => (hUpTo u hu r hr).trans_lt hLater
    · rcases c with ⟨time, phase⟩
      cases phase with
      | meetings => exact hSame ▸ hWhen.2
      | activations =>
        have hs := root_strictly_after inv.balanced hWhen.2.1
        rw [(pick_meeting h).1] at hs
        exact ((show time < m.time by simpa [timeOf] using hs).ne hSame).elim

private theorem separated_of_strict {P : Input n} {t : Layer n} {time : ℝ} {xs : List (Fin n)}
    (h : xs.Pairwise fun u v => lineAt P u time < lineAt P v time) : OldSeparated P t time xs := by
  have hn : (xs.map fun u => lineAt P u time).Nodup := List.pairwise_map.mpr (h.imp fun ht => ht.ne)
  intro u hu v hv hne _ _ _ _ _ _ he
  exact hne (List.inj_on_of_nodup_map hn hu hv he)

theorem activation_ready {P : Input n} {A : Finset (Fin n)} {t : Layer n} {s : Machine n} {a : Activation n}
    (hx : Function.Injective fun i => (P.pt i).1) (inv : Invariant P A t s) (h : pick s = some (.activate a)) :
    s.status.active.lines.Pairwise (After P a.time) ∧ UpTo t a.time s.status.active.lines ∧
      OldSeparated P t a.time s.status.active.lines := by
  have hWhen := inv.timing
  have hStrictRoot := (pick_activation h).choose_spec.2
  cases hc : s.clock with
  | none => simp only [Timing, hc] at hWhen; simp [hWhen, UpTo, OldSeparated]
  | some c =>
    rw [Timing, hc] at hWhen
    have hTime : c.time ≤ a.time := clock_le_picked inv hc h
    rcases lt_or_eq_of_le hTime with hLater | hSame
    · have hb := before_when_advancing hx inv hc hLater (pick_le_root h)
      have hStrict := MeetingTree.strict_after_meetings inv.balanced.valid hb hStrictRoot
      have hUpTo : UpTo t c.time s.status.active.lines := by
        rcases c with ⟨time, phase⟩
        cases phase with
        | meetings => exact fun u hu r hr => (hWhen.2.2 u hu r hr).le
        | activations => exact hWhen.2.2.1
      exact ⟨hStrict.imp (fun ht => ⟨ht.le, fun he => (ht.ne he).elim⟩),
        fun u hu r hr => (hUpTo u hu r hr).trans hLater.le, separated_of_strict hStrict⟩
    · rcases c with ⟨time, phase⟩
      cases phase with
      | meetings =>
        have hb : s.status.active.lines.Pairwise (Before P a.time) := hSame ▸ hWhen.2.1
        have hStrict := MeetingTree.strict_after_meetings inv.balanced.valid hb hStrictRoot
        have hEarly : Earlier t a.time s.status.active.lines := hSame ▸ hWhen.2.2
        exact ⟨hStrict.imp (fun ht => ⟨ht.le, fun he => (ht.ne he).elim⟩),
          fun u hu r hr => (hEarly u hu r hr).le, separated_of_strict hStrict⟩
      | activations => exact hSame ▸ hWhen.2

private theorem log_mono {a b : Nat} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases ha : a = 0
  · simp [ha]
  · have hb : b ≠ 0 := by omega
    exact (Nat.le_log2 hb).mpr (((Nat.le_log2 ha).mp le_rfl).trans h)

theorem Invariant.active_size {P : Input n} {A : Finset (Fin n)} {t : Layer n} {s : Machine n}
    (h : Invariant P A t s) : size s.status.active ≤ n := by
  rw [h.balanced.size_eq, ← List.toFinset_card_of_nodup h.nodup]
  simpa using s.status.active.lines.toFinset.card_le_univ

def eventBudget (n : Nat) : Nat := 900 * ((n + 1).log2 + 1)

structure Transition (P : Input n) (A : Finset (Fin n)) (t : Layer n) (s : Machine n) (e : Event n) : Prop where
  invariant : Invariant P A t (dispatch P s e).out
  decrease : mass (dispatch P s e).out < mass s
  steps : (dispatch P s e).steps + 24 ≤ eventBudget n * (mass s - mass (dispatch P s e).out)

theorem activation_transition {P : Input n} {A : Finset (Fin n)} {t : Layer n} {s : Machine n} {a : Activation n}
    (hx : Function.Injective fun i => (P.pt i).1) (inv : Invariant P A t s) (he : pick s = some (.activate a)) :
    Transition P A t s (.activate a) := by
  obtain ⟨rest, hPending, hRoot⟩ := pick_activation he
  obtain ⟨hOrder, hUp, hOlder⟩ := activation_ready hx inv he
  have ha : a ∈ s.pending := by simp [hPending]
  have hA := inv.waiting_threshold a ha
  have hFresh := (inv.waiting_disjoint a ha).1
  let edited := StatusEvents.insertActive P a.time a.vertex s.status.active
  obtain ⟨hBalanced, hAfter, hLength, hMembers⟩ := StatusEvents.insertActive_spec hx inv.balanced hOrder hFresh
  have hWaiting := inv.waiting_order
  rw [hPending] at hWaiting
  have hPendingNodup := inv.waiting_nodup
  rw [hPending, List.map_cons] at hPendingNodup
  obtain ⟨hUnique, hListUnique⟩ := List.nodup_cons.mp hPendingNodup
  have hDifferent (b : Activation n) (hb : b ∈ rest) : b.vertex ≠ a.vertex := by
    intro eq
    exact hUnique (List.mem_map.mpr ⟨b, hb, eq⟩)
  let out : Machine n := ⟨⟨edited.out, s.status.answers⟩, rest, some ⟨a.time, .activations⟩⟩
  have hDispatch : (dispatch P s (.activate a)).out = out := by simp [dispatch, out, hPending, edited]
  have hClock : Timing P t out := by
    refine ⟨(List.pairwise_cons.mp hWaiting).1, hAfter, ?_, ?_⟩
    · intro u hu r hr
      rcases (hMembers u).mp hu with rfl | hu
      · exact (Option.some.inj (hr.symm.trans hA)).le
      · exact hUp u hu r hr
    · intro u hu v hv hne ru rv hru hrv htu htv
      have hu' : u ∈ s.status.active.lines := by
        rcases (hMembers u).mp hu with rfl | hu
        · exact (htu.ne (Option.some.inj (hru.symm.trans hA))).elim
        · exact hu
      have hv' : v ∈ s.status.active.lines := by
        rcases (hMembers v).mp hv with rfl | hv
        · exact (htv.ne (Option.some.inj (hrv.symm.trans hA))).elim
        · exact hv
      exact hOlder u hu' v hv' hne ru rv hru hrv htu htv
  have hInv : Invariant P A t out := by
    refine ⟨hBalanced, hAfter.imp ?_, (List.pairwise_cons.mp hWaiting).2, hListUnique, ?_, ?_, ?_, ?_, inv.sound, hClock⟩
    · intro u v huv heq
      subst v
      exact (lt_irrefl _) (huv.2 rfl)
    · intro b hb
      exact inv.waiting_threshold b (by rw [hPending]; exact List.mem_cons_of_mem _ hb)
    · intro b hb
      have hh : b ∈ s.pending := by rw [hPending]; exact List.mem_cons_of_mem _ hb
      have hOld := inv.waiting_disjoint b hh
      exact ⟨fun hm => ((hMembers _).mp hm).elim (hDifferent _ hb) hOld.1, hOld.2⟩
    · intro u hu
      rcases (hMembers u).mp hu with rfl | hu
      · exact ⟨(inv.waiting_disjoint a ha).2, ⟨a.time, hA⟩⟩
      · exact inv.active u hu
    · intro u time ht hNone
      rcases inv.classified u time ht hNone with hv | hv
      · exact Or.inl ((hMembers _).mpr (Or.inr hv))
      · rw [hPending] at hv
        rcases List.mem_cons.mp hv with he | he
        · exact Or.inl ((hMembers _).mpr (Or.inl (congrArg Activation.vertex he)))
        · exact Or.inr he
  have hMass : mass out + 1 = mass s := by
    have hs : size edited.out = size s.status.active + 1 := by
      rw [hBalanced.size_eq, inv.balanced.size_eq]
      exact hLength
    simp only [mass, out, hPending, hs, List.length_cons]
    omega
  have hCost := StatusEvents.insertActive_steps (time := a.time) (u := a.vertex) inv.balanced
  have hSize := inv.active_size
  have hLog := log_mono (show size s.status.active ≤ n + 1 by omega)
  refine ⟨hDispatch.symm ▸ hInv, by rw [hDispatch]; omega, ?_⟩
  rw [hDispatch, show mass s - mass out = 1 by omega, Nat.mul_one]
  change edited.steps + 16 + 24 ≤ eventBudget n
  change edited.steps ≤ _ at hCost
  unfold eventBudget
  omega

private theorem block_split {α : Type} {xs pre removed post : List α} {keep : α}
    (hn : xs.Nodup) (hLines : xs = pre ++ (keep :: removed) ++ post) :
    (pre ++ [keep] ++ post).Sublist xs ∧
      ∀ u, u ∈ pre ++ [keep] ++ post ↔ u ∈ xs ∧ u ∉ removed := by
  have hMiddle : (pre ++ [keep] ++ removed).Nodup := by
    rw [hLines] at hn
    simpa [List.append_assoc] using List.Nodup.of_append_left hn
  have hFirst := List.disjoint_of_nodup_append hMiddle
  have hLast : List.Disjoint (pre ++ keep :: removed) post :=
    List.disjoint_of_nodup_append (hLines ▸ hn)
  constructor
  · rw [hLines]
    have hs : ([keep] : List α).Sublist (keep :: removed) := (List.nil_sublist removed).cons_cons keep
    exact (hs.append_left pre).append_right post
  · intro u
    rw [hLines]
    constructor
    · intro hu
      rcases List.mem_append.mp hu with hu | hu
      · have hu' : u ∈ pre ++ keep :: removed := by
          simpa [List.append_assoc] using List.mem_append_left removed hu
        exact ⟨List.mem_append_left _ hu', fun hr => hFirst hu hr⟩
      · exact ⟨List.mem_append_right _ hu, fun hr =>
          hLast (List.mem_append_right pre (List.mem_cons_of_mem _ hr)) hu⟩
    · rintro ⟨hu, hn⟩
      rcases List.mem_append.mp hu with hu | hu
      · rcases List.mem_append.mp hu with hu | hu
        · exact List.mem_append_left _ (List.mem_append_left _ hu)
        · rcases List.mem_cons.mp hu with rfl | hu
          · simp
          · exact (hn hu).elim
      · exact List.mem_append_right _ hu

/-- Numerical output may only be assigned to vertices in the current window. -/
def AllowedLayer (A : Finset (Fin n)) (t : Layer n) : Prop :=
  ∀ u time, threshold t u = some time → u ∈ A

theorem meeting_transition {P : Input n} {A : Finset (Fin n)} {t : Layer n} {s : Machine n} {m : Meeting n}
    (hx : Function.Injective fun i => (P.pt i).1) (allowed : AllowedLayer A t)
    (inv : Invariant P A t s) (he : pick s = some (.meet m)) : Transition P A t s (.meet m) := by
  obtain ⟨hBefore, hEarly⟩ := meeting_ready hx inv he
  have hm := (pick_meeting he).1
  obtain ⟨pre, keep, removed, post, hLines, hNonempty, hPre, hBlock, hPost, hKeep,
    hBalanced, hOutLines, hAnswers, hCost⟩ := StatusEvents.collide_spec inv.balanced hm hBefore
  let edited := StatusEvents.collide P m s.status
  have hResultLines : edited.out.active.lines = pre ++ [keep] ++ post := hOutLines
  have hAns (u : Fin n) : get edited.out.answers u =
      if u ∈ removed then some ⟨(m.time : ℝ), some keep⟩ else get s.status.answers u := hAnswers u
  obtain ⟨hSub, hMem⟩ := block_split inv.nodup hLines
  have hOld (u : Fin n) (hu : u ∈ keep :: removed) : u ∈ s.status.active.lines := by
    rw [hLines]
    exact List.mem_append_left _ (List.mem_append_right _ hu)
  let out : Machine n := ⟨edited.out, s.pending, some ⟨m.time, .meetings⟩⟩
  have hDispatch : (dispatch P s (.meet m)).out = out := rfl
  have hIn (u : Fin n) : u ∈ out.status.active.lines ↔ u ∈ s.status.active.lines ∧ u ∉ removed := by
    change u ∈ edited.out.active.lines ↔ _
    rw [hResultLines, hMem]
  have hClock : Timing P t out := by
    refine ⟨fun a ha => pick_le_pending he inv.waiting_order ha, ?_, ?_⟩
    · change edited.out.active.lines.Pairwise (Before P m.time)
      rw [hResultLines]
      exact hBefore.sublist hSub
    · exact fun u hu r hr => hEarly u ((hIn u).mp hu).1 r hr
  have hInv : Invariant P A t out := by
    refine ⟨hBalanced, ?_, inv.waiting_order, inv.waiting_nodup, inv.waiting_threshold,
      ?_, ?_, ?_, ?_, hClock⟩
    · change edited.out.active.lines.Nodup
      rw [hResultLines]
      exact inv.nodup.sublist hSub
    · intro a ha
      have hOldWait := inv.waiting_disjoint a ha
      have hnr : a.vertex ∉ removed := fun hu => hOldWait.1 (hOld _ (List.mem_cons_of_mem _ hu))
      refine ⟨fun hu => hOldWait.1 ((hIn _).mp hu).1, ?_⟩
      change get edited.out.answers a.vertex = none
      simp [hAns, hnr, hOldWait.2]
    · intro u hu
      have ⟨hPrevious, hnr⟩ := (hIn u).mp hu
      have hActive := inv.active u hPrevious
      exact ⟨by change get edited.out.answers u = none; simp [hAns, hnr, hActive.1], hActive.2⟩
    · intro u time ht hNone
      change get edited.out.answers u = none at hNone
      have hnr : u ∉ removed := by intro hu; simp [hAns, hu] at hNone
      have hOldNone : get s.status.answers u = none := by simpa [hAns, hnr] using hNone
      rcases inv.classified u time ht hOldNone with hOldActive | hPending
      · exact Or.inl ((hIn u).mpr ⟨hOldActive, hnr⟩)
      · exact Or.inr hPending
    · intro q c hc
      change get edited.out.answers q = some c at hc
      by_cases hRemoved : q ∈ removed
      · have hcEq : c = ⟨(m.time : ℝ), some keep⟩ :=
          (Option.some.inj (by simpa [hAns, hRemoved] using hc)).symm
        have hKeepOld := hOld keep (by simp)
        have hqOld := hOld q (List.mem_cons_of_mem _ hRemoved)
        obtain ⟨tr, htr⟩ := (inv.active keep hKeepOld).2
        obtain ⟨tq, htq⟩ := (inv.active q hqOld).2
        obtain ⟨before, hb, hThreshold⟩ := threshold_iff.mp htr
        have hX : Directions.Rightward P (keep, q) := hKeep q hRemoved
        have hHeight := (hBlock keep (by simp)).trans (hBlock q (List.mem_cons_of_mem _ hRemoved)).symm
        have hSlope := (ChainReplacement.meeting_iff hX).mp hHeight
        have hKey : key P (keep, q) = (m.time : ℝ) := by simp [key, hSlope]
        have hActive : before.last < key P (keep, q) := by
          rw [hThreshold, hKey]
          exact WithBot.coe_lt_coe.mpr (hEarly keep hKeepOld tr htr)
        exact ⟨keep, (ChainReplacement.candidate_iff _ _ _ _ _ _).mpr
          ⟨before, hb, allowed q tq htq, hX, hActive, by simpa [hKey] using hcEq⟩⟩
      · exact inv.sound q c (by simpa [hAns, hRemoved] using hc)
  have hMass : mass out + removed.length = mass s := by
    have hSize : size edited.out.active + removed.length = size s.status.active := by
      rw [hBalanced.size_eq, inv.balanced.size_eq, hResultLines, hLines]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    change 2 * s.pending.length + size edited.out.active + removed.length = 2 * s.pending.length + size s.status.active
    omega
  have hPositive := List.length_pos_iff.mpr hNonempty
  have hSize := inv.active_size
  have hLog := log_mono (show size s.status.active ≤ n + 1 by omega)
  have hScale : 560 * (size s.status.active).log2 + 400 + (304 * (size s.status.active).log2 + 240) ≤
      eventBudget n := by unfold eventBudget; omega
  have hScaled := Nat.mul_le_mul_right removed.length hScale
  rw [Nat.add_mul] at hScaled
  have hOver : 304 * (size s.status.active).log2 + 240 ≤
      (304 * (size s.status.active).log2 + 240) * removed.length := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left _ hPositive
  refine ⟨hDispatch.symm ▸ hInv, by rw [hDispatch]; omega, ?_⟩
  rw [hDispatch, show mass s - mass out = removed.length by omega]
  change edited.steps + 16 + 24 ≤ _
  change edited.steps ≤ _ at hCost
  omega

theorem dispatch_transition {P : Input n} {A : Finset (Fin n)} {t : Layer n} {s : Machine n} {e : Event n}
    (hx : Function.Injective fun i => (P.pt i).1) (allowed : AllowedLayer A t)
    (inv : Invariant P A t s) (he : pick s = some e) : Transition P A t s e := by
  cases e with
  | activate a => exact activation_transition hx inv he
  | meet m => exact meeting_transition hx allowed inv he

theorem execute_spec {P : Input n} {A : Finset (Fin n)} {t : Layer n} {s : Machine n} (fuel : Nat)
    (hx : Function.Injective fun i => (P.pt i).1) (allowed : AllowedLayer A t)
    (inv : Invariant P A t s) (hFuel : mass s ≤ fuel) :
    let finished := execute P fuel s
    Invariant P A t finished.out ∧ pick finished.out = none ∧
      finished.steps ≤ eventBudget n * mass s + 16 := by
  induction fuel generalizing s with
  | zero =>
    have hNone : pick s = none := by
      cases he : pick s with
      | none => rfl
      | some e =>
        have hh := (dispatch_transition hx allowed inv he).decrease
        omega
    exact ⟨inv, hNone, by simp [execute]⟩
  | succ fuel ih =>
    cases he : pick s with
    | none => simpa [execute, he] using And.intro inv he
    | some e =>
      let advanced := dispatch P s e
      have htransition := dispatch_transition hx allowed inv he
      have hMass : mass advanced.out < mass s := htransition.decrease
      have hf : mass advanced.out ≤ fuel := by omega
      obtain ⟨hInv, hNone, hCost⟩ := ih htransition.invariant hf
      have hStep : advanced.steps + 24 ≤ eventBudget n * (mass s - mass advanced.out) := htransition.steps
      have hBudget : eventBudget n * (mass s - mass advanced.out) + eventBudget n * mass advanced.out =
          eventBudget n * mass s := by rw [← Nat.mul_add, Nat.sub_add_cancel hMass.le]
      simp only [execute, he]
      refine ⟨hInv, hNone, ?_⟩
      change advanced.steps + (execute P fuel advanced.out).steps + 24 ≤ _
      change (execute P fuel advanced.out).steps ≤ eventBudget n * mass advanced.out + 16 at hCost
      omega

theorem layer_allowed (P : Input n) (A : Finset (Fin n)) (p : Fin n) (θ : Threshold) (l : Nat) :
    AllowedLayer A (layer P A p θ l) := by
  intro q time ht
  obtain ⟨c, hc, _⟩ := threshold_iff.mp ht
  obtain ⟨es, hLength, hf, _⟩ := (ChainReplacement.layer_spec P A p θ l q).1 c hc
  cases es using List.reverseRecOn with
  | nil => exact (Scan.Path.nil_iff.mp hf.chain.path).symm ▸ hf.start_mem
  | append_singleton es e =>
    have he := (Scan.Path.snoc_iff.mp hf.chain.path).1
    rw [he]
    exact hf.destinations e (by simp)

/-- The very same execution that writes the dynamic answers is bounded by
    a uniform `O(n log n)` charge. There is at most one activation of each
    input line, and every collision removes at least one line. -/
theorem run_steps {P : Input n} {A : Finset (Fin n)} {t : Layer n}
    (hx : Function.Injective fun i => (P.pt i).1) (allowed : AllowedLayer A t) :
    (run P t).steps ≤ 2100 * (n + 1) * ((n + 1).log2 + 1) := by
  let prep := prepare t
  let s := initial prep.out
  have hn : prep.out.length ≤ n := prepare_size t
  have hm : mass s ≤ 2 * n := by
    change 2 * prep.out.length + size (MeetingTree.Tree.nil : MeetingTree.Tree n) ≤ 2 * n
    simp only [BalancedStatus.size_nil, Nat.add_zero]
    omega
  have hs : Invariant P A t s := initial_invariant P A t
  have hf : mass s ≤ 2 * n + 1 := by omega
  obtain ⟨_, _, hc⟩ := execute_spec (2 * n + 1) hx allowed hs hf
  have hExec : (execute P (2 * n + 1) s).steps ≤ 1800 * ((n + 1) * ((n + 1).log2 + 1)) + 16 := by
    change (execute P (2 * n + 1) s).steps ≤ _ at hc
    have hMul := Nat.mul_le_mul_left (eventBudget n) (show mass s ≤ 2 * (n + 1) by omega)
    refine hc.trans (Nat.add_le_add_right (hMul.trans_eq ?_) _)
    unfold eventBudget
    change (900 * ((n + 1).log2 + 1)) * (2 * (n + 1)) = (900 * 2) * ((n + 1) * ((n + 1).log2 + 1))
    ac_rfl
  have hPrep : prep.steps ≤ 260 * ((n + 1) * ((n + 1).log2 + 1)) := by
    simpa only [prep, Nat.mul_assoc] using prepare_steps t
  have hBase := Nat.mul_le_mul_left (n + 1) (show 1 ≤ (n + 1).log2 + 1 by omega)
  change prep.steps + (execute P (2 * n + 1) s).steps + 4 * n + 16 ≤ _
  rw [Nat.mul_assoc]
  simp only [Nat.mul_one] at hBase
  omega

end ConvexLean.DynamicSweep
