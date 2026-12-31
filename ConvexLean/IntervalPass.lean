import ConvexLean.IntervalActive
import ConvexLean.HittingPasses
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

/-! A threshold sweep over preordered endpoint groups. The alive vector
    is shared across vertices. Opening or closing an interval touches its
    own slot and the adjacent active slots. -/
namespace ConvexLean.IntervalPass

open Cost (Counted)
open IntervalActive (Active Id Valid)

variable {m : Nat} {Mark : Type}

inductive Change (m : Nat)
  | opening (id : Id m)
  | closing (id : Id m)

def Change.apply : Change m → Finset (Id m) → Finset (Id m)
  | .opening id, present => insert id present
  | .closing id, present => present.erase id

def Change.Ready : Change m → Finset (Id m) → Prop
  | .opening id, present => id ∉ present
  | .closing id, present => id ∈ present

inductive ValidChanges : Finset (Id m) → List (Change m) → Prop
  | nil (s) : ValidChanges s []
  | cons {s c cs} : c.Ready s → ValidChanges (c.apply s) cs → ValidChanges s (c :: cs)

def changesOut (changes : List (Change m)) (present : Finset (Id m)) : Finset (Id m) :=
  changes.foldl (fun before c => c.apply before) present

structure Checkpoint (m : Nat) (Mark : Type) where
  changes : List (Change m)
  mark : Option Mark

inductive Agenda (hits : Mark → Finset (Id m)) : Finset (Id m) → List (Checkpoint m Mark) → Prop
  | nil : Agenda hits ∅ []
  | cons {present here rest} : ValidChanges present here.changes →
      (∀ mark, here.mark = some mark → hits mark = changesOut here.changes present) →
      Agenda hits (changesOut here.changes present) rest → Agenda hits present (here :: rest)

def marks (groups : List (Checkpoint m Mark)) : List Mark := groups.filterMap Checkpoint.mark

structure Store (m : Nat) where
  live : Vector Bool m
  status : Active m

def Alive (live : Vector Bool m) (existing : Finset (Id m)) : Prop :=
  ∀ id : Id m, live[id.val] = true ↔ id ∈ existing

structure StateSpec (s : Store m) (existing present : Finset (Id m)) : Prop where
  alive : Alive s.live existing
  active : ∃ ids, Valid s.status ids ∧ ids.toFinset = existing ∩ present

def changeStatus (alive : Vector Bool m) (status : Active m) : Change m → Counted (Active m)
  | .opening id => if alive[id.val] then status.open id else ⟨status, 8⟩
  | .closing id => if alive[id.val] then status.close id else ⟨status, 8⟩

theorem changeStatus_steps (alive : Vector Bool m) (status : Active m) (c : Change m) :
    (changeStatus alive status c).steps ≤ 40 := by
  cases c <;> simp only [changeStatus] <;> split <;>
    first | exact (by decide : 32 ≤ 40) | exact (by decide : 8 ≤ 40) | exact Nat.le_refl _

def applyChanges (alive : Vector Bool m) (status : Active m) : List (Change m) → Counted (Active m)
  | [] => ⟨status, 4⟩
  | c :: cs =>
    let next := changeStatus alive status c
    let rest := applyChanges alive next.out cs
    ⟨rest.out, next.steps + rest.steps + 8⟩

theorem applyChanges_steps (alive : Vector Bool m) (status : Active m) (changes : List (Change m)) :
    (applyChanges alive status changes).steps ≤ 48 * changes.length + 4 := by
  induction changes generalizing status with
  | nil => simp [applyChanges]
  | cons c cs ih =>
    have hNext := changeStatus_steps alive status c
    have hRest := ih (changeStatus alive status c).out
    simp only [applyChanges, List.length_cons, Nat.mul_succ]
    omega

private theorem split_id {id : Id m} {ids : List (Id m)} (h : id ∈ ids) :
    ∃ before after, ids = before ++ id :: after := by
  induction ids with
  | nil => simp at h
  | cons j js ih =>
    rcases List.mem_cons.mp h with rfl | hj
    · exact ⟨[], js, rfl⟩
    · obtain ⟨before, after, he⟩ := ih hj
      exact ⟨j :: before, after, congrArg (j :: ·) he⟩

theorem changeStatus_spec {s : Store m} {live present : Finset (Id m)} (h : StateSpec s live present)
    {c : Change m} (hc : c.Ready present) :
    StateSpec ⟨s.live, (changeStatus s.live s.status c).out⟩ live (c.apply present) := by
  obtain ⟨ids, hStatus, hActive⟩ := h.active
  refine ⟨h.alive, ?_⟩
  cases c with
  | opening id =>
    have hNot : id ∉ present := hc
    by_cases hLive : id ∈ live
    · have hFresh : id ∉ ids := fun hm => hNot ((Finset.mem_inter.mp (hActive ▸ List.mem_toFinset.mpr hm)).2)
      have hFlag := (h.alive id).mpr hLive
      refine ⟨id :: ids, by simpa only [changeStatus, ite_eq_left hFlag] using s.status.open_valid hStatus hFresh, ?_⟩
      ext x
      simp only [List.toFinset_cons, Finset.mem_insert, hActive, Finset.mem_inter, Change.apply]
      by_cases he : x = id
      · subst x; simp [hLive]
      · simp [he]
    · have hFlag : s.live[id.val] = false := Bool.eq_false_of_not_eq_true (fun hFlag => hLive ((h.alive id).mp hFlag))
      refine ⟨ids, by simpa [changeStatus, hFlag] using hStatus, ?_⟩
      ext x
      simp only [hActive, Finset.mem_inter, Change.apply, Finset.mem_insert]
      by_cases he : x = id
      · subst x; simp [hLive]
      · simp [he]
  | closing id =>
    have hIn : id ∈ present := hc
    by_cases hLive : id ∈ live
    · have hFlag := (h.alive id).mpr hLive
      have hMem : id ∈ ids := List.mem_toFinset.mp (hActive.symm ▸ Finset.mem_inter.mpr ⟨hLive, hIn⟩)
      obtain ⟨before, after, rfl⟩ := split_id hMem
      refine ⟨before ++ after, by simpa only [changeStatus, ite_eq_left hFlag] using s.status.close_valid hStatus, ?_⟩
      have hDistinct := List.nodup_append'.mp hStatus.distinct
      have hBefore : id ∉ before := fun hb => hDistinct.2.2 hb List.mem_cons_self
      have hAfter : id ∉ after := (List.nodup_cons.mp hDistinct.2.1).1
      ext x
      rw [Finset.mem_inter, Change.apply, Finset.mem_erase]
      by_cases he : x = id
      · subst x; simp [hBefore, hAfter]
      · have hh := Finset.ext_iff.mp hActive x
        simpa [he] using hh
    · have hFlag : s.live[id.val] = false := Bool.eq_false_of_not_eq_true (fun hFlag => hLive ((h.alive id).mp hFlag))
      refine ⟨ids, by simpa [changeStatus, hFlag] using hStatus, ?_⟩
      ext x
      simp only [hActive, Finset.mem_inter, Change.apply, Finset.mem_erase]
      by_cases he : x = id
      · subst x; simp [hLive]
      · simp [he]

theorem applyChanges_spec {s : Store m} {live present : Finset (Id m)} (h : StateSpec s live present)
    {changes : List (Change m)} (hc : ValidChanges present changes) :
    StateSpec ⟨s.live, (applyChanges s.live s.status changes).out⟩ live (changesOut changes present) := by
  induction hc generalizing s with
  | nil => exact h
  | @cons present c cs hr ht ih => exact ih (changeStatus_spec h hr)

theorem stateSpec_depth {s : Store m} {live present : Finset (Id m)} (h : StateSpec s live present) :
    s.status.depth = (live ∩ present).card := by
  obtain ⟨ids, hv, hm⟩ := h.active
  rw [← hm, List.toFinset_card_of_nodup hv.distinct, hv.depth_eq]

theorem stateSpec_delete {s : Store m} {live present : Finset (Id m)} (h : StateSpec s live present) :
    let result := s.status.delete s.live
    StateSpec ⟨result.out.2, result.out.1⟩ (live \ present) present ∧
      result.steps = 16 * (live ∩ present).card + 12 := by
  obtain ⟨ids, hv, hm⟩ := h.active
  obtain ⟨hClear, hCost, hBool⟩ := IntervalActive.Active.delete_spec hv s.live
  have hCard : ids.length = (live ∩ present).card := by
    rw [← hm, List.toFinset_card_of_nodup hv.distinct]
  refine ⟨⟨?_, ⟨[], hClear, ?_⟩⟩, by rwa [← hCard]⟩
  · intro i
    rw [hBool, Finset.mem_sdiff]
    by_cases he : i ∈ ids
    · have hPres := (Finset.mem_inter.mp (hm ▸ List.mem_toFinset.mpr he)).2
      simp [he, hPres]
    · have hNone : i ∉ live ∩ present := fun hIn => he (List.mem_toFinset.mp (hm.symm ▸ hIn))
      simp only [ite_eq_right he]
      rw [h.alive i]
      exact ⟨fun hl => ⟨hl, fun hp => hNone (Finset.mem_inter.mpr ⟨hl, hp⟩)⟩, And.left⟩
  · ext i
    simp

structure Outcome (m : Nat) (Mark : Type) where
  store : Store m
  selected : List Mark

def walk (threshold : Nat) (s : Store m) : List (Checkpoint m Mark) → Counted (Outcome m Mark)
  | [] => ⟨⟨s, []⟩, 4⟩
  | here :: rest =>
    let changed := applyChanges s.live s.status here.changes
    let next : Store m := ⟨s.live, changed.out⟩
    match here.mark with
    | none =>
      let tail := walk threshold next rest
      ⟨tail.out, changed.steps + tail.steps + 12⟩
    | some mark =>
      if threshold ≤ next.status.depth then
        let cleared := next.status.delete next.live
        let tail := walk threshold ⟨cleared.out.2, cleared.out.1⟩ rest
        ⟨⟨tail.out.store, mark :: tail.out.selected⟩, changed.steps + cleared.steps + tail.steps + 16⟩
      else
        let tail := walk threshold next rest
        ⟨tail.out, changed.steps + tail.steps + 16⟩

def eventCount : List (Checkpoint m Mark) → Nat
  | [] => 0
  | group :: groups => group.changes.length + eventCount groups

def passBudget (groups : List (Checkpoint m Mark)) : Nat := 48 * eventCount groups + 32 * groups.length + 4

structure WalkSpec (reference : HittingPasses.Result (Id m) Mark) (out : Counted (Outcome m Mark))
    (initialSize budget : Nat) : Prop where
  store : StateSpec out.out.store reference.alive ∅
  selected : out.out.selected = reference.selected
  charged : out.steps + 16 * reference.alive.card ≤ budget + 16 * initialSize

private theorem sdiff_inter (a b : Finset (Id m)) : a \ (a ∩ b) = a \ b := by
  ext i
  simp

theorem walk_spec {hits : Mark → Finset (Id m)} {present : Finset (Id m)}
    {groups : List (Checkpoint m Mark)} (agenda : Agenda hits present groups) (r : Nat)
    {s : Store m} {live : Finset (Id m)} (h : StateSpec s live present) :
    WalkSpec (HittingPasses.pass hits r live (marks groups)) (walk r s groups) live.card (passBudget groups) := by
  induction agenda generalizing s live with
  | nil => exact ⟨h, rfl, by simp [walk, HittingPasses.pass, marks, passBudget, eventCount]⟩
  | @cons present here rest hChanges hMark hAgenda ih =>
    let changed := applyChanges s.live s.status here.changes
    let next : Store m := ⟨s.live, changed.out⟩
    have hn : StateSpec next live (changesOut here.changes present) := applyChanges_spec h hChanges
    have hEdit : changed.steps ≤ 48 * here.changes.length + 4 := applyChanges_steps _ _ _
    have hShape : passBudget (here :: rest) = passBudget rest + 48 * here.changes.length + 32 := by
      simp only [passBudget, eventCount, List.length_cons, Nat.mul_add, Nat.mul_succ]
      omega
    cases hAt : here.mark with
    | none =>
      have hTail := ih hn
      have hReference : marks (here :: rest) = marks rest := by simp [marks, hAt]
      rw [hReference, hShape]
      simp only [walk, hAt]
      refine ⟨hTail.store, hTail.selected, ?_⟩
      change changed.steps + (walk r next rest).steps + 12 + _ ≤ _
      have hh := hTail.charged
      omega
    | some mark =>
      have he : hits mark = changesOut here.changes present := hMark mark hAt
      have hReference : marks (here :: rest) = mark :: marks rest := by simp [marks, hAt]
      have hDepth : next.status.depth = (HittingPasses.covered hits live mark).card := by
        rw [stateSpec_depth hn, HittingPasses.covered, he]
      rw [hReference, hShape, HittingPasses.pass]
      by_cases hPick : r ≤ next.status.depth
      · have hRefPick : r ≤ (HittingPasses.covered hits live mark).card := hDepth ▸ hPick
        rw [ite_eq_left hRefPick]
        let clear := next.status.delete next.live
        let cleared : Store m := ⟨clear.out.2, clear.out.1⟩
        let survived := live \ HittingPasses.covered hits live mark
        obtain ⟨hChange, hDelete⟩ := stateSpec_delete hn
        have hEqual : survived = live \ changesOut here.changes present := by
          rw [show survived = live \ HittingPasses.covered hits live mark from rfl, HittingPasses.covered, sdiff_inter, he]
        have hSurvive : StateSpec cleared survived (changesOut here.changes present) := hEqual.symm ▸ hChange
        have hTail := ih hSurvive
        have hRemoved : survived.card + (HittingPasses.covered hits live mark).card = live.card :=
          Finset.card_sdiff_add_card_eq_card Finset.inter_subset_left
        have hPay : clear.steps = 16 * (HittingPasses.covered hits live mark).card + 12 := by
          simpa only [clear, HittingPasses.covered, he] using hDelete
        have hPick' : r ≤ (applyChanges s.live s.status here.changes).out.depth := hPick
        simp only [walk, hAt, ite_eq_left hPick']
        refine ⟨hTail.store, congrArg (mark :: ·) hTail.selected, ?_⟩
        change changed.steps + clear.steps + (walk r cleared rest).steps + 16 +
          16 * (HittingPasses.pass hits r survived (marks rest)).alive.card ≤ _
        have hRest := hTail.charged
        omega
      · have hRefPick : ¬ r ≤ (HittingPasses.covered hits live mark).card := hDepth ▸ hPick
        rw [ite_eq_right hRefPick]
        have hTail := ih hn
        have hPick' : ¬ r ≤ (applyChanges s.live s.status here.changes).out.depth := hPick
        simp only [walk, hAt, ite_eq_right hPick']
        refine ⟨hTail.store, hTail.selected, ?_⟩
        change changed.steps + (walk r next rest).steps + 16 + _ ≤ _
        have hh := hTail.charged
        omega

private def collect (tail : List Mark) : List Mark → Counted (List Mark)
  | [] => ⟨tail, 4⟩
  | mark :: marks =>
    let rest := collect tail marks
    ⟨mark :: rest.out, rest.steps + 12⟩

private theorem collect_out (tail front : List Mark) :
    (collect tail front).out = front ++ tail := by
  induction front with
  | nil => rfl
  | cons m ms ih => simp [collect, ih]

private theorem collect_steps (tail front : List Mark) : (collect tail front).steps = 12 * front.length + 4 := by
  induction front with
  | nil => rfl
  | cons m ms ih => simp only [collect, ih, List.length_cons, Nat.mul_succ]

private def powerOfTwo : Nat → Counted Nat
  | 0 => ⟨1, 4⟩
  | d + 1 => let prev := powerOfTwo d; ⟨prev.out * 2, prev.steps + 12⟩

private theorem powerOfTwo_out (k : Nat) : (powerOfTwo k).out = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [powerOfTwo, ih, Nat.pow_succ]

private theorem powerOfTwo_steps (k : Nat) : (powerOfTwo k).steps = 12 * k + 4 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [powerOfTwo, ih, Nat.mul_succ]

def runRounds (groups : List (Checkpoint m Mark)) : Nat → Nat → Store m → Counted (Outcome m Mark)
  | 0, threshold, s => walk threshold s groups
  | d + 1, threshold, s =>
    let first := walk threshold s groups
    let remaining := runRounds groups d (threshold / 2) first.out.store
    let selected := collect remaining.out.selected first.out.selected
    ⟨⟨remaining.out.store, selected.out⟩, first.steps + remaining.steps + selected.steps + 12⟩

structure RoundsSpec (reference : HittingPasses.Result (Id m) Mark) (out : Counted (Outcome m Mark))
    (initialSize budget : Nat) : Prop where
  store : StateSpec out.out.store reference.alive ∅
  selected : out.out.selected = reference.selected
  charged : out.steps + 28 * reference.alive.card ≤ budget + 28 * initialSize

theorem runRounds_spec {hits : Mark → Finset (Id m)} {groups : List (Checkpoint m Mark)}
    (agenda : Agenda hits ∅ groups) (d : Nat) {s : Store m} {live : Finset (Id m)} (h : StateSpec s live ∅) :
    RoundsSpec (HittingPasses.rounds hits (marks groups) d live) (runRounds groups d (2 ^ d) s)
      live.card ((passBudget groups + 16) * (d + 1)) := by
  induction d generalizing s live with
  | zero =>
    have hPass := walk_spec agenda 1 h
    have hCard := Finset.card_le_card (HittingPasses.pass_spec hits (r := 1) (by decide) live (marks groups)).keeps
    refine ⟨hPass.store, hPass.selected, ?_⟩
    have hc := hPass.charged
    simp only [runRounds, HittingPasses.rounds, Nat.pow_zero, Nat.zero_add, Nat.mul_one]
    omega
  | succ d ih =>
    let r := 2 ^ (d + 1)
    let reference := HittingPasses.pass hits r live (marks groups)
    let first := walk r s groups
    have hPass := walk_spec agenda r h
    have hRemain := ih hPass.store
    have hHalf : r / 2 = 2 ^ d := by rw [show r = 2 ^ d * 2 from Nat.pow_succ 2 d]; omega
    let tail := runRounds groups d (2 ^ d) first.out.store
    let remainder := HittingPasses.rounds hits (marks groups) d reference.alive
    have hR : 0 < r := Nat.pow_pos (by decide)
    have hDeletes := (HittingPasses.pass_spec hits hR live (marks groups)).deletes
    have hCount : reference.selected.length + reference.alive.card ≤ live.card := by
      have hMul : reference.selected.length ≤ r * reference.selected.length := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right reference.selected.length hR
      exact (Nat.add_le_add_right hMul _).trans hDeletes
    rw [HittingPasses.rounds, runRounds]
    change RoundsSpec ⟨remainder.alive, reference.selected ++ remainder.selected⟩
      ⟨⟨(runRounds groups d (r / 2) first.out.store).out.store,
          (collect (runRounds groups d (r / 2) first.out.store).out.selected first.out.selected).out⟩,
        first.steps + (runRounds groups d (r / 2) first.out.store).steps +
          (collect (runRounds groups d (r / 2) first.out.store).out.selected first.out.selected).steps + 12⟩ _ _
    rw [hHalf]
    refine ⟨hRemain.store, ?_, ?_⟩
    · change (collect tail.out.selected first.out.selected).out = _
      rw [collect_out, hPass.selected, hRemain.selected]
    · change first.steps + tail.steps + (collect tail.out.selected first.out.selected).steps + 12 +
        28 * remainder.alive.card ≤ _
      rw [collect_steps, hPass.selected]
      have hFirst : first.steps + 16 * reference.alive.card ≤ passBudget groups + 16 * live.card := hPass.charged
      have hTail : tail.steps + 28 * remainder.alive.card ≤ (passBudget groups + 16) * (d + 1) +
        28 * reference.alive.card := hRemain.charged
      have hCount' : (HittingPasses.pass hits r live (marks groups)).selected.length + reference.alive.card ≤ live.card := hCount
      rw [Nat.mul_succ (passBudget groups + 16)]
      omega

def selectIntervals (groups : List (Checkpoint m Mark)) : Counted (List Mark) :=
  let alive := Vector.replicate m true
  let status := Active.empty m
  let threshold := powerOfTwo m.log2
  let result := runRounds groups m.log2 threshold.out ⟨alive, status.out⟩
  ⟨result.out.selected, status.steps + threshold.steps + result.steps + 8 * m + 12⟩

theorem selectIntervals_exact {hits : Mark → Finset (Id m)} {groups : List (Checkpoint m Mark)}
    (agenda : Agenda hits ∅ groups) :
    (selectIntervals groups).out = HittingPasses.select hits (marks groups) Finset.univ ∧
      (selectIntervals groups).steps ≤ (passBudget groups + 32) * (m.log2 + 1) + 52 * m + 24 := by
  let s : Store m := ⟨Vector.replicate m true, (Active.empty m).out⟩
  have hs : StateSpec s Finset.univ ∅ := by
    refine ⟨fun i => by simp [s], ⟨[], Active.empty_valid m, by simp⟩⟩
  have h := runRounds_spec agenda m.log2 hs
  simp only [selectIntervals, powerOfTwo_out, powerOfTwo_steps]
  refine ⟨?_, ?_⟩
  · simpa [HittingPasses.select] using h.selected
  · have hp := h.charged
    rw [Finset.card_univ, Fintype.card_fin] at hp
    change 16 * m + 8 + (12 * m.log2 + 4) + (runRounds groups m.log2 (2 ^ m.log2) s).steps + 8 * m + 12 ≤ _
    rw [Nat.add_mul (passBudget groups + 16) 16 (m.log2 + 1)]
    omega

private theorem walk_charge_output (groups : List (Checkpoint m Mark)) (r : Nat) (s : Store m) :
    12 * (walk r s groups).out.selected.length ≤ (walk r s groups).steps := by
  induction groups generalizing s with
  | nil => simp [walk]
  | cons g gs ih =>
    let changed := applyChanges s.live s.status g.changes
    let next : Store m := ⟨s.live, changed.out⟩
    cases hAt : g.mark with
    | none =>
      have hTail := ih next
      simp only [walk, hAt]
      change 12 * (walk r next gs).out.selected.length ≤ changed.steps + (walk r next gs).steps + 12
      omega
    | some mark =>
      by_cases hp : r ≤ changed.out.depth
      · let cleared := next.status.delete next.live
        let state : Store m := ⟨cleared.out.2, cleared.out.1⟩
        have hTail := ih state
        simp only [walk, hAt, ite_eq_left (show r ≤ (applyChanges s.live s.status g.changes).out.depth from hp)]
        change 12 * ((walk r state gs).out.selected.length + 1) ≤
          changed.steps + cleared.steps + (walk r state gs).steps + 16
        omega
      · have hTail := ih next
        simp only [walk, hAt, ite_eq_right (show ¬ r ≤ (applyChanges s.live s.status g.changes).out.depth from hp)]
        change 12 * (walk r next gs).out.selected.length ≤ changed.steps + (walk r next gs).steps + 16
        omega

private theorem rounds_charge_output (groups : List (Checkpoint m Mark)) (d r : Nat) (s : Store m) :
    12 * (runRounds groups d r s).out.selected.length ≤ (runRounds groups d r s).steps := by
  induction d generalizing r s with
  | zero => exact walk_charge_output groups r s
  | succ d ih =>
    have hFirst := walk_charge_output groups r s
    have hTail := ih (r / 2) (walk r s groups).out.store
    simp only [runRounds, collect_out, collect_steps, List.length_append, Nat.mul_add]
    omega

theorem selectIntervals_charge_output (groups : List (Checkpoint m Mark)) :
    12 * (selectIntervals groups).out.length ≤ (selectIntervals groups).steps := by
  let state : Store m := ⟨Vector.replicate m true, (Active.empty m).out⟩
  let threshold := (powerOfTwo m.log2).out
  have hPay := rounds_charge_output groups m.log2 threshold state
  change 12 * (runRounds groups m.log2 threshold state).out.selected.length ≤
    (Active.empty m).steps + (powerOfTwo m.log2).steps + (runRounds groups m.log2 threshold state).steps + 8 * m + 12
  omega

theorem selectIntervals_length_le {hits : Mark → Finset (Id m)} {groups : List (Checkpoint m Mark)}
    (agenda : Agenda hits ∅ groups) : (selectIntervals groups).out.length ≤ m := by
  have hRef := (selectIntervals_exact agenda).1
  have hLen : ∀ (depth : Nat) (before : Finset (Id m)),
      (HittingPasses.rounds hits (marks groups) depth before).selected.length +
        (HittingPasses.rounds hits (marks groups) depth before).alive.card ≤ before.card := by
    intro d
    induction d with
    | zero =>
      intro before
      simpa [HittingPasses.rounds] using (HittingPasses.pass_spec hits (r := 1) (by decide) before (marks groups)).deletes
    | succ d ih =>
      intro before
      let r := 2 ^ (d + 1)
      let first := HittingPasses.pass hits r before (marks groups)
      have hFirst := (HittingPasses.pass_spec hits (show 0 < r from Nat.pow_pos (by decide)) before (marks groups)).deletes
      have hTail := ih first.alive
      have hMul : first.selected.length ≤ r * first.selected.length := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right first.selected.length (Nat.pow_pos (by decide : 0 < 2) : 0 < r)
      change r * first.selected.length + first.alive.card ≤ before.card at hFirst
      change (first.selected ++ (HittingPasses.rounds hits (marks groups) d first.alive).selected).length +
        (HittingPasses.rounds hits (marks groups) d first.alive).alive.card ≤ before.card
      rw [List.length_append]
      omega
  rw [hRef, HittingPasses.select, Finset.card_univ, Fintype.card_fin]
  exact (Nat.le_add_right _ _).trans (by simpa using hLen m.log2 Finset.univ)

end ConvexLean.IntervalPass

namespace ConvexLean.IntervalPass

open Cost (Counted)
open IntervalActive (Active)

variable {m : ℕ} {A B : Type}

def Checkpoint.map (f : A → B) (g : Checkpoint m A) : Checkpoint m B :=
  ⟨g.changes, g.mark.map f⟩

private def Outcome.map (f : A → B) (o : Outcome m A) : Outcome m B :=
  ⟨o.store, o.selected.map f⟩

private theorem walk_map (f : A → B) (threshold : ℕ) (s : Store m) (gs : List (Checkpoint m A)) :
    walk threshold s (gs.map (Checkpoint.map f)) =
      ⟨(walk threshold s gs).out.map f, (walk threshold s gs).steps⟩ := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih =>
    let changed := applyChanges s.live s.status g.changes
    let next : Store m := ⟨s.live, changed.out⟩
    cases hAt : g.mark with
    | none =>
      have hNext := ih next
      simp only [List.map_cons, walk, Checkpoint.map, hAt, Option.map_none]
      change Counted.mk (walk threshold next (gs.map (Checkpoint.map f))).out
          (changed.steps + (walk threshold next (gs.map (Checkpoint.map f))).steps + 12) = _
      rw [hNext]
    | some mark =>
      by_cases hPick : threshold ≤ changed.out.depth
      · let cleared := changed.out.delete s.live
        let after : Store m := ⟨cleared.out.2, cleared.out.1⟩
        have hNext := ih after
        have hPick' : threshold ≤ (applyChanges s.live s.status g.changes).out.depth := hPick
        simp only [List.map_cons, walk, Checkpoint.map, hAt, Option.map_some, ite_eq_left hPick']
        change Counted.mk (Outcome.mk (walk threshold after (gs.map (Checkpoint.map f))).out.store
            (f mark :: (walk threshold after (gs.map (Checkpoint.map f))).out.selected))
            (changed.steps + cleared.steps + (walk threshold after (gs.map (Checkpoint.map f))).steps + 16) = _
        rw [hNext]
        rfl
      · have hNext := ih next
        have hPick' : ¬ threshold ≤ (applyChanges s.live s.status g.changes).out.depth := hPick
        simp only [List.map_cons, walk, Checkpoint.map, hAt, Option.map_some, ite_eq_right hPick']
        change Counted.mk (walk threshold next (gs.map (Checkpoint.map f))).out
            (changed.steps + (walk threshold next (gs.map (Checkpoint.map f))).steps + 16) = _
        rw [hNext]

private theorem collect_map (f : A → B) (tail front : List A) :
    collect (tail.map f) (front.map f) = ⟨(collect tail front).out.map f, (collect tail front).steps⟩ := by
  induction front with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, collect, ih]

private theorem runRounds_map (f : A → B) (gs : List (Checkpoint m A)) (depth threshold : ℕ) (s : Store m) :
    runRounds (gs.map (Checkpoint.map f)) depth threshold s =
      ⟨(runRounds gs depth threshold s).out.map f, (runRounds gs depth threshold s).steps⟩ := by
  induction depth generalizing threshold s with
  | zero => exact walk_map f threshold s gs
  | succ depth ih =>
    let first := walk threshold s gs
    let rest := runRounds gs depth (threshold/2) first.out.store
    have hWalk : walk threshold s (gs.map (Checkpoint.map f)) = ⟨first.out.map f, first.steps⟩ :=
      walk_map f threshold s gs
    have hRounds : runRounds (gs.map (Checkpoint.map f)) depth (threshold/2) first.out.store =
        ⟨rest.out.map f, rest.steps⟩ := ih _ _
    simp only [runRounds, hWalk, Outcome.map, hRounds, collect_map]; rfl

/-- The interval sweep uses the presence of the mark and carries its payload. -/
theorem selectIntervals_map (f : A → B) (gs : List (Checkpoint m A)) :
    selectIntervals (gs.map (Checkpoint.map f)) =
      ⟨(selectIntervals gs).out.map f, (selectIntervals gs).steps⟩ := by
  simp only [selectIntervals, runRounds_map, Outcome.map]

end ConvexLean.IntervalPass
