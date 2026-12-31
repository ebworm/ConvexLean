import ConvexLean.PolygonMonotoneStatus

/-! Run the helper-edge sweep that emits diagonals of the monotone decomposition. -/

namespace ConvexLean.PolygonVisibility.MonotoneStatus

open Cost (Counted)
open BalancedStatus (Balanced size)
open MeetingTree (Tree)
noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {S : PolygonSides P R}

structure Helper (n : ℕ) where
  vertex : Fin n
  kind : MonotoneVertexKind

structure SweepState (n : ℕ) where
  active : Tree n
  helpers : Vector (Option (Helper n)) n
  diagonals : List (Fin n × Fin n)

def SweepState.empty (n : ℕ) : SweepState n := ⟨.nil, Vector.replicate n none, []⟩

def emitToHelper (state : SweepState n) (v e : Fin n) (unconditional : Bool) : SweepState n :=
  match state.helpers.get e with
  | none => state
  | some helper =>
    if unconditional || helper.kind == .merge then
      { state with diagonals := (v, helper.vertex) :: state.diagonals }
    else state

def remember (state : SweepState n) (e : Fin n) (helper : Helper n) : SweepState n :=
  { state with helpers := state.helpers.set e.val (some helper) e.isLt }

def sweepVertex (P : Input n) (next : Equiv.Perm (Fin n)) (v : Fin n) (kind : MonotoneVertexKind)
    (state : SweepState n) : Counted (SweepState n) :=
  let x := (P.pt v).1
  let prev := next.symm v
  let retired := if (P.pt prev).1 < x then erase P next x prev state.active else ⟨state.active, 4⟩
  let afterRetire := if (P.pt prev).1 < x then emitToHelper state v prev false else state
  let query := match kind with
    | .split | .merge | .queryLower => findBelow P next x (P.pt v).2 retired.out
    | _ => ⟨none, 4⟩
  let helper : Helper n := ⟨v, kind⟩
  let afterQuery := match query.out with
    | none => afterRetire
    | some other => remember (emitToHelper afterRetire v other (kind == .split)) other helper
  let inserted := if x < (P.pt (next v)).1 then insert P next x v retired.out else ⟨retired.out, 4⟩
  let updated := if x < (P.pt (next v)).1 then remember afterQuery v helper else afterQuery
  ⟨{ updated with active := inserted.out }, retired.steps + query.steps + inserted.steps + 112⟩

def sweepVertices (P : Input n) (next : Equiv.Perm (Fin n)) :
    List (Fin n × MonotoneVertexKind) → SweepState n → Counted (SweepState n)
  | [], state => ⟨state, 4⟩
  | (v, kind) :: tail, state =>
    let current := sweepVertex P next v kind state
    let remaining := sweepVertices P next tail current.out
    ⟨remaining.out, current.steps + remaining.steps + 8⟩

def prepareMonotoneDiagonals (P : Input n) (next : Equiv.Perm (Fin n)) : Counted (List (Fin n × Fin n)) :=
  let events := prepareMonotoneEvents P next
  let swept := sweepVertices P next events.out (SweepState.empty n)
  ⟨swept.out.diagonals, events.steps + swept.steps + 8 * n + 12⟩

private theorem emit_diagonal_count (state : SweepState n) (v e : Fin n) (allHelpers : Bool) :
    (emitToHelper state v e allHelpers).diagonals.length ≤ state.diagonals.length + 1 := by
  unfold emitToHelper
  split
  · omega
  · split <;> simp

theorem sweepVertex_diagonal_count (P : Input n) (next : Equiv.Perm (Fin n)) (v : Fin n)
    (kind : MonotoneVertexKind) (state : SweepState n) :
    (sweepVertex P next v kind state).out.diagonals.length ≤ state.diagonals.length + 2 := by
  let p := next.symm v
  let x := (P.pt v).1
  let retired := if (P.pt p).1 < x then erase P next x p state.active else (⟨state.active, 4⟩ : Counted (Tree n))
  let pending := if (P.pt p).1 < x then emitToHelper state v p false else state
  let query : Counted (Option (Fin n)) := match kind with
    | .split | .merge | .queryLower => findBelow P next x (P.pt v).2 retired.out
    | _ => ⟨none, 4⟩
  let afterQuery := match query.out with
    | none => pending
    | some e => remember (emitToHelper pending v e (kind == MonotoneVertexKind.split)) e ⟨v, kind⟩
  have hp : pending.diagonals.length ≤ state.diagonals.length + 1 := by
    unfold pending
    split
    · exact emit_diagonal_count state v p false
    · omega
  have hq : afterQuery.diagonals.length ≤ pending.diagonals.length + 1 := by
    unfold afterQuery
    split
    · omega
    · exact emit_diagonal_count pending v _ (kind == MonotoneVertexKind.split)
  have hBound : afterQuery.diagonals.length ≤ state.diagonals.length + 2 := by omega
  change (if x < (P.pt (next v)).1 then remember afterQuery v ⟨v, kind⟩ else afterQuery).diagonals.length ≤ _
  split <;> exact hBound

theorem sweepVertices_diagonal_count (P : Input n) (next : Equiv.Perm (Fin n))
    (events : List (Fin n × MonotoneVertexKind)) (state : SweepState n) :
    (sweepVertices P next events state).out.diagonals.length ≤ state.diagonals.length + 2 * events.length := by
  induction events generalizing state with
  | nil => simp [sweepVertices]
  | cons event tail ih =>
    obtain ⟨v, kind⟩ := event
    let current := sweepVertex P next v kind state
    have hCurrent := sweepVertex_diagonal_count P next v kind state
    have hTail := ih current.out
    change (sweepVertices P next tail current.out).out.diagonals.length ≤ _
    change current.out.diagonals.length ≤ _ at hCurrent
    simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

theorem prepareMonotoneDiagonals_card_le (P : Input n) (next : Equiv.Perm (Fin n))
    (hX : Function.Injective fun i => (P.pt i).1) : (prepareMonotoneDiagonals P next).out.length ≤ 2 * n := by
  let events := prepareMonotoneEvents P next
  have hPerm := (prepareMonotoneEvents_verified P next hX).1
  have hLength : events.out.length = n := by simpa only [List.length_map, List.length_finRange] using hPerm.length_eq
  have hBound := sweepVertices_diagonal_count P next events.out (SweepState.empty n)
  rw [hLength] at hBound
  simpa only [prepareMonotoneDiagonals, SweepState.empty, List.length_nil, Nat.zero_add] using hBound

def HelperTimeBound (P : Input n) (rel : ℝ → ℝ → Prop) (x : ℝ) (state : SweepState n) : Prop :=
  ∀ e h, state.helpers.get e = some h → rel (P.pt h.vertex).1 x

def DiagonalsOriented (P : Input n) (state : SweepState n) : Prop :=
  ∀ e ∈ state.diagonals, (P.pt e.2).1 < (P.pt e.1).1

theorem emitToHelper_helpers (state : SweepState n) (v e : Fin n) (allHelpers : Bool) :
    (emitToHelper state v e allHelpers).helpers = state.helpers := by
  unfold emitToHelper
  split
  · rfl
  · split <;> rfl

private theorem emitToHelper_oriented (P : Input n) (state : SweepState n) (v e : Fin n) (allHelpers : Bool)
    (hPast : HelperTimeBound P (· < ·) (P.pt v).1 state) (hOld : DiagonalsOriented P state) :
    DiagonalsOriented P (emitToHelper state v e allHelpers) := by
  unfold emitToHelper
  split
  · exact hOld
  · rename_i h he
    split
    · intro pair hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hPast e h he
      · exact hOld pair hp
    · exact hOld

private theorem remember_bound (P : Input n) (state : SweepState n) (e : Fin n) (helper : Helper n) (x : ℝ)
    (hBefore : HelperTimeBound P (· ≤ ·) x state) (hTime : (P.pt helper.vertex).1 ≤ x) :
    HelperTimeBound P (· ≤ ·) x (remember state e helper) := by
  intro f h hf
  by_cases hEq : f = e
  · subst f
    have hRead : (remember state e helper).helpers.get e = some helper := by
      change (state.helpers.set e.val (some helper) e.isLt)[e.val] = some helper
      rw [Vector.getElem_set_self]
    exact (Option.some.inj (hRead.symm.trans hf)) ▸ hTime
  · have hRead : (remember state e helper).helpers.get f = state.helpers.get f := by
      change (state.helpers.set e.val (some helper) e.isLt)[f.val] = state.helpers[f.val]
      rw [Vector.getElem_set_ne e.isLt f.isLt (fun h => hEq (Fin.ext h).symm)]
    exact hBefore f h (hRead.symm ▸ hf)

theorem sweepVertex_oriented_and_helpers (P : Input n) (next : Equiv.Perm (Fin n)) (v : Fin n)
    (kind : MonotoneVertexKind) (state : SweepState n) (hPast : HelperTimeBound P (· < ·) (P.pt v).1 state)
    (hOld : DiagonalsOriented P state) :
    let out := (sweepVertex P next v kind state).out
    DiagonalsOriented P out ∧ HelperTimeBound P (· ≤ ·) (P.pt v).1 out := by
  let p := next.symm v
  let x := (P.pt v).1
  let retired := if (P.pt p).1 < x then erase P next x p state.active else (⟨state.active, 4⟩ : Counted (Tree n))
  let pending := if (P.pt p).1 < x then emitToHelper state v p false else state
  let query : Counted (Option (Fin n)) := match kind with
    | .split | .merge | .queryLower => findBelow P next x (P.pt v).2 retired.out
    | _ => ⟨none, 4⟩
  let helper : Helper n := ⟨v,kind⟩
  let afterQuery := match query.out with
    | none => pending
    | some e => remember (emitToHelper pending v e (kind == MonotoneVertexKind.split)) e helper
  have hPending : DiagonalsOriented P pending ∧ HelperTimeBound P (· < ·) x pending := by
    unfold pending
    split
    · exact ⟨emitToHelper_oriented P state v p false hPast hOld,
        fun e h hh => hPast e h ((emitToHelper_helpers state v p false).symm ▸ hh)⟩
    · exact ⟨hOld,hPast⟩
  have hQuery : DiagonalsOriented P afterQuery ∧ HelperTimeBound P (· ≤ ·) x afterQuery := by
    cases hq : query.out with
    | none =>
      simp only [afterQuery, hq]
      exact ⟨hPending.1, fun e h hh => (hPending.2 e h hh).le⟩
    | some e =>
      simp only [afterQuery, hq]
      exact ⟨emitToHelper_oriented P pending v e _ hPending.2 hPending.1,
        remember_bound P _ e helper x
          (fun f h hh => (hPending.2 f h ((emitToHelper_helpers pending v e _).symm ▸ hh)).le) le_rfl⟩
  let updated := if x < (P.pt (next v)).1 then remember afterQuery v helper else afterQuery
  change DiagonalsOriented P updated ∧ HelperTimeBound P (· ≤ ·) x updated
  unfold updated
  split
  · exact ⟨hQuery.1, remember_bound P afterQuery v helper x hQuery.2 le_rfl⟩
  · exact hQuery

theorem sweepVertices_oriented (P : Input n) (next : Equiv.Perm (Fin n))
    (events : List (Fin n × MonotoneVertexKind)) (state : SweepState n)
    (hOrder : events.Pairwise fun a b => (P.pt a.1).1 < (P.pt b.1).1)
    (hPast : ∀ e ∈ events, HelperTimeBound P (· < ·) (P.pt e.1).1 state)
    (hOld : DiagonalsOriented P state) : DiagonalsOriented P (sweepVertices P next events state).out := by
  induction events generalizing state with
  | nil => exact hOld
  | cons head tail ih =>
    obtain ⟨v,kind⟩ := head
    obtain ⟨hHead,hTail⟩ := List.pairwise_cons.mp hOrder
    obtain ⟨hNew,hTime⟩ := sweepVertex_oriented_and_helpers P next v kind state (hPast _ List.mem_cons_self) hOld
    exact ih (sweepVertex P next v kind state).out hTail
      (fun e he f h hh => (hTime f h hh).trans_lt (hHead e he)) hNew

theorem prepareMonotoneDiagonals_endpoints_forward (P : Input n) (next : Equiv.Perm (Fin n))
    (hX : Function.Injective fun i => (P.pt i).1) :
    ∀ e ∈ (prepareMonotoneDiagonals P next).out, (P.pt e.2).1 < (P.pt e.1).1 := by
  have hOrder := (prepareMonotoneEvents_verified P next hX).2.1
  apply sweepVertices_oriented P next (prepareMonotoneEvents P next).out (SweepState.empty n) hOrder
  · intro e he f h hh
    simp [SweepState.empty, Vector.get] at hh
  · simp [DiagonalsOriented, SweepState.empty]

def StatusAt (P : Input n) (next : Fin n → Fin n) (active : ℝ → Fin n → Prop) (x : ℝ) (tree : Tree n) : Prop :=
  Balanced P tree ∧ Ordered P next x tree ∧ ∀ e, e ∈ tree.lines ↔ active x e

private theorem log2_mono {a b : ℕ} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases ha : a = 0
  · simp [ha]
  · exact (Nat.le_log2 ((Nat.pos_of_ne_zero ha).trans_le h).ne').mpr ((Nat.log2_self_le ha).trans h)

private theorem ordered_size_le {next : Fin n → Fin n} {x : ℝ} {tree : Tree n}
    (hBal : Balanced P tree) (hOrder : Ordered P next x tree) : size tree ≤ n := by
  have hNo : tree.lines.Nodup := by
    change tree.lines.Pairwise (· ≠ ·)
    apply List.Pairwise.imp _ hOrder
    intro a b hlt hEq
    subst b
    exact (lt_irrefl _) hlt
  have hCard := Finset.card_le_univ (s := tree.lines.toFinset)
  rw [List.toFinset_card_of_nodup hNo, Fintype.card_fin] at hCard
  exact hBal.size_eq ▸ hCard

theorem retired_status (B : S.CyclicBoundary) (v : Fin n) {tree : Tree n}
    (h : StatusAt P B.next (lowerActiveBefore P B.next) (P.pt v).1 tree) :
    let p := B.next.symm v
    let x := (P.pt v).1
    let result := if (P.pt p).1 < x then erase P B.next x p tree else (⟨tree, 4⟩ : Counted (Tree n))
    Balanced P result.out ∧ Ordered P B.next x result.out ∧
    (∀ e, e ∈ result.out.lines ↔ lowerActiveBefore P B.next x e ∧ B.next e ≠ v) ∧
    result.steps ≤ 640 * n.log2 + 420 := by
  let p := B.next.symm v
  let x := (P.pt v).1
  have hp : B.next p = v := B.next.apply_symm_apply v
  obtain ⟨hBal, hOrd, hState⟩ := h
  have hLog := log2_mono (ordered_size_le hBal hOrd)
  have hBefore : lowerActiveBefore P B.next x p ↔ (P.pt p).1 < x := by
    simp [lowerActiveBefore, hp, x]
  by_cases hLeft : (P.pt (B.next.symm v)).1 < (P.pt v).1
  · have hOld := (hState p).mpr (hBefore.mpr hLeft)
    obtain ⟨hNew, hSorted, hMem, hSteps⟩ := erase_verified hBal hOrd hOld
    simp only [ite_eq_left hLeft]
    refine ⟨hNew, hSorted, ?_, hSteps.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hLog) _)⟩
    intro e
    rw [hMem, hState, and_comm]
    exact and_congr_right (fun _ => Iff.intro (fun h he => h (B.next.injective (he.trans hp.symm)))
      (fun h he => h ((congrArg B.next he).trans hp)))
  · simp only [ite_eq_right hLeft]
    refine ⟨hBal, hOrd, ?_, by omega⟩
    intro e
    refine (hState e).trans ⟨fun ha => ⟨ha, ?_⟩, And.left⟩
    intro he
    have hEP := B.next.injective (he.trans hp.symm)
    exact hLeft (hBefore.mp (hEP ▸ ha))

private theorem inserted_status (B : S.CyclicBoundary) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) (v : Fin n) {tree : Tree n}
    (hBal : Balanced P tree) (hOrd : Ordered P B.next (P.pt v).1 tree)
    (hState : ∀ e, e ∈ tree.lines ↔ lowerActiveBefore P B.next (P.pt v).1 e ∧ B.next e ≠ v) :
    let x := (P.pt v).1
    let result := if x < (P.pt (B.next v)).1 then insert P B.next x v tree else (⟨tree, 4⟩ : Counted (Tree n))
    StatusAt P B.next (lowerActiveAfter P B.next) x result.out ∧ result.steps ≤ 640 * n.log2 + 420 := by
  let x := (P.pt v).1
  have hLog := log2_mono (ordered_size_le hBal hOrd)
  by_cases hRight : (P.pt v).1 < (P.pt (B.next v)).1
  · have hNe : ∀ e ∈ tree.lines, lowerHeight P B.next v x ≠ lowerHeight P B.next e x := by
      intro e he
      have hBefore := (hState e).mp he
      have hDifferent : v ≠ e := by
        intro heq
        subst e
        exact (lt_irrefl x) hBefore.1.1
      have hAfter := (lowerActive_cross_vertex P B.next hX v e).mpr (Or.inr hBefore)
      exact lowerHeight_ne_after B hGP hDifferent ⟨le_rfl, hRight⟩ hAfter
    obtain ⟨hNew, hSorted, hMem, hSteps⟩ := insert_verified hBal hOrd hNe
    simp only [ite_eq_left hRight]
    refine ⟨⟨hNew, hSorted, ?_⟩, hSteps.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hLog) _)⟩
    intro e
    rw [hMem, hState, lowerActive_cross_vertex P B.next hX v e]
    exact or_congr (and_iff_left hRight).symm Iff.rfl
  · simp only [ite_eq_right hRight]
    refine ⟨⟨hBal, hOrd, ?_⟩, by omega⟩
    intro e
    rw [hState, lowerActive_cross_vertex P B.next hX v e]
    exact ⟨Or.inr, fun h => h.resolve_left fun he => hRight he.2⟩

theorem sweepVertex_status (B : S.CyclicBoundary) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) (v : Fin n) (kind : MonotoneVertexKind) (state : SweepState n)
    (h : StatusAt P B.next (lowerActiveBefore P B.next) (P.pt v).1 state.active) :
    let result := sweepVertex P B.next v kind state
    StatusAt P B.next (lowerActiveAfter P B.next) (P.pt v).1 result.out.active ∧
      result.steps ≤ 1456 * n.log2 + 1064 := by
  let p := B.next.symm v
  let x := (P.pt v).1
  let retired := if (P.pt p).1 < x then erase P B.next x p state.active else (⟨state.active, 4⟩ : Counted (Tree n))
  let inserted := if x < (P.pt (B.next v)).1 then insert P B.next x v retired.out else (⟨retired.out, 4⟩ : Counted (Tree n))
  let query : Counted (Option (Fin n)) := match kind with
    | .split | .merge | .queryLower => findBelow P B.next x (P.pt v).2 retired.out
    | _ => ⟨none, 4⟩
  obtain ⟨hBal, hOrd, hMem, hRetire⟩ := retired_status B v h
  obtain ⟨hStatus, hInsert⟩ := inserted_status B hGP hX v hBal hOrd hMem
  have hQuery : query.steps ≤ 176 * n.log2 + 112 := by
    have hLog := log2_mono (ordered_size_le hBal hOrd)
    have hSteps := (findBelow_steps P B.next x (P.pt v).2 retired.out hBal).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 176 hLog) 112)
    cases kind <;> dsimp only [query] <;> first | exact hSteps | omega
  refine ⟨hStatus, ?_⟩
  change retired.steps + query.steps + inserted.steps + 112 ≤ _
  change retired.steps ≤ _ at hRetire
  change inserted.steps ≤ _ at hInsert
  omega

theorem status_advance_to_next (B : S.CyclicBoundary) (hGP : Projection.GeneralPosition P) {a b : ℝ}
    (hAB : a < b) (hGap : ∀ e : Fin n, ¬ (a < (P.pt e).1 ∧ (P.pt e).1 < b)) {tree : Tree n}
    (h : StatusAt P B.next (lowerActiveAfter P B.next) a tree) :
    StatusAt P B.next (lowerActiveBefore P B.next) b tree := by
  obtain ⟨hBal, hOrd, hMem⟩ := h
  have hSame (e : Fin n) : lowerActiveAfter P B.next a e ↔ lowerActiveBefore P B.next b e := by
    constructor
    · intro he
      exact ⟨he.1.trans_lt hAB, le_of_not_gt fun h => hGap _ ⟨he.2, h⟩⟩
    · intro he
      exact ⟨le_of_not_gt fun h => hGap _ ⟨h, he.1⟩, hAB.trans_le he.2⟩
  refine ⟨hBal, ?_, fun e => (hMem e).trans (hSame e)⟩
  apply List.Pairwise.imp_of_mem _ hOrd
  intro e f he hf hLT
  have hNe : e ≠ f := fun h => (lt_irrefl _) (h ▸ hLT)
  exact lowerHeight_order_through_slab B hGP hNe hAB ((hMem e).mp he) ((hMem f).mp hf)
    ((hSame e).mp ((hMem e).mp he)) ((hSame f).mp ((hMem f).mp hf)) hLT

def consecutiveColumns (P : Input n) : List (Fin n × MonotoneVertexKind) → Prop
  | a :: b :: tail =>
    (P.pt a.1).1 < (P.pt b.1).1 ∧ (∀ e : Fin n, ¬ ((P.pt a.1).1 < (P.pt e).1 ∧ (P.pt e).1 < (P.pt b.1).1)) ∧
      consecutiveColumns P (b :: tail)
  | _ => True

theorem consecutive_of_complete (P : Input n) (passed events : List (Fin n × MonotoneVertexKind))
    (hOrder : (passed ++ events).Pairwise fun a b => (P.pt a.1).1 < (P.pt b.1).1)
    (hAll : ∀ e : Fin n, e ∈ (passed ++ events).map Prod.fst) : consecutiveColumns P events := by
  induction events generalizing passed with
  | nil => trivial
  | cons a tail ih =>
    cases tail with
    | nil => trivial
    | cons b tail =>
      obtain ⟨_, hTail, hAcross⟩ := List.pairwise_append.mp hOrder
      obtain ⟨hA, hTail'⟩ := List.pairwise_cons.mp hTail
      have hB := (List.pairwise_cons.mp hTail').1
      refine ⟨hA b List.mem_cons_self, ?_, ?_⟩
      · intro e he
        obtain ⟨w, hw, hEq⟩ := List.mem_map.mp (hAll e)
        rcases List.mem_append.mp hw with hPre | hPost
        · exact (hAcross w hPre a List.mem_cons_self).not_ge (hEq.symm ▸ he.1.le)
        · rcases List.mem_cons.mp hPost with rfl | hPost
          · exact (lt_irrefl _) (hEq.symm ▸ he.1)
          · rcases List.mem_cons.mp hPost with rfl | hPost
            · exact (lt_irrefl _) (hEq.symm ▸ he.2)
            · exact (hB w hPost).not_ge (hEq.symm ▸ he.2.le)
      · apply ih (passed ++ [a])
        · simpa only [List.append_assoc, List.singleton_append] using hOrder
        · simpa only [List.append_assoc, List.singleton_append] using hAll

private theorem sweepVertices_rate (B : S.CyclicBoundary) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) (events : List (Fin n × MonotoneVertexKind)) (state : SweepState n)
    (hColumns : consecutiveColumns P events)
    (hStart : ∀ v kind, events.head? = some (v,kind) → StatusAt P B.next (lowerActiveBefore P B.next) (P.pt v).1 state.active) :
    (sweepVertices P B.next events state).steps ≤ (1456 * n.log2 + 1072) * events.length + 4 := by
  induction events generalizing state with
  | nil => simp [sweepVertices]
  | cons event tail ih =>
    obtain ⟨v, kind⟩ := event
    let current := sweepVertex P B.next v kind state
    obtain ⟨hStatus, hStep⟩ := sweepVertex_status B hGP hX v kind state (hStart _ _ rfl)
    have hRest : consecutiveColumns P tail := by
      cases tail with
      | nil => trivial
      | cons next rest => exact hColumns.2.2
    have hNext w k (hw : tail.head? = some (w,k)) :
        StatusAt P B.next (lowerActiveBefore P B.next) (P.pt w).1 current.out.active := by
      cases tail with
      | nil => simp at hw
      | cons next rest =>
        have he : next = (w,k) := Option.some.inj hw
        subst next
        exact status_advance_to_next B hGP hColumns.1 hColumns.2.1 hStatus
    have hTail := ih current.out hRest hNext
    simp only [sweepVertices, List.length_cons, Nat.mul_succ]
    change current.steps + (sweepVertices P B.next tail current.out).steps + 8 ≤ _
    change current.steps ≤ _ at hStep
    omega

theorem prepareMonotoneDiagonals_rate (B : S.CyclicBoundary) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) :
    (prepareMonotoneDiagonals P B.next).steps ≤
      104 * (n.log2 + 2) * max 1 n + (1456 * n.log2 + 1144) * n + 24 := by
  let events := prepareMonotoneEvents P B.next
  obtain ⟨hPerm, hSorted, _, hWork⟩ := prepareMonotoneEvents_verified P B.next hX
  have hAll (e : Fin n) : e ∈ events.out.map Prod.fst := hPerm.mem_iff.mpr (List.mem_finRange e)
  have hCols : consecutiveColumns P events.out := consecutive_of_complete P [] _ hSorted hAll
  have hStart (v kind) (hv : events.out.head? = some (v,kind)) :
      StatusAt P B.next (lowerActiveBefore P B.next) (P.pt v).1 (SweepState.empty n).active := by
    refine ⟨.nil, .nil, ?_⟩
    intro e
    constructor
    · simp [SweepState.empty, MeetingTree.Tree.lines]
    · intro he
      exfalso
      obtain ⟨event, heMem, heLabel⟩ := List.mem_map.mp (hAll e)
      cases hList : events.out with
      | nil => simp [hList] at hv
      | cons head rest =>
        have hHead : head = (v,kind) := Option.some.inj (by simpa only [hList, List.head?_cons] using hv)
        subst head
        rw [hList] at heMem hSorted
        rcases List.mem_cons.mp heMem with rfl | heTail
        · exact lt_irrefl _ (heLabel.symm ▸ he.1)
        · exact (List.pairwise_cons.mp hSorted).1 event heTail |>.not_gt (heLabel.symm ▸ he.1)
  have hRate := sweepVertices_rate B hGP hX events.out (SweepState.empty n) hCols hStart
  have hLength : events.out.length = n := by simpa only [List.length_map, List.length_finRange] using hPerm.length_eq
  rw [hLength] at hRate
  change events.steps ≤ _ at hWork
  change events.steps + (sweepVertices P B.next events.out (SweepState.empty n)).steps + 8 * n + 12 ≤ _
  simp only [Nat.add_mul] at hRate ⊢
  omega

end
end ConvexLean.PolygonVisibility.MonotoneStatus
