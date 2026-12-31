import ConvexLean.PolygonMonotoneSweepUpdates
import ConvexLean.PolygonTriangulationDiagonal

/-! Every split is joined at its query, and a pending merge is joined
when its helper is replaced or the corresponding edge retires. -/

namespace ConvexLean.PolygonVisibility.MonotoneStatus

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {S : PolygonSides P R}

def ActiveHelpers (state : SweepState n) : Prop :=
  ∀ e ∈ state.active.lines, ∃ helper, state.helpers.get e = some helper

def QueryAvailable (P : Input n) (next : Equiv.Perm (Fin n)) (v : Fin n) (kind : MonotoneVertexKind)
    (state : SweepState n) : Prop :=
  kind = .split ∨ kind = .merge ∨ kind = .queryLower →
    ∃ e ∈ state.active.lines, next e ≠ v ∧ queriedSide P next v kind state = some e

theorem sweepVertices_append_out (P : Input n) (next : Equiv.Perm (Fin n))
    (before after : List (Fin n × MonotoneVertexKind)) (state : SweepState n) :
    (sweepVertices P next (before++after) state).out =
      (sweepVertices P next after (sweepVertices P next before state).out).out := by
  induction before generalizing state with
  | nil => rfl
  | cons event rest ih =>
    obtain ⟨v,kind⟩ := event
    change (sweepVertices P next (rest++after) (sweepVertex P next v kind state).out).out = _
    exact ih (sweepVertex P next v kind state).out

theorem sweepVertex_keeps_diagonals (P : Input n) (next : Equiv.Perm (Fin n)) (v : Fin n)
    (kind : MonotoneVertexKind) (state : SweepState n) {edge : Fin n × Fin n}
    (h : edge ∈ state.diagonals) : edge ∈ (sweepVertex P next v kind state).out.diagonals := by
  rw [sweepVertex_diagonals]
  exact List.mem_append_right _ h

theorem sweepVertices_keeps_diagonals (P : Input n) (next : Equiv.Perm (Fin n))
    (events : List (Fin n × MonotoneVertexKind)) (state : SweepState n) {edge : Fin n × Fin n}
    (h : edge ∈ state.diagonals) : edge ∈ (sweepVertices P next events state).out.diagonals := by
  induction events generalizing state with
  | nil => exact h
  | cons event events ih =>
    exact ih (sweepVertex P next event.1 event.2 state).out
      (sweepVertex_keeps_diagonals P next event.1 event.2 state h)

theorem sweepVertex_preserves_active_helpers (B : S.CyclicBoundary) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) (v : Fin n) (kind : MonotoneVertexKind) (state : SweepState n)
    (hStatus : StatusAt P B.next (lowerActiveBefore P B.next) (P.pt v).1 state.active)
    (hHelpers : ActiveHelpers state) : ActiveHelpers (sweepVertex P B.next v kind state).out := by
  intro e he
  have hAfter := ((sweepVertex_status B hGP hX v kind state hStatus).1.2.2 e).mp he
  have hBefore := (lowerActive_cross_vertex P B.next hX v e).mp hAfter
  rw [sweepVertex_helpers]
  split
  · exact ⟨_,rfl⟩
  · rename_i hSkip
    rcases hBefore with hNew | ⟨hOld,_⟩
    · exact (hSkip (Or.inl hNew)).elim
    · exact hHelpers e ((hStatus.2.2 e).mpr hOld)

theorem sweepVertex_split_emits (P : Input n) (next : Equiv.Perm (Fin n)) (v : Fin n) (state : SweepState n)
    (hHelpers : ActiveHelpers state) (hQuery : QueryAvailable P next v .split state) :
    ∃ u, (v,u) ∈ (sweepVertex P next v .split state).out.diagonals := by
  obtain ⟨e,he,_,hChoice⟩ := hQuery (Or.inl rfl)
  obtain ⟨u,hu⟩ := hHelpers e he
  refine ⟨u.vertex,?_⟩
  rw [sweepVertex_diagonals,hChoice]
  simp [helperDiagonal,hu]

def PendingMerge (state : SweepState n) (v : Fin n) : Prop :=
  ∃ e ∈ state.active.lines, state.helpers.get e = some ⟨v,.merge⟩

theorem sweepVertex_merge_installs (B : S.CyclicBoundary) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) (v : Fin n) (state : SweepState n)
    (hStatus : StatusAt P B.next (lowerActiveBefore P B.next) (P.pt v).1 state.active)
    (hQuery : QueryAvailable P B.next v .merge state) : PendingMerge (sweepVertex P B.next v .merge state).out v := by
  obtain ⟨e,he,hEnd,hChoice⟩ := hQuery (Or.inr (Or.inl rfl))
  have hAfter := (lowerActive_cross_vertex P B.next hX v e).mpr (Or.inr ⟨(hStatus.2.2 e).mp he,hEnd⟩)
  refine ⟨e,((sweepVertex_status B hGP hX v .merge state hStatus).1.2.2 e).mpr hAfter,?_⟩
  rw [sweepVertex_helpers,hChoice,ite_eq_left (Or.inr rfl)]

theorem sweepVertex_pending_merge_step (B : S.CyclicBoundary) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) (v merge : Fin n) (kind : MonotoneVertexKind) (state : SweepState n)
    (hStatus : StatusAt P B.next (lowerActiveBefore P B.next) (P.pt v).1 state.active)
    (hPending : PendingMerge state merge) :
    let result := (sweepVertex P B.next v kind state).out
    (v,merge) ∈ result.diagonals ∨ PendingMerge result merge := by
  obtain ⟨e,he,hHelper⟩ := hPending
  have hBefore := (hStatus.2.2 e).mp he
  by_cases hRetire : B.next e = v
  · have hEdge : B.next.symm v = e := B.next.symm_apply_eq.mpr hRetire.symm
    left
    rw [sweepVertex_diagonals,hEdge,ite_eq_left hBefore.1]
    simp [helperDiagonal,hHelper]
  · by_cases hReplace : queriedSide P B.next v kind state = some e
    · left
      rw [sweepVertex_diagonals,hReplace]
      simp [helperDiagonal,hHelper]
    · right
      have hSurvives := (lowerActive_cross_vertex P B.next hX v e).mpr (Or.inr ⟨hBefore,hRetire⟩)
      refine ⟨e,((sweepVertex_status B hGP hX v kind state hStatus).1.2.2 e).mpr hSurvives,?_⟩
      have hNe : e ≠ v := fun he => hBefore.1.ne (congrArg (fun u => (P.pt u).1) he)
      rw [sweepVertex_helpers]
      simp [hNe,hReplace,hHelper]

def SweepHasStatus (P : Input n) (next : Equiv.Perm (Fin n)) (events : List (Fin n × MonotoneVertexKind))
    (state : SweepState n) : Prop :=
  ∀ before v kind after, events = before++(v,kind)::after →
    StatusAt P next (lowerActiveBefore P next) (P.pt v).1 (sweepVertices P next before state).out.active

def SweepHasHelpers (P : Input n) (next : Equiv.Perm (Fin n)) (events : List (Fin n × MonotoneVertexKind))
    (state : SweepState n) : Prop :=
  ∀ before v kind after, events = before++(v,kind)::after → ActiveHelpers (sweepVertices P next before state).out

def SweepHasQueries (P : Input n) (next : Equiv.Perm (Fin n)) (events : List (Fin n × MonotoneVertexKind))
    (state : SweepState n) : Prop :=
  ∀ before v kind after, events = before++(v,kind)::after → QueryAvailable P next v kind (sweepVertices P next before state).out

theorem sweepVertices_status_helpers {S : PolygonSides P R} (B : S.CyclicBoundary) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun u => (P.pt u).1) (events : List (Fin n × MonotoneVertexKind)) (state : SweepState n)
    (hCols : consecutiveColumns P events)
    (hStart : ∀ v kind, events.head? = some (v,kind) → StatusAt P B.next (lowerActiveBefore P B.next) (P.pt v).1 state.active)
    (hHelpers : ActiveHelpers state) :
    SweepHasStatus P B.next events state ∧ SweepHasHelpers P B.next events state ∧
      ∀ v kind, events.getLast? = some (v,kind) →
        StatusAt P B.next (lowerActiveAfter P B.next) (P.pt v).1 (sweepVertices P B.next events state).out.active := by
  induction events generalizing state with
  | nil =>
    refine ⟨?_,?_,?_⟩
    · intro before v kind after he
      cases before <;> cases he
    · intro before v kind after he
      cases before <;> cases he
    · intro v kind he
      cases he
  | cons event rest ih =>
    obtain ⟨v,kind⟩ := event
    let current := (sweepVertex P B.next v kind state).out
    have hStatus := hStart v kind rfl
    have hAfter := (sweepVertex_status B hGP hX v kind state hStatus).1
    have hNewHelpers := sweepVertex_preserves_active_helpers B hGP hX v kind state hStatus hHelpers
    have hRestCols : consecutiveColumns P rest := by
      cases rest with
      | nil => trivial
      | cons e tail => exact hCols.2.2
    have hNext (u : Fin n) (k : MonotoneVertexKind) (hHead : rest.head? = some (u,k)) :
        StatusAt P B.next (lowerActiveBefore P B.next) (P.pt u).1 current.active := by
      cases rest with
      | nil => simp at hHead
      | cons e tail =>
        have he := Option.some.inj hHead
        subst e
        exact status_advance_to_next B hGP hCols.1 hCols.2.1 hAfter
    obtain ⟨hSuffix,hSuffixHelpers,hLast⟩ := ih current hRestCols hNext hNewHelpers
    refine ⟨?_,?_,?_⟩
    · intro before u k after he
      cases before with
      | nil =>
        have hEq : (v,kind) = (u,k) := (List.cons.inj he).1
        have hu : v = u := congrArg Prod.fst hEq
        subst u
        exact hStatus
      | cons first before =>
        obtain ⟨hEq,hTail⟩ := List.cons.inj he
        subst first
        exact hSuffix before u k after hTail
    · intro before u k after he
      cases before with
      | nil => exact hHelpers
      | cons first before =>
        obtain ⟨hEq,hTail⟩ := List.cons.inj he
        subst first
        exact hSuffixHelpers before u k after hTail
    · intro u k he
      cases rest with
      | nil =>
        have hEq : (v,kind) = (u,k) := Option.some.inj he
        obtain ⟨hu,hk⟩ := Prod.mk.inj hEq
        subst u
        subst k
        exact hAfter
      | cons next tail =>
        exact hLast u k he

private theorem sweepHasStatus_tail {B : S.CyclicBoundary} {v : Fin n} {kind : MonotoneVertexKind}
    {rest : List (Fin n × MonotoneVertexKind)} {state : SweepState n}
    (h : SweepHasStatus P B.next ((v,kind)::rest) state) :
    SweepHasStatus P B.next rest (sweepVertex P B.next v kind state).out := by
  intro before u k after he
  exact h ((v,kind)::before) u k after (congrArg ((v,kind)::·) he)

theorem sweepVertices_pending_merge_emitted {B : S.CyclicBoundary} (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun u => (P.pt u).1) (events : List (Fin n × MonotoneVertexKind))
    (state : SweepState n) (merge : Fin n) (hPending : PendingMerge state merge)
    (hStatus : SweepHasStatus P B.next events state)
    (hEnd : (sweepVertices P B.next events state).out.active.lines = []) :
    ∃ v kind, (v,kind) ∈ events ∧ (v,merge) ∈ (sweepVertices P B.next events state).out.diagonals := by
  induction events generalizing state with
  | nil =>
    obtain ⟨e,he,_⟩ := hPending
    change state.active.lines = [] at hEnd
    rw [hEnd] at he
    cases he
  | cons event rest ih =>
    obtain ⟨v,kind⟩ := event
    let current := (sweepVertex P B.next v kind state).out
    rcases sweepVertex_pending_merge_step B hGP hX v merge kind state (hStatus [] v kind rest rfl) hPending with hh | hh
    · exact ⟨v,kind,List.mem_cons_self,sweepVertices_keeps_diagonals P B.next rest current hh⟩
    · obtain ⟨w,k,hFound,hChord⟩ := ih current hh (sweepHasStatus_tail hStatus) hEnd
      exact ⟨w,k,List.mem_cons_of_mem _ hFound,hChord⟩

theorem preparedMonotoneSweep_status_helpers (B : S.CyclicBoundary) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun u => (P.pt u).1) :
    let events := (prepareMonotoneEvents P B.next).out
    let state := SweepState.empty n
    SweepHasStatus P B.next events state ∧ SweepHasHelpers P B.next events state ∧
      (sweepVertices P B.next events state).out.active.lines = [] := by
  let events := (prepareMonotoneEvents P B.next).out
  let state := SweepState.empty n
  obtain ⟨hPerm,hSorted,_,_⟩ := prepareMonotoneEvents_verified P B.next hX
  have hAll (v : Fin n) : v ∈ events.map Prod.fst := hPerm.mem_iff.mpr (List.mem_finRange v)
  have hCols := consecutive_of_complete P [] events hSorted hAll
  have hStart (v : Fin n) (k : MonotoneVertexKind) (hv : events.head? = some (v,k)) :
      StatusAt P B.next (lowerActiveBefore P B.next) (P.pt v).1 state.active := by
    refine ⟨.nil,.nil,?_⟩
    intro e
    constructor
    · simp [state,SweepState.empty,MeetingTree.Tree.lines]
    · intro he
      exfalso
      obtain ⟨event,hEvent,hLabel⟩ := List.mem_map.mp (hAll e)
      cases hList : events with
      | nil => simp [hList] at hv
      | cons head tail =>
        have hHead : head = (v,k) := Option.some.inj (by simpa only [hList,List.head?_cons] using hv)
        subst head
        rw [hList] at hEvent
        have hOrder : ((v,k)::tail).Pairwise (fun a b => (P.pt a.1).1 < (P.pt b.1).1) := by
          simpa only [← hList] using hSorted
        rcases List.mem_cons.mp hEvent with rfl | hTail
        · exact lt_irrefl _ (hLabel.symm ▸ he.1)
        · exact ((List.pairwise_cons.mp hOrder).1 event hTail).not_gt (hLabel.symm ▸ he.1)
  have hHelpers : ActiveHelpers state := by simp [ActiveHelpers,state,SweepState.empty,MeetingTree.Tree.lines]
  obtain ⟨hStatus,hEveryHelper,hLastStatus⟩ := sweepVertices_status_helpers B hGP hX events state hCols hStart hHelpers
  refine ⟨hStatus,hEveryHelper,?_⟩
  change (sweepVertices P B.next events state).out.active.lines = []
  cases hLast : events.getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff.mp hLast]
    rfl
  | some last =>
    obtain ⟨u,k⟩ := last
    have hFinal := hLastStatus u k hLast
    obtain ⟨before,hBefore⟩ := List.getLast?_eq_some_iff.mp hLast
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    have hEnds := ((hFinal.2.2 e).mp he).2
    obtain ⟨event,hMember,hValue⟩ := List.mem_map.mp (hAll (B.next e))
    have hOrder : (before++[(u,k)]).Pairwise (fun a b => (P.pt a.1).1 < (P.pt b.1).1) := by
      simpa only [← hBefore] using hSorted
    rw [hBefore] at hMember
    rcases List.mem_append.mp hMember with earlier | atEnd
    · exact ((List.pairwise_append.mp hOrder).2.2 event earlier (u,k) (by simp)).not_gt (hValue.symm ▸ hEnds)
    · have heq : event = (u,k) := List.mem_singleton.mp atEnd
      subst event
      exact lt_irrefl _ (hValue.symm ▸ hEnds)

theorem sweepVertices_completes_queried_corners {B : S.CyclicBoundary}
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun u => (P.pt u).1)
    (events : List (Fin n × MonotoneVertexKind)) (state : SweepState n)
    (hStatus : SweepHasStatus P B.next events state) (hHelpers : SweepHasHelpers P B.next events state)
    (hQueries : SweepHasQueries P B.next events state)
    (hEnd : (sweepVertices P B.next events state).out.active.lines = []) :
    (∀ v, (v,.split) ∈ events → ∃ u, (v,u) ∈ (sweepVertices P B.next events state).out.diagonals) ∧
    (∀ v, (v,.merge) ∈ events → ∃ u, (u,v) ∈ (sweepVertices P B.next events state).out.diagonals) := by
  constructor
  · intro v hv
    obtain ⟨before,after,hSplit⟩ := List.append_of_mem hv
    obtain ⟨u,hChord⟩ := sweepVertex_split_emits P B.next v (sweepVertices P B.next before state).out
      (hHelpers before v .split after hSplit) (hQueries before v .split after hSplit)
    refine ⟨u,?_⟩
    rw [hSplit,sweepVertices_append_out]
    exact sweepVertices_keeps_diagonals P B.next after _ hChord
  · intro v hv
    obtain ⟨before,after,hSplit⟩ := List.append_of_mem hv
    let beforeMerge := (sweepVertices P B.next before state).out
    let afterMerge := (sweepVertex P B.next v .merge beforeMerge).out
    have hPending : PendingMerge afterMerge v := sweepVertex_merge_installs B hGP hX v beforeMerge
      (hStatus before v .merge after hSplit) (hQueries before v .merge after hSplit)
    have hStatusAfter : SweepHasStatus P B.next after afterMerge := by
      intro earlier u k later he
      have hWhole : events = (before++(v,.merge)::earlier)++(u,k)::later := by
        rw [hSplit,he,List.append_assoc,List.cons_append]
      have hAt := hStatus (before++(v,.merge)::earlier) u k later hWhole
      rw [sweepVertices_append_out] at hAt
      exact hAt
    have hNoPending : (sweepVertices P B.next after afterMerge).out.active.lines = [] := by
      rw [hSplit,sweepVertices_append_out] at hEnd
      exact hEnd
    obtain ⟨w,_,_,hChord⟩ := sweepVertices_pending_merge_emitted hGP hX after afterMerge v hPending hStatusAfter hNoPending
    refine ⟨w,?_⟩
    rw [hSplit,sweepVertices_append_out]
    exact hChord

theorem prepareMonotoneDiagonals_completes_split_merge (B : S.CyclicBoundary) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun u => (P.pt u).1)
    (hQueries : SweepHasQueries P B.next (prepareMonotoneEvents P B.next).out (SweepState.empty n)) :
    let diagonals := (prepareMonotoneDiagonals P B.next).out
    (∀ v, monotoneVertexKind P B.next v = .split → ∃ u, (v,u) ∈ diagonals ∧ (P.pt u).1 < (P.pt v).1) ∧
    (∀ v, monotoneVertexKind P B.next v = .merge → ∃ u, (u,v) ∈ diagonals ∧ (P.pt v).1 < (P.pt u).1) := by
  let events := (prepareMonotoneEvents P B.next).out
  obtain ⟨hStatus,hHelpers,hEnd⟩ := preparedMonotoneSweep_status_helpers B hGP hX
  obtain ⟨hSplit,hMerge⟩ := sweepVertices_completes_queried_corners hGP hX events (SweepState.empty n) hStatus hHelpers hQueries hEnd
  obtain ⟨hPerm,_,hKind,_⟩ := prepareMonotoneEvents_verified P B.next hX
  have hActual (v : Fin n) : (v,monotoneVertexKind P B.next v) ∈ events := by
    obtain ⟨⟨w,k⟩,hw,hValue⟩ := List.mem_map.mp (hPerm.mem_iff.mpr (List.mem_finRange v))
    change w = v at hValue
    subst w
    rw [← hKind v k hw]
    exact hw
  have hOriented := prepareMonotoneDiagonals_endpoints_forward P B.next hX
  constructor
  · intro v hv
    obtain ⟨u,hu⟩ := hSplit v (hv ▸ hActual v)
    exact ⟨u,hu,hOriented (v,u) hu⟩
  · intro v hv
    obtain ⟨u,hu⟩ := hMerge v (hv ▸ hActual v)
    exact ⟨u,hu,hOriented (u,v) hu⟩

theorem preparedMonotoneSweep_has_queries (B : S.CyclicBoundary) (hLeft : S.LeftNeighborhood)
    (hCompact : IsCompact R) (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun u => (P.pt u).1) :
    SweepHasQueries P B.next (prepareMonotoneEvents P B.next).out (SweepState.empty n) := by
  let events := (prepareMonotoneEvents P B.next).out
  obtain ⟨hPerm,hSorted,hKinds,_⟩ := prepareMonotoneEvents_verified P B.next hX
  obtain ⟨hStatus,_,_⟩ := preparedMonotoneSweep_status_helpers B hGP hX
  have hAll (v : Fin n) : v ∈ events.map Prod.fst := hPerm.mem_iff.mpr (List.mem_finRange v)
  intro before v kind after hShape hQuery
  change events = before++(v,kind)::after at hShape
  have hInter : (v,kind) ∈ events := by rw [hShape]; exact List.mem_append_right _ List.mem_cons_self
  have hKind : kind = monotoneVertexKind P B.next v := hKinds v kind hInter
  cases before with
  | nil =>
    have hMin (u : Fin n) (hu : u ≠ v) : (P.pt v).1 < (P.pt u).1 := by
      obtain ⟨event,hEvent,hLabel⟩ := List.mem_map.mp (hAll u)
      change events = (v,kind)::after at hShape
      rw [hShape] at hEvent
      rcases List.mem_cons.mp hEvent with rfl | hTail
      · exact (hu hLabel.symm).elim
      · have hOrder : ((v,kind)::after).Pairwise (fun a b => (P.pt a.1).1 < (P.pt b.1).1) := by
          rw [← hShape]
          exact hSorted
        exact hLabel ▸ (List.pairwise_cons.mp hOrder).1 event hTail
    have hp := hMin (B.next.symm v) (S.distinctEndpoints _ (B.incoming v))
    have hq := hMin (B.next v) (S.distinctEndpoints _ (B.outgoing v)).symm
    have hTurn := B.leftmost_turn hLeft hGP hCompact v hMin
    have hFirst : kind = .start := hKind.trans (by simp [monotoneVertexKind,hp,hq,hTurn])
    rw [hFirst] at hQuery
    rcases hQuery with h | h | h <;> cases h
  | cons first earlier =>
    cases hLast : (first::earlier).getLast? with
    | none => simp at hLast
    | some event =>
      obtain ⟨a,tag⟩ := event
      obtain ⟨pre,hBefore⟩ := List.getLast?_eq_some_iff.mp hLast
      have hWhole : events = pre++(a,tag)::(v,kind)::after := by
        rw [hShape,hBefore,List.append_assoc,List.singleton_append]
      have hColumns : consecutiveColumns P ((a,tag)::(v,kind)::after) := by
        apply consecutive_of_complete P pre
        · rw [← hWhole]
          exact hSorted
        · rw [← hWhole]
          exact hAll
      obtain ⟨e,_,hFound,hActive,hNot,_,_,_⟩ := queriedSide_identifies_band B hLeft hCompact hGP hX hColumns.1 hColumns.2.1
        (hKind ▸ hQuery) (sweepVertices P B.next (first::earlier) (SweepState.empty n)).out
        (hStatus (first::earlier) v kind after hShape)
      exact ⟨e,hActive,hNot,hKind.symm ▸ hFound⟩

theorem prepareMonotoneDiagonals_completes_split_merge_geometry (B : S.CyclicBoundary) (hLeft : S.LeftNeighborhood)
    (hCompact : IsCompact R) (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun u => (P.pt u).1) :
    let diagonals := (prepareMonotoneDiagonals P B.next).out
    (∀ v, monotoneVertexKind P B.next v = .split → ∃ u, (v,u) ∈ diagonals ∧ (P.pt u).1 < (P.pt v).1) ∧
    (∀ v, monotoneVertexKind P B.next v = .merge → ∃ u, (u,v) ∈ diagonals ∧ (P.pt v).1 < (P.pt u).1) :=
  prepareMonotoneDiagonals_completes_split_merge B hGP hX (preparedMonotoneSweep_has_queries B hLeft hCompact hGP hX)

end

end ConvexLean.PolygonVisibility.MonotoneStatus
