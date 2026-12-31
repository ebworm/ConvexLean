import ConvexLean.PolygonMonotoneCriticalSlabs

/-! Read the exact helper and diagonal changes of the executable sweep. -/

namespace ConvexLean.PolygonVisibility.MonotoneStatus

open Cost (Counted)
noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {S : PolygonSides P R}

def queriedSide (P : Input n) (next : Equiv.Perm (Fin n)) (v : Fin n) (kind : MonotoneVertexKind)
    (state : SweepState n) : Option (Fin n) :=
  let x := (P.pt v).1
  let p := next.symm v
  let tree := if (P.pt p).1 < x then (erase P next x p state.active).out else state.active
  match kind with
  | .split | .merge | .queryLower => (findBelow P next x (P.pt v).2 tree).out
  | _ => none

def helperDiagonal (state : SweepState n) (v e : Fin n) (unconditional : Bool) : List (Fin n × Fin n) :=
  match state.helpers.get e with
  | none => []
  | some h => if unconditional || h.kind == .merge then [(v,h.vertex)] else []

theorem emitToHelper_diagonals (state : SweepState n) (v e : Fin n) (all : Bool) :
    (emitToHelper state v e all).diagonals = helperDiagonal state v e all ++ state.diagonals := by
  cases hRead : state.helpers.get e with
  | none => simp [emitToHelper,helperDiagonal,hRead]
  | some h =>
    simp only [emitToHelper,helperDiagonal,hRead]
    split <;> rfl

private theorem remember_helpers (state : SweepState n) (e f : Fin n) (h : Helper n) :
    (remember state e h).helpers.get f = if f = e then some h else state.helpers.get f := by
  by_cases hEq : f = e
  · subst f
    rw [ite_eq_left rfl]
    change (state.helpers.set e.val (some h) e.isLt)[e.val] = some h
    rw [Vector.getElem_set_self]
  · have hVal : e.val ≠ f.val := fun h => hEq (Fin.ext h.symm)
    rw [ite_eq_right hEq]
    change (state.helpers.set e.val (some h) e.isLt)[f.val] = state.helpers[f.val]
    rw [Vector.getElem_set_ne e.isLt f.isLt hVal]

theorem sweepVertex_helpers (P : Input n) (next : Equiv.Perm (Fin n)) (v : Fin n) (kind : MonotoneVertexKind)
    (state : SweepState n) (e : Fin n) :
    (sweepVertex P next v kind state).out.helpers.get e =
      if (e = v ∧ (P.pt v).1 < (P.pt (next v)).1) ∨ queriedSide P next v kind state = some e then
        some ⟨v,kind⟩ else state.helpers.get e := by
  let x := (P.pt v).1
  let p := next.symm v
  let retired := if (P.pt p).1 < x then erase P next x p state.active else
    (⟨state.active,4⟩ : Counted (MeetingTree.Tree n))
  let pending := if (P.pt p).1 < x then emitToHelper state v p false else state
  let query : Option (Fin n) := match kind with
    | .split | .merge | .queryLower => (findBelow P next x (P.pt v).2 retired.out).out
    | _ => none
  let helper : Helper n := ⟨v,kind⟩
  let afterQuery := match query with
    | none => pending
    | some u => remember (emitToHelper pending v u (kind == MonotoneVertexKind.split)) u helper
  have hp : pending.helpers = state.helpers := by unfold pending; split <;> simp [emitToHelper_helpers]
  have hq : queriedSide P next v kind state = query := by
    cases kind <;> simp only [queriedSide,query,retired,x,p] <;> split <;> rfl
  have hAfter : afterQuery.helpers.get e = if query = some e then some helper else state.helpers.get e := by
    cases hCase : query with
    | none => simp [afterQuery,hCase,hp]
    | some u =>
      simp only [afterQuery,hCase,remember_helpers,emitToHelper_helpers,hp,Option.some.injEq,eq_comm]
  have hActual : (sweepVertex P next v kind state).out.helpers =
      (if x < (P.pt (next v)).1 then remember afterQuery v helper else afterQuery).helpers := by
    unfold sweepVertex
    cases kind <;> rfl
  rw [hActual,hq]
  by_cases hNew : (P.pt v).1 < (P.pt (next v)).1
  · have hNew' : x < (P.pt (next v)).1 := hNew
    simp only [ite_eq_left hNew',hNew,remember_helpers,hAfter,and_true]
    by_cases hE : e = v <;> simp [hE,helper]
  · simp [hNew,hAfter,helper,x]

theorem sweepVertex_diagonals (P : Input n) (next : Equiv.Perm (Fin n)) (v : Fin n) (kind : MonotoneVertexKind)
    (state : SweepState n) : (sweepVertex P next v kind state).out.diagonals =
    ((queriedSide P next v kind state).elim [] fun e => helperDiagonal state v e (kind == .split)) ++
      (if (P.pt (next.symm v)).1 < (P.pt v).1 then helperDiagonal state v (next.symm v) false else []) ++
      state.diagonals := by
  let x := (P.pt v).1
  let p := next.symm v
  let retired := if (P.pt p).1 < x then erase P next x p state.active else
    (⟨state.active,4⟩ : Counted (MeetingTree.Tree n))
  let pending := if (P.pt p).1 < x then emitToHelper state v p false else state
  let query : Option (Fin n) := match kind with
    | .split | .merge | .queryLower => (findBelow P next x (P.pt v).2 retired.out).out
    | _ => none
  let helper : Helper n := ⟨v,kind⟩
  let afterQuery := match query with
    | none => pending
    | some e => remember (emitToHelper pending v e (kind == MonotoneVertexKind.split)) e helper
  have hp : pending.helpers = state.helpers := by unfold pending; split <;> simp [emitToHelper_helpers]
  have hpDiagonal : pending.diagonals =
      (if (P.pt p).1 < x then helperDiagonal state v p false else []) ++ state.diagonals := by
    unfold pending
    split <;> simp [emitToHelper_diagonals]
  have hq : queriedSide P next v kind state = query := by
    cases kind <;> simp only [queriedSide,query,retired,x,p] <;> split <;> rfl
  have hActual : (sweepVertex P next v kind state).out.diagonals =
      (if x < (P.pt (next v)).1 then remember afterQuery v helper else afterQuery).diagonals := by
    unfold sweepVertex
    cases kind <;> rfl
  have hRemove : (if x < (P.pt (next v)).1 then remember afterQuery v helper else afterQuery).diagonals =
      afterQuery.diagonals := by split <;> rfl
  rw [hActual,hRemove,hq]
  change afterQuery.diagonals =
    (query.elim [] (fun e => helperDiagonal state v e (kind == MonotoneVertexKind.split)) ++ _) ++ state.diagonals
  cases hCase : query with
  | none => simpa [afterQuery,hCase,p,x] using hpDiagonal
  | some e =>
    have hD : helperDiagonal pending v e (kind == MonotoneVertexKind.split) =
        helperDiagonal state v e (kind == MonotoneVertexKind.split) := by
      simp only [helperDiagonal,hp]
    simp only [afterQuery,hCase,remember,emitToHelper_diagonals,hD,hpDiagonal,Option.elim_some,List.append_assoc,x,p]

theorem queriedSide_identifies_band (B : S.CyclicBoundary) (hLeft : S.LeftNeighborhood)
    (hCompact : IsCompact R) (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    {a b : Fin n} (hWidth : (P.pt a).1 < (P.pt b).1)
    (hNo : ∀ i, ¬ (P.pt i).1 ∈ Set.Ioo (P.pt a).1 (P.pt b).1)
    (hEvent : monotoneVertexKind P B.next b = .split ∨ monotoneVertexKind P B.next b = .merge ∨
      monotoneVertexKind P B.next b = .queryLower) (state : SweepState n)
    (hStatus : StatusAt P B.next (lowerActiveBefore P B.next) (P.pt b).1 state.active) :
    ∃ e f, queriedSide P B.next b (monotoneVertexKind P B.next b) state = some e ∧
      e ∈ state.active.lines ∧ B.next e ≠ b ∧ BandSlab P B a b e f ∧
      lowerHeight P B.next e (P.pt b).1 < (P.pt b).2 ∧ (P.pt b).2 ≤ lowerHeight P B.next f (P.pt b).1 := by
  obtain ⟨e,f,hSlab,hEnd,hBelow,hTop,_⟩ := query_event_has_previous_band B hLeft hCompact hGP hX hWidth hNo hEvent
  obtain ⟨hBal,hOrdered,hActive,_⟩ := retired_status B b hStatus
  have hFind := hSlab.findBelow_at_wall hX hEnd hBelow hTop hBal hOrdered hActive
  have he : e ∈ state.active.lines := hStatus.2.2 e |>.mpr ⟨hSlab.lowerLeft.trans_lt hSlab.width,hSlab.lowerRight⟩
  refine ⟨e,f,?_,he,hEnd,hSlab,hBelow,hTop⟩
  rcases hEvent with hk | hk | hk <;>
    simpa only [queriedSide,hk,apply_ite (fun result : Counted (MeetingTree.Tree n) => result.out)] using hFind

end
end ConvexLean.PolygonVisibility.MonotoneStatus
