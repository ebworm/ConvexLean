import ConvexLean.VisibilityDeltaSchedule

/-! Complete lists of changed parents reconstruct the corresponding snapshot at each visit. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)

variable {n : ℕ}

theorem expected_of_differences (before after : ParentMap n) (changes : List (Change n))
    (write : ∀ e ∈ changes, e.parent = after e.child)
    (cover : ∀ v, before v ≠ after v → ∃ e ∈ changes, e.child = v) :
    expected before changes = after := by
  induction changes generalizing before with
  | nil =>
    funext v
    by_contra h
    obtain ⟨e, he, _⟩ := cover v h
    simp at he
  | cons c cs ih =>
    change expected (changeMap before c) cs = after
    apply ih
    · intro e he
      exact write e (List.mem_cons_of_mem c he)
    · intro v h
      by_cases hv : v = c.child
      · subst v
        simp [changeMap, write c List.mem_cons_self] at h
      · have hBefore : before v ≠ after v := by simpa [changeMap, hv] using h
        obtain ⟨e, he, heV⟩ := cover v hBefore
        rcases List.mem_cons.mp he with rfl | he
        · exact (hv heV.symm).elim
        · exact ⟨e, he, heV⟩

private theorem sourceTrace_indexed (vs : List (Visit n)) (state : ℕ → ParentMap n)
    (h : ∀ i (hi : i < vs.length), expected (state i) vs[i].changes = state (i + 1)) :
    sourceTrace (state 0) vs =
      List.ofFn (fun i : Fin vs.length => (vs[i.val].source, state (i.val + 1))) := by
  induction vs generalizing state with
  | nil => simp [sourceTrace]
  | cons v vs ih =>
    have hHead : expected (state 0) v.changes = state 1 := h 0 (by simp)
    have hTail (i : ℕ) (hi : i < vs.length) :
        expected (state (i + 1)) vs[i].changes = state (i + 1 + 1) := by
      exact h (i + 1) (by simp only [List.length_cons]; omega)
    simp only [sourceTrace, hHead, List.length_cons, List.ofFn_succ,
      Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
    exact congrArg (List.cons (v.source, state 1)) (ih (fun i => state (i + 1)) hTail)

def snapshotBefore (order : Fin n ≃ Fin n) (initial : ParentMap n)
    (parent : Fin n → ParentMap n) (i : ℕ) : ParentMap n :=
  if hi : 0 < i ∧ i - 1 < n then parent (order ⟨i - 1, hi.2⟩) else initial

@[simp] theorem snapshotBefore_zero (order : Fin n ≃ Fin n) (initial : ParentMap n)
    (parent : Fin n → ParentMap n) : snapshotBefore order initial parent 0 = initial := by
  simp [snapshotBefore]

@[simp] theorem snapshotBefore_after (order : Fin n ≃ Fin n) (initial : ParentMap n)
    (parent : Fin n → ParentMap n) (i : Fin n) :
    snapshotBefore order initial parent (i.val + 1) = parent (order i) := by
  simp [snapshotBefore, i.isLt]

def changesAt (es : List (Event n)) (i : ℕ) : List (Change n) :=
  (es.filter fun e => decide (eventRank e = i)).map Prod.snd

structure ScheduleDiffs (order : Fin n ≃ Fin n) (first : List (Change n)) (es : List (Event n))
    (initial : ParentMap n) (parent : Fin n → ParentMap n) : Prop where
  init : expected (empty n).read first = initial
  writes : ∀ i : Fin n, ∀ e ∈ changesAt es i.val, e.parent = parent (order i) e.child
  complete : ∀ (i : Fin n) (v : Fin n), snapshotBefore order initial parent i.val v ≠ parent (order i) v →
    ∃ e ∈ changesAt es i.val, e.child = v

theorem schedule_trees_exact (order : Fin n ≃ Fin n) (first : List (Change n)) (es : List (Event n))
    (initial : ParentMap n) (parent : Fin n → ParentMap n) (spec : ScheduleDiffs order first es initial parent) :
    (schedule order first es).out.trees = List.ofFn (fun i : Fin n => (order i, parent (order i))) := by
  let T := (schedule order first es).out
  let g := snapshotBefore order initial parent
  have hLen : T.visits.length = n := by simp [T, schedule]
  have hVisit (i : ℕ) (hi : i < T.visits.length) :
      T.visits[i] = ⟨order ⟨i, hi.trans_eq hLen⟩, changesAt es i⟩ :=
    schedule_visit order first es ⟨i, hi.trans_eq hLen⟩
  have hAt (i : ℕ) (hi : i < T.visits.length) : expected (g i) T.visits[i].changes = g (i + 1) := by
    let key : Fin n := ⟨i, hi.trans_eq hLen⟩
    rw [hVisit i hi]
    change expected (g i) (changesAt es i) = g (key.val + 1)
    rw [show g (key.val + 1) = parent (order key) from snapshotBefore_after order initial parent key]
    exact expected_of_differences _ _ _ (spec.writes key) (spec.complete key)
  change sourceTrace (expected (empty n).read first) T.visits = _
  rw [spec.init, ← snapshotBefore_zero order initial parent, sourceTrace_indexed T.visits g hAt]
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using hLen
  · intro i hi hi'
    simp only [List.getElem_ofFn]
    have hV : i < T.visits.length := by simpa only [List.length_ofFn] using hi
    rw [hVisit i hV]
    change (order ⟨i, hV.trans_eq hLen⟩, g (i + 1)) = _
    rw [show g (i + 1) = parent (order ⟨i, hV.trans_eq hLen⟩) from
      snapshotBefore_after order initial parent ⟨i, hV.trans_eq hLen⟩]

theorem schedule_certified {P : Input n} {R : Set Point} (order : Fin n ≃ Fin n)
    (first : List (Change n)) (es : List (Event n)) (initial : ParentMap n)
    (parent : Fin n → ParentMap n) (spec : ScheduleDiffs order first es initial parent)
    (oneHop : ∀ s v, (P.pt s).1 < (P.pt v).1 → (parent s v = some s ↔ Sees R (P.pt s) (P.pt v))) :
    (schedule order first es).out.Certified P R := by
  constructor
  intro s f hf v hX
  rw [schedule_trees_exact order first es initial parent spec] at hf
  obtain ⟨i, he⟩ := List.mem_ofFn.mp hf
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  exact oneHop _ _ hX

noncomputable def reportScheduled {P : Input n} {R : Set Point} (order : Fin n ≃ Fin n)
    (first : List (Change n)) (es : List (Event n)) (h : (schedule order first es).out.Certified P R) :
    Counted (FanPrepare.Reports P R) := reportsFrom (schedule order first es) h

theorem reportScheduled_complete {P : Input n} {R : Set Point} (order : Fin n ≃ Fin n)
    (first : List (Change n)) (es : List (Event n)) (h : (schedule order first es).out.Certified P R) :
    (reportScheduled order first es h).out.Complete := reports_complete _ h

theorem reportScheduled_steps {P : Input n} {R : Set Point} (order : Fin n ≃ Fin n)
    (first : List (Change n)) (es : List (Event n)) (h : (schedule order first es).out.Certified P R) :
    (reportScheduled order first es h).steps ≤ 84 * (n + first.length + es.length + 1) := by
  have hRep := reports_steps _ h
  rw [schedule_totalEdits] at hRep
  have hSched := schedule_steps order first es
  change (schedule order first es).steps + (reports (schedule order first es).out h).steps ≤ _
  omega

end ConvexLean.PolygonVisibility.ParentJournal
