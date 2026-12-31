import ConvexLean.VisibilityParentEndpoint

/-! Enumerate constant parent intervals using one logarithmic search per run. -/
namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)

variable {n : ℕ}

structure ParentRun (n : ℕ) where
  start : Fin n
  stop : ℕ
  parent : Option (Fin n)

def scanParentRuns (C : BoundaryOrder n) (parents : Fin n → ParentMap n) (target : Fin n) :
    ℕ → ℕ → Counted (List (ParentRun n))
  | 0, _ => ⟨[], 4⟩
  | fuel + 1, start =>
    if hi : start < n then
      let here : Fin n := ⟨start, hi⟩
      let endpoint := parentRunLast C parents target here
      let rest := scanParentRuns C parents target fuel (endpoint.out + 1)
      let run : ParentRun n := ⟨here, endpoint.out + 1, parents (C.fromRoot target here) target⟩
      ⟨run :: rest.out, endpoint.steps + rest.steps + 12⟩
    else ⟨[], 4⟩

theorem scanParentRuns_steps (C : BoundaryOrder n) (parents : Fin n → ParentMap n) (target : Fin n)
    (fuel start : ℕ) :
    let result := scanParentRuns C parents target fuel start
    result.steps ≤ result.out.length * (16 * (n.log2 + 1) + 16) + 4 := by
  induction fuel generalizing start with
  | zero => simp [scanParentRuns]
  | succ k ih =>
    by_cases h : start < n
    · let here : Fin n := ⟨start, h⟩
      let endpoint := parentRunLast C parents target here
      let rest := scanParentRuns C parents target k (endpoint.out + 1)
      have hEnd : endpoint.steps ≤ 16 * (n.log2 + 1) + 4 := parentRunLast_steps C parents target here
      have hTail : rest.steps ≤ rest.out.length * (16 * (n.log2 + 1) + 16) + 4 := ih (endpoint.out + 1)
      simp only [scanParentRuns, dite_eq_left h, List.length_cons, Nat.add_mul, Nat.one_mul]
      change endpoint.steps + rest.steps + 12 ≤
        rest.out.length * (16 * (n.log2 + 1) + 16) + (16 * (n.log2 + 1) + 16) + 4
      omega
    · simp [scanParentRuns, h]

def ParentRun.Exact (C : BoundaryOrder n) (parents : Fin n → ParentMap n) (target : Fin n)
    (run : ParentRun n) : Prop :=
  run.start.val < run.stop ∧ run.stop ≤ n ∧
    ∀ v : Fin n, run.start ≤ v → (parents (C.fromRoot target v) target = run.parent ↔ v.val < run.stop)

theorem scanParentRuns_exact {P : Input n} {R : Set Point} (C : BoundaryOrder n)
    (trees : ∀ t : Fin n, RootPaths P R t) (hNoCrossing : BoundaryNoncrossing C trees)
    (target : Fin n) (fuel start : ℕ) (hStart : 0 < start) :
    ∀ run ∈ (scanParentRuns C (rootParents trees) target fuel start).out,
      start ≤ run.start.val ∧ run.Exact C (rootParents trees) target := by
  induction fuel generalizing start with
  | zero => simp [scanParentRuns]
  | succ k ih =>
    by_cases h : start < n
    · let here : Fin n := ⟨start, h⟩
      let endpoint := parentRunLast C (rootParents trees) target here
      obtain ⟨hBegin, hLast, hRun⟩ := rootParentRunLast_correct C trees hNoCrossing target here hStart
      change start ≤ endpoint.out at hBegin
      change endpoint.out < n at hLast
      simp only [scanParentRuns, dite_eq_left h, List.mem_cons]
      rintro run (rfl | hIn)
      · refine ⟨le_rfl, ?_, ?_, ?_⟩
        · change start < endpoint.out + 1
          omega
        · change endpoint.out + 1 ≤ n
          omega
        · intro v hv
          exact (hRun v hv).trans Nat.lt_succ_iff.symm
      · obtain ⟨hAfter, hExact⟩ := ih (endpoint.out + 1) (Nat.succ_pos _) run hIn
        exact ⟨by omega, hExact⟩
    · simp [scanParentRuns, h]

theorem scanParentRuns_cover {P : Input n} {R : Set Point} (C : BoundaryOrder n)
    (trees : ∀ t : Fin n, RootPaths P R t) (hNoCrossing : BoundaryNoncrossing C trees)
    (target : Fin n) (fuel start : ℕ) (hStart : 0 < start) (hFuel : n ≤ start + fuel)
    (v : Fin n) (hV : start ≤ v.val) :
    ∃ run ∈ (scanParentRuns C (rootParents trees) target fuel start).out,
      run.start ≤ v ∧ v.val < run.stop := by
  induction fuel generalizing start with
  | zero => have hLt := v.isLt; omega
  | succ k ih =>
    have h : start < n := hV.trans_lt v.isLt
    let here : Fin n := ⟨start, h⟩
    let endpoint := parentRunLast C (rootParents trees) target here
    obtain ⟨hBegin, _, _⟩ := rootParentRunLast_correct C trees hNoCrossing target here hStart
    change start ≤ endpoint.out at hBegin
    simp only [scanParentRuns, dite_eq_left h, List.mem_cons]
    by_cases hHere : v.val < endpoint.out + 1
    · exact ⟨_, Or.inl rfl, hV, hHere⟩
    · have hNext : endpoint.out + 1 ≤ v.val := le_of_not_gt hHere
      have hEnough : n ≤ endpoint.out + 1 + k := by omega
      obtain ⟨run, hr, hBefore, hAfter⟩ := ih (endpoint.out + 1) (Nat.succ_pos _) hEnough hNext
      exact ⟨run, Or.inr hr, hBefore, hAfter⟩

theorem scanParentRuns_stops_ordered {P : Input n} {R : Set Point} (C : BoundaryOrder n)
    (trees : ∀ t : Fin n, RootPaths P R t) (hNoCrossing : BoundaryNoncrossing C trees)
    (target : Fin n) (fuel start : ℕ) (hStart : 0 < start) :
    ((scanParentRuns C (rootParents trees) target fuel start).out).Pairwise (fun a b => a.stop < b.stop) := by
  induction fuel generalizing start with
  | zero => simp [scanParentRuns]
  | succ k ih =>
    by_cases h : start < n
    · let here : Fin n := ⟨start, h⟩
      let endpoint := parentRunLast C (rootParents trees) target here
      simp only [scanParentRuns, dite_eq_left h, List.pairwise_cons]
      refine ⟨?_, ih (endpoint.out + 1) (Nat.succ_pos _)⟩
      intro run hIn
      obtain ⟨hBefore, hRun⟩ := scanParentRuns_exact C trees hNoCrossing target k (endpoint.out + 1)
        (Nat.succ_pos _) run hIn
      exact hBefore.trans_lt hRun.1
    · simp [scanParentRuns, h]

theorem scanParentRuns_departure {P : Input n} {R : Set Point} (C : BoundaryOrder n)
    (trees : ∀ t : Fin n, RootPaths P R t) (hNoCrossing : BoundaryNoncrossing C trees)
    (target : Fin n) (fuel start : ℕ) (hStart : 0 < start) {run : ParentRun n}
    (hIn : run ∈ (scanParentRuns C (rootParents trees) target fuel start).out) :
    ∃ i : Fin n, i.val + 1 = run.stop ∧
      rootParents trees (C.fromRoot target i) target ≠ rootParents trees (C.next (C.fromRoot target i)) target := by
  let parents := rootParents trees
  obtain ⟨hBegin, hEndLo, hEndHi, hRun⟩ := scanParentRuns_exact C trees hNoCrossing target fuel start hStart run hIn
  have hPos : 0 < run.stop := by omega
  let i : Fin n := ⟨run.stop - 1, by omega⟩
  have hIS : run.start ≤ i := show run.start.val ≤ run.stop - 1 by omega
  have hIN : i.val + 1 = run.stop := by change run.stop - 1 + 1 = _; omega
  have hi : parents (C.fromRoot target i) target = run.parent := (hRun i hIS).mpr (by change run.stop - 1 < _; omega)
  refine ⟨i, hIN, ?_⟩
  change parents (C.fromRoot target i) target ≠ parents (C.next (C.fromRoot target i)) target
  rw [C.advances, hi]
  rcases hEndHi.lt_or_eq with hInside | hWrap
  · let nextIndex : Fin n := ⟨run.stop, hInside⟩
    have he : advance i = nextIndex := Fin.ext (by simp only [advance, hIN, Nat.mod_eq_of_lt hInside, nextIndex])
    rw [he]
    intro hEqual
    exact (lt_irrefl run.stop) ((hRun nextIndex hEndLo.le).mp hEqual.symm)
  · have hZero : (advance i).val = 0 := by simp only [advance, hIN, hWrap, Nat.mod_self]
    rw [C.startsAt target _ hZero]
    intro hEqual
    have hNil : parents (C.fromRoot target i) target = none := hi.trans (hEqual.trans ((rootParents_none_iff trees target target).mpr rfl))
    have hSelf := (rootParents_none_iff trees (C.fromRoot target i) target).mp hNil
    have hEqualRank := (C.fromRoot target).injective (hSelf.trans (C.startsAt target _ hZero).symm)
    have hi0 := congrArg Fin.val hEqualRank
    change i.val = (advance i).val at hi0
    omega

end ConvexLean.PolygonVisibility.ParentJournal
