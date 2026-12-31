import ConvexLean.AreaUpperCapRequests
import ConvexLean.AreaUpperCapRootHints
import ConvexLean.AreaIndexedBoundaryReads

/-! Select only requested stored caps and first/last crossing hints.
One mutable cursor and one most recent output per owner suffice. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)
open scoped Classical

structure UpperCapFilterState (n : Nat) where
  rows : Array (BoundaryCursorData (Fin n))
  last : Array (Option ℝ)

def upperCapFilterMatch {n : Nat} (hints : Array UpperCapHints) (row : BoundaryCursorData (Fin n))
    (request : UpperCapRequest n) : Bool :=
  let roots := hints.getD request.2.val (none, none)
  decide ((row.previous.bind BoundaryPiece.endsAt) = some request.1 ∨ roots.1 = some request.1 ∨ roots.2 = some request.1)

def stepUpperCapFilter {n : Nat} (hints : Array UpperCapHints) (request : UpperCapRequest n)
    (state : UpperCapFilterState n) : Counted (UpperCapFilterState n × Bool) :=
  let seek := seekBoundaryContacts state.rows request.1 (fun _ => false) request.2
  let row := seek.out.1.getD request.2.val (emptyBoundaryCursor _)
  let keep := upperCapFilterMatch hints row request && decide (state.last.getD request.2.val none ≠ some request.1)
  let updated := if keep then state.last.setIfInBounds request.2.val (some request.1) else state.last
  ⟨(⟨seek.out.1, updated⟩, keep), seek.steps + 88⟩

def runUpperCapFilter {n : Nat} (hints : Array UpperCapHints) :
    List (UpperCapRequest n) → UpperCapFilterState n → Counted (UpperCapFilterState n × List (UpperCapRequest n))
  | [], state => ⟨(state, []), 4⟩
  | request :: tail, state =>
    let step := stepUpperCapFilter hints request state
    let rest := runUpperCapFilter hints tail step.out.1
    ⟨(rest.out.1, if step.out.2 then request :: rest.out.2 else rest.out.2), step.steps + rest.steps + 12⟩

def logicalUpperCapFilter {n : Nat} (eligible : UpperCapRequest n → Bool) :
    List (UpperCapRequest n) → (Fin n → Option ℝ) → List (UpperCapRequest n)
  | [], _ => []
  | request :: tail, last =>
    if eligible request && decide (last request.2 ≠ some request.1) then
      request :: logicalUpperCapFilter eligible tail (fun i => if i = request.2 then some request.1 else last i)
    else logicalUpperCapFilter eligible tail last

theorem stepUpperCapFilter_work {n : Nat} (hints : Array UpperCapHints) (request : UpperCapRequest n)
    (state : UpperCapFilterState n) (hRows : state.rows.size = n) (hLast : state.last.size = n) :
    let step := stepUpperCapFilter hints request state
    step.out.1.rows.size = n ∧ step.out.1.last.size = n ∧
      step.steps + 12 * indexedBoundaryWork n step.out.1.rows = 12 * indexedBoundaryWork n state.rows + 236 := by
  have hSeek := seekBoundaryContacts_work state.rows hRows request.1 (fun _ => false) request.2
  have hShape := (seekBoundaryContacts_lookup state.rows hRows request.1 (fun _ => false) request.2 request.2).1
  simp only [stepUpperCapFilter]
  refine ⟨hShape, ?_, by omega⟩
  split <;> simp [hLast]

theorem runUpperCapFilter_work {n : Nat} (hints : Array UpperCapHints) (requests : List (UpperCapRequest n))
    (state : UpperCapFilterState n) (hRows : state.rows.size = n) (hLast : state.last.size = n) :
    let result := runUpperCapFilter hints requests state
    result.out.1.rows.size = n ∧ result.out.1.last.size = n ∧
      result.steps + 12 * indexedBoundaryWork n result.out.1.rows =
        12 * indexedBoundaryWork n state.rows + 248 * requests.length + 4 := by
  induction requests generalizing state with
  | nil => simp [runUpperCapFilter, hRows, hLast]; omega
  | cons request tail ih =>
    let step := stepUpperCapFilter hints request state
    obtain ⟨hNext, hNextLast, hStep⟩ := stepUpperCapFilter_work hints request state hRows hLast
    obtain ⟨hFinal, hFinalLast, hRest⟩ := ih step.out.1 hNext hNextLast
    refine ⟨hFinal, hFinalLast, ?_⟩
    let rest := runUpperCapFilter hints tail step.out.1
    change step.steps + 12 * indexedBoundaryWork n step.out.1.rows = 12 * indexedBoundaryWork n state.rows + 236 at hStep
    change rest.steps + 12 * indexedBoundaryWork n rest.out.1.rows =
      12 * indexedBoundaryWork n step.out.1.rows + 248 * tail.length + 4 at hRest
    change step.steps + rest.steps + 12 + 12 * indexedBoundaryWork n rest.out.1.rows =
      12 * indexedBoundaryWork n state.rows + 248 * (request :: tail).length + 4
    simp only [List.length_cons]
    omega

theorem stepUpperCapFilter_keep {n : Nat} (hints : Array UpperCapHints) (request : UpperCapRequest n)
    (state : UpperCapFilterState n) (hRows : state.rows.size = n) :
    (stepUpperCapFilter hints request state).out.2 =
      (upperCapFilterMatch hints (boundaryCursorAt state.rows request.1 request.2) request &&
        decide (state.last.getD request.2.val none ≠ some request.1)) := by
  have hSeek := (seekBoundaryContacts_lookup state.rows hRows request.1 (fun _ => false) request.2 request.2).2
  rw [ite_eq_left rfl] at hSeek
  simp only [stepUpperCapFilter, hSeek]
  rfl

theorem stepUpperCapFilter_last {n : Nat} (hints : Array UpperCapHints) (request : UpperCapRequest n)
    (state : UpperCapFilterState n) (hLast : state.last.size = n) (i : Fin n) :
    let step := stepUpperCapFilter hints request state
    step.out.1.last.getD i.val none =
      if step.out.2 then (if i = request.2 then some request.1 else state.last.getD i.val none) else state.last.getD i.val none := by
  let step := stepUpperCapFilter hints request state
  change (if step.out.2 then state.last.setIfInBounds request.2.val (some request.1) else state.last).getD i.val none =
    if step.out.2 then (if i = request.2 then some request.1 else state.last.getD i.val none) else state.last.getD i.val none
  by_cases he : step.out.2 = true
  · simp only [he, ite_true]
    have hi : i.val < state.last.size := i.isLt.trans_eq hLast.symm
    have hNext : i.val < (state.last.setIfInBounds request.2.val (some request.1)).size := by simpa using hi
    rw [← Array.getElem_eq_getD (h := hNext), ← Array.getElem_eq_getD (h := hi)]
    by_cases hI : i = request.2
    · subst i
      simp
    · rw [ite_eq_right hI, Array.getElem_setIfInBounds_ne]
      exact fun h => hI (Fin.ext h.symm)
  · simp only [ite_eq_right he]

theorem runUpperCapFilter_logical {n : Nat} (hints : Array UpperCapHints) (original : Array (BoundaryCursorData (Fin n)))
    (requests : List (UpperCapRequest n)) (state : UpperCapFilterState n) (hRows : state.rows.size = n) (hLast : state.last.size = n)
    (hSorted : requests.Pairwise (fun a b => a.1 ≤ b.1))
    (hRead : ∀ request ∈ requests, boundaryCursorAt state.rows request.1 request.2 = boundaryCursorAt original request.1 request.2) :
    (runUpperCapFilter hints requests state).out.2 = logicalUpperCapFilter
      (fun request => upperCapFilterMatch hints (boundaryCursorAt original request.1 request.2) request)
      requests (fun i => state.last.getD i.val none) := by
  induction requests generalizing state with
  | nil => rfl
  | cons request tail ih =>
    let step := stepUpperCapFilter hints request state
    obtain ⟨hNext, hNextLast, _⟩ := stepUpperCapFilter_work hints request state hRows hLast
    obtain ⟨hHead, hTail⟩ := List.pairwise_cons.mp hSorted
    have hFuture (r : UpperCapRequest n) (hr : r ∈ tail) : boundaryCursorAt step.out.1.rows r.1 r.2 = boundaryCursorAt original r.1 r.2 :=
      (seekBoundaryContacts_cursorAt state.rows hRows (hHead r hr) (fun _ => false) request.2 r.2).trans
        (hRead r (List.mem_cons_of_mem _ hr))
    have hKeep : step.out.2 = (upperCapFilterMatch hints (boundaryCursorAt original request.1 request.2) request &&
        decide (state.last.getD request.2.val none ≠ some request.1)) := by
      rw [stepUpperCapFilter_keep hints request state hRows, hRead request List.mem_cons_self]
    have hResult := ih step.out.1 hNext hNextLast hTail hFuture
    simp only [runUpperCapFilter, logicalUpperCapFilter]
    change (if step.out.2 then request :: (runUpperCapFilter hints tail step.out.1).out.2
      else (runUpperCapFilter hints tail step.out.1).out.2) = _
    rw [hResult, ← hKeep]
    by_cases he : step.out.2 = true
    · simp only [he, ite_true, List.cons.injEq, true_and]
      congr 1
      funext i
      have hAt := stepUpperCapFilter_last hints request state hLast i
      change step.out.1.last.getD i.val none = (if step.out.2 then _ else _) at hAt
      simpa only [he, ite_true] using hAt
    · simp only [ite_eq_right he]
      congr 1
      funext i
      have hAt := stepUpperCapFilter_last hints request state hLast i
      change step.out.1.last.getD i.val none = (if step.out.2 then _ else _) at hAt
      simpa only [ite_eq_right he] using hAt

end ConvexLean.AreaEnvelope
