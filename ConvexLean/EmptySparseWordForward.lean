import ConvexLean.EmptySparseWordTangents
import ConvexLean.EmptySparseWordBatch
import ConvexLean.RayCutForward

/-! A forward cut uses the integer tangent planner followed by grouped
integer ray queries. Only the directory lookup for a batch is supplied
by the caller. -/

namespace ConvexLean.EmptySparseWords

open Cost (Counted)
open GeometricWordSize RaySearch RayGroups

variable {n : ℕ} {V : Type*} [LinearOrder V]

def runGroupWord (run : ℕ → ℕ → List (Job V) → Counted (Option (List V)))
    (height : ℕ) (jobs : List (Job V)) : Counted (List (V × V)) :=
  if jobs.isEmpty then ⟨[], 6⟩ else
    let k := jobs.length.log2
    let d := height - k
    if d + k = height then
      let result := run d k jobs
      ⟨(jobs.map Job.origin).zip (result.out.getD []), result.steps + 12 * jobs.length + 12⟩
    else ⟨[], 12⟩

def runForwardWord (d : Coordinates n) (rev : Bool) (p : Fin n) (id : V → Fin n)
    (run : ℕ → ℕ → List (Job V) → Counted (Option (List V))) (height : ℕ)
    (pos : V → ℕ) (left right : List V) (inRight : V → Bool) : Counted (List (V × V)) :=
  let plan := planListsWord d rev p id left right inRight
  let jobs := plan.out.filterMap activeJob
  let direct := plan.out.filterMap firstRecord
  let groups := groupJobs height pos jobs
  let batches := joinGroups (List.ofFn fun i : Fin (2 * 2 ^ height) =>
    runGroupWord run height (groups.out.getD i.val []))
  ⟨direct ++ batches.out, plan.steps + (table height).steps + groups.steps +
    batches.steps + 24 * left.length + 12⟩

variable {T : Terrain V} {d : Coordinates n} {rev : Bool} {p : Fin n} {id : V → Fin n}

theorem runGroupWord_refines (run : ℕ → ℕ → List (Job V) → Counted (Option (List V)))
    (atSlot : ℕ → Option V) (base height : ℕ)
    (dir : RayPreprocess.Directory T (RayLayout.padded atSlot base height)) (factor : ℕ)
    (hf : 1 ≤ factor)
    (hRun : ∀ dep k (he : dep + k = height) jobs,
      let real := runCutBatch atSlot dep k base (he.symm ▸ dir) jobs
      (run dep k jobs).out = real.out ∧ (run dep k jobs).steps ≤ factor * real.steps)
    (jobs : List (Job V)) :
    (runGroupWord run height jobs).out = (runGroup atSlot base height dir jobs).out ∧
      (runGroupWord run height jobs).steps ≤ factor * (runGroup atSlot base height dir jobs).steps := by
  by_cases hn : jobs.isEmpty = true
  · simp only [runGroupWord, runGroup, hn, ite_true]
    exact ⟨trivial, Nat.le_mul_of_pos_left _ (by omega)⟩
  · let k := jobs.length.log2
    let dep := height - k
    by_cases he : dep + k = height
    · have hh := hRun dep k he jobs
      have hPad : 12 * jobs.length + 12 ≤ factor * (12 * jobs.length + 12) :=
        Nat.le_mul_of_pos_left _ (by omega)
      simp only [runGroupWord, runGroup, hn]
      change _ ∧ _ ≤ _
      have he' : height - jobs.length.log2 + jobs.length.log2 = height := he
      simp only [he', dite_eq_left, ite_true]
      change ((jobs.map Job.origin).zip ((run dep k jobs).out.getD [])) =
          (jobs.map Job.origin).zip ((runCutBatch atSlot dep k base (he.symm ▸ dir) jobs).out.getD []) ∧
        (run dep k jobs).steps + 12 * jobs.length + 12 ≤
          factor * ((runCutBatch atSlot dep k base (he.symm ▸ dir) jobs).steps + 12 * jobs.length + 12)
      refine ⟨by rw [hh.1], ?_⟩
      have hRunSteps := hh.2
      simp only [Nat.mul_add] at hPad ⊢
      omega
    · have he' : ¬ height - jobs.length.log2 + jobs.length.log2 = height := he
      simp only [runGroupWord, runGroup, hn, he', ite_false]
      exact ⟨rfl, Nat.le_mul_of_pos_left _ (by omega)⟩

private theorem joinGroups_refines {A : Type*} (factor : ℕ) (hf : 1 ≤ factor)
    {words reals : List (Counted (List A))}
    (h : List.Forall₂ (fun w r => w.out = r.out ∧ w.steps ≤ factor * r.steps) words reals) :
    (joinGroups words).out = (joinGroups reals).out ∧
      (joinGroups words).steps ≤ factor * (joinGroups reals).steps := by
  induction h with
  | nil =>
    exact ⟨rfl, Nat.le_mul_of_pos_left _ (by omega)⟩
  | @cons w r ws rs hs _ ih =>
    have hCost : 4 * r.out.length + 8 ≤ factor * (4 * r.out.length + 8) :=
      Nat.le_mul_of_pos_left _ (by omega)
    simp only [joinGroups, hs.1, ih.1, Nat.mul_add]
    exact ⟨trivial, by rw [Nat.mul_add] at hCost; omega⟩

private theorem ofFn_related {A B : Type*} {R : A → B → Prop} {k : ℕ}
    (f : Fin k → A) (g : Fin k → B) (h : ∀ i, R (f i) (g i)) :
    List.Forall₂ R (List.ofFn f) (List.ofFn g) := by
  induction k with
  | zero => exact .nil
  | succ k ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    exact .cons (h 0) (ih (f ∘ Fin.succ) (g ∘ Fin.succ) fun i => h i.succ)

theorem runForwardWord_refines (h : TerrainRealizes T d rev p id)
    (run : ℕ → ℕ → List (Job V) → Counted (Option (List V)))
    (atSlot : ℕ → Option V) (base height : ℕ)
    (dir : RayPreprocess.Directory T (RayLayout.padded atSlot base height)) (factor : ℕ)
    (hf : 1000000 ≤ factor)
    (hRun : ∀ dep k (he : dep + k = height) jobs,
      let real := runCutBatch atSlot dep k base (he.symm ▸ dir) jobs
      (run dep k jobs).out = real.out ∧ (run dep k jobs).steps ≤ factor * real.steps)
    (pos : V → ℕ) (left right : List V) (inRight : V → Bool) :
    (runForwardWord d rev p id run height pos left right inRight).out =
      (runForward atSlot base height dir pos left right inRight).out ∧
    (runForwardWord d rev p id run height pos left right inRight).steps ≤
      factor * ((runForward atSlot base height dir pos left right inRight).steps + right.length) := by
  let wp := planListsWord d rev p id left right inRight
  let rp := planLists T left right inRight
  have hp : wp.out = rp.out := planListsWord_refines h left right inRight
  let g := groupJobs height pos (rp.out.filterMap activeJob)
  let wb := fun i : Fin (2 * 2 ^ height) => runGroupWord run height (g.out.getD i.val [])
  let rb := fun i : Fin (2 * 2 ^ height) => runGroup atSlot base height dir (g.out.getD i.val [])
  have hEach (i : Fin (2 * 2 ^ height)) :
      (wb i).out = (rb i).out ∧ (wb i).steps ≤ factor * (rb i).steps :=
    runGroupWord_refines run atSlot base height dir factor (by omega) hRun _
  have hBatches := joinGroups_refines factor (by omega : 1 ≤ factor)
    (ofFn_related wb rb hEach)
  have hPlan := planListsWord_steps d rev p id left right inRight
  change wp.steps ≤ _ at hPlan
  have hpB : wp.steps ≤ factor * (5 * left.length + 3 * right.length + 6) := by
    apply hPlan.trans
    apply le_trans ?_ (Nat.mul_le_mul_right _ hf)
    omega
  have hOther : (table height).steps + g.steps ≤ factor * ((table height).steps + g.steps) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hRight : 3 * right.length ≤ rp.steps + right.length := by
    simp only [rp, planLists]
    omega
  have hScaled := Nat.mul_le_mul_left factor hRight
  simp only [runForwardWord, runForward, ← show wp = planListsWord d rev p id left right inRight from rfl, hp]
  change (rp.out.filterMap firstRecord ++ (joinGroups (List.ofFn wb)).out) =
    (rp.out.filterMap firstRecord ++ (joinGroups (List.ofFn rb)).out) ∧
    wp.steps + (table height).steps + g.steps + (joinGroups (List.ofFn wb)).steps + 24 * left.length + 12 ≤
      factor * ((rp.steps + (table height).steps + g.steps + (joinGroups (List.ofFn rb)).steps +
        24 * left.length + 12) + right.length)
  refine ⟨by rw [hBatches.1], ?_⟩
  have hMargin : 24 * left.length + 12 ≤ factor * (19 * left.length + 6) :=
    (show 24 * left.length + 12 ≤ 2 * (19 * left.length + 6) by omega).trans
      (Nat.mul_le_mul_right _ (by omega))
  have hBatchCost := hBatches.2
  ring_nf at hpB hOther hScaled hMargin hBatchCost ⊢
  omega

end ConvexLean.EmptySparseWords
