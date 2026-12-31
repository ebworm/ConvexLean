import ConvexLean.EmptySparseMeasured

/-! Working-space accounting for the sparse empty-polygon solver in the
    counted word-RAM model. The one-anchor region uses an allocation
    envelope, which covers all temporary allocations up to the anchor's
    return. Its retained result is a vertex list. -/
noncomputable section
namespace ConvexLean.EmptySparseSpace

open Cost (Counted)
open EmptyDagSolve (AnchorDAG fromPreparer scanAnchors solveAt)

/-- The original instruction ledger and its separate allocation envelope. -/
structure SpaceRun (α : Type*) where
  run : Counted α
  words : ℕ

/-- Reserve every word allocated by a charged instruction in a single
    region. Fixed-size cells take at most 64 words in this model, and
    array initialization and copying account for the slots traversed. -/
def regionWords (instructions : ℕ) : ℕ := 64*instructions

theorem regionWords_bounds_allocations {steps : ℕ} (allocation : List ℕ)
    (hSteps : allocation.length ≤ steps) (hCell : ∀ words ∈ allocation, words ≤ 64) :
    allocation.sum ≤ regionWords steps := by
  have hSum {xs : List ℕ} (h : ∀ words ∈ xs, words ≤ 64) : xs.sum ≤ 64*xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have hx := h x List.mem_cons_self
      have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      simp only [List.sum_cons,List.length_cons,Nat.mul_succ]
      omega
  exact (hSum hCell).trans (Nat.mul_le_mul_left _ hSteps)

variable {n : ℕ} {Q : Input n}

def scan (prepare : (p : Fin n) → Counted (AnchorDAG Q p)) (base : List (Fin n)) :
    List (Fin n) → SpaceRun (List (Fin n))
  | [] => ⟨⟨base,2⟩,0⟩
  | p :: ps =>
    let rest := scan prepare base ps
    let here := fromPreparer prepare p
    let words := max rest.words (regionWords here.steps)
    match here.out with
    | none => ⟨⟨rest.run.out,rest.run.steps+here.steps+4⟩,words⟩
    | some current =>
      ⟨⟨if current.length ≤ rest.run.out.length then rest.run.out else current,
        rest.run.steps+here.steps+current.length+rest.run.out.length+6⟩,words⟩

theorem scan_run (prepare : (p : Fin n) → Counted (AnchorDAG Q p)) (base : List (Fin n)) (ps : List (Fin n)) :
    (scan prepare base ps).run = scanAnchors prepare base ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [scan,scanAnchors]
    cases (fromPreparer prepare p).out <;> simp [ih]

theorem scan_words (prepare : (p : Fin n) → Counted (AnchorDAG Q p))
    (hBudget : ∀ p, (fromPreparer prepare p).steps ≤ budget) (base : List (Fin n))
    (ps : List (Fin n)) : (scan prepare base ps).words ≤ regionWords budget := by
  induction ps with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    simp only [scan]
    cases (fromPreparer prepare p).out <;>
      exact max_le ih (Nat.mul_le_mul_left _ (hBudget p))

theorem scan_contains_region (prepare : (p : Fin n) → Counted (AnchorDAG Q p)) (base : List (Fin n))
    {p : Fin n} {ps : List (Fin n)} (h : p ∈ ps) :
    regionWords (fromPreparer prepare p).steps ≤ (scan prepare base ps).words := by
  induction ps with
  | nil => cases h
  | cons q qs ih =>
    rcases List.mem_cons.mp h with he | h
    · subst q
      simp only [scan]
      cases (fromPreparer prepare p).out <;> exact le_max_right ..
    · simp only [scan]
      cases (fromPreparer prepare q).out <;> exact (ih h).trans (le_max_left ..)

theorem current_length (hGP : Projection.GeneralPosition Q)
    (prepare : (p : Fin n) → Counted (AnchorDAG Q p)) (p : Fin n) {vs : List (Fin n)}
    (h : (fromPreparer prepare p).out = some vs) : vs.length ≤ n := by
  have hw := EmptyDagSolve.solveAt_correct (prepare p).out hGP
  change (solveAt (prepare p).out).out = some vs at h
  rw [h] at hw
  simpa [List.toFinset_card_of_nodup hw.1] using vs.toFinset.card_le_univ

theorem retained_length (hGP : Projection.GeneralPosition Q)
    (prepare : (p : Fin n) → Counted (AnchorDAG Q p)) (base order : List (Fin n))
    (hBase : base.length ≤ n) : (scan prepare base order).run.out.length ≤ n := by
  rw [scan_run]
  rcases (EmptyDagSolve.scan_anchors_spec prepare base order).produced with h | ⟨p,_,h⟩
  · exact h.symm ▸ hBase
  · exact current_length hGP prepare p h

/-- Space outside the anchor region covers original and sheared points,
    the anchor order and its call frames, and the two compared witnesses. -/
def outsideWords (n : ℕ) : ℕ := 48*n+96

theorem outside_bounds {kept current : List (Fin n)} (hKeep : kept.length ≤ n)
    (hCurrent : current.length ≤ n) : 4*n+4*n+2*(List.finRange n).length+
      16*n+2*kept.length+2*current.length+96 ≤ outsideWords n := by
  rw [List.length_finRange]
  unfold outsideWords
  omega

def solve (P : Input n) (hGP : Projection.GeneralPosition P) : SpaceRun (List (Fin n)) :=
  let memo := ShearStream.memoSheared P
  let order := List.finRange n
  let r := scan (EmptySparseMeasured.forOriginal P hGP memo.out) (order.take 2) order
  let words := outsideWords n + max (ShearStream.memoWords n) r.words
  ⟨⟨r.run.out,memo.steps+r.run.steps⟩,words⟩

theorem solve_run (P : Input n) (hGP : Projection.GeneralPosition P) :
    (solve P hGP).run = EmptySparseMeasured.solve P hGP := by
  unfold solve EmptySparseMeasured.solve EmptyDagSolve.solve
  dsimp only
  rw [scan_run]

attribute [local irreducible] EmptySparseMeasured.forOriginal

theorem solve_contains_allocation (P : Input n) (hGP : Projection.GeneralPosition P) (p : Fin n)
    (allocation : List ℕ)
    (hSteps : allocation.length ≤
      (fromPreparer (EmptySparseMeasured.forOriginal P hGP (ShearStream.memoSheared P).out) p).steps)
    (hCell : ∀ words ∈ allocation, words ≤ 64) : outsideWords n+allocation.sum ≤ (solve P hGP).words := by
  let memo := ShearStream.memoSheared P
  let prep := EmptySparseMeasured.forOriginal P hGP memo.out
  let order := List.finRange n
  change outsideWords n+allocation.sum ≤
    outsideWords n+max (ShearStream.memoWords n) (scan prep (order.take 2) order).words
  apply Nat.add_le_add_left
  exact (regionWords_bounds_allocations allocation hSteps hCell).trans
    ((scan_contains_region prep (order.take 2) (List.mem_finRange p)).trans (le_max_right ..))

theorem solve_contains_shear (P : Input n) (hGP : Projection.GeneralPosition P) :
    outsideWords n + ShearStream.memoWords n ≤ (solve P hGP).words :=
  Nat.add_le_add_left (le_max_left ..) _

theorem solve_words (P : Input n) (hGP : Projection.GeneralPosition P) :
    (solve P hGP).words ≤ 1100000000000*((n+1)*(n.log2+2)) := by
  let memo := ShearStream.memoSheared P
  let prep := EmptySparseMeasured.forOriginal P hGP memo.out
  let K := (n+1)*(n.log2+2)
  let B := 16000000000*K
  have hBudget (p : Fin n) : (fromPreparer prep p).steps ≤ B := by
    have h := EmptySparseMeasured.forOriginal_anchor_fee P hGP memo.out p
    have hT := EmptyDagSolve.solveAt_steps (prep p).out
    change (prep p).steps+30*(prep p).out.size+12*(prep p).out.dag.arcCount+2*n+19 ≤ B at h
    change (prep p).steps+(solveAt (prep p).out).steps ≤ B
    omega
  have hScan := scan_words prep hBudget ((List.finRange n).take 2) (List.finRange n)
  have hN : n+1 ≤ K := Nat.le_mul_of_pos_right _ (by omega)
  have hMax : max (ShearStream.memoWords n) (scan prep ((List.finRange n).take 2) (List.finRange n)).words ≤
      1024000000000*K := by
    apply max_le
    · unfold ShearStream.memoWords
      omega
    · have hRegion : regionWords B = 1024000000000*K := by
        unfold regionWords B
        rw [← Nat.mul_assoc]
      exact hRegion ▸ hScan
  change outsideWords n + max (ShearStream.memoWords n)
    (scan prep ((List.finRange n).take 2) (List.finRange n)).words ≤ 1100000000000*K
  unfold outsideWords
  omega

theorem solve_optimal (P : Input n) (hGP : Projection.GeneralPosition P) :
    EmptyOptimal P (solve P hGP).run.out := by
  rw [solve_run]
  exact EmptySparseMeasured.solve_optimal P hGP

theorem solve_time_space (P : Input n) (hGP : Projection.GeneralPosition P) :
    (solve P hGP).run.steps ≤ 64*n*n+16*n+32+n*(16000000000*((n+1)*(n.log2+2)))+2 ∧
      (solve P hGP).words ≤ 1100000000000*((n+1)*(n.log2+2)) := by
  refine ⟨?_,solve_words P hGP⟩
  rw [solve_run]
  exact EmptySparseMeasured.solve_steps P hGP

end ConvexLean.EmptySparseSpace
