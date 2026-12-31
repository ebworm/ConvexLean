import ConvexLean.StartPass

/-! Start selection through the last prescribed power of two. The same
    offset in the reference optimum is used at all scales. -/
noncomputable section
namespace ConvexLean.StartWindows

open Cost (Counted)

variable {n : Nat}

def scale (k : Nat) : Nat := 4 * 2 ^ k

theorem scale_succ (k : Nat) : scale (k + 1) = 2 * scale k := by
  unfold scale
  rw [Nat.pow_succ]
  ring

theorem scale_ge_four (k : Nat) : 4 ≤ scale k := by
  induction k with
  | zero => decide
  | succ k ih => rw [scale_succ]; omega

theorem scale_mono : Monotone scale := by
  intro i j hij
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hij)

def scaleWidth (d k : Nat) : Nat := 64 * d * scale k

theorem scaleWidth_pos {d : Nat} (hd : 0 < d) (k : Nat) : 0 < scaleWidth d k :=
  Nat.mul_pos (Nat.mul_pos (by decide) hd) (by have h := scale_ge_four k; omega)

def iteratePasses (P : Input n) (select : WindowSelector n) (d : Nat) (hd : 0 < d)
    (initial : List (Mark n)) : Nat → Counted (List (Mark n))
  | 0 => startPass P select (scaleWidth d 0) (scale 0) (scaleWidth_pos hd 0) initial
  | k + 1 =>
    let previous := iteratePasses P select d hd initial k
    let next := startPass P select (scaleWidth d (k + 1)) (scale (k + 1)) (scaleWidth_pos hd _) previous.out
    ⟨next.out, previous.steps + next.steps + 12⟩

def selectStarts (P : Input n) (select : WindowSelector n) (sorted : Array ℝ) (d last : Nat) (hd : 0 < d) :
    Counted (List (Mark n)) :=
  let initial := initialMarks P sorted (scaleWidth d 0)
  let selected := iteratePasses P select d hd initial.out last
  ⟨selected.out, initial.steps + selected.steps + 12⟩

def stageInput (P : Input n) (select : WindowSelector n) (d : Nat) (hd : 0 < d)
    (initial : List (Mark n)) : Nat → List (Mark n)
  | 0 => initial
  | k + 1 => (iteratePasses P select d hd initial k).out

theorem stageInput_out (P : Input n) (select : WindowSelector n) (d : Nat) (hd : 0 < d)
    (initial : List (Mark n)) (k : Nat) :
    (stageInput P select d hd initial (k + 1)) =
      (startPass P select (scaleWidth d k) (scale k) (scaleWidth_pos hd k)
        (stageInput P select d hd initial k)).out := by
  cases k <;> rfl

theorem selectStarts_nodup (P : Input n) (select : WindowSelector n) (sorted : Array ℝ)
    (d last : Nat) (hd : 0 < d) : (selectStarts P select sorted d last hd).out.Nodup := by
  let initial := (initialMarks P sorted (scaleWidth d 0)).out
  change (stageInput P select d hd initial (last + 1)).Nodup
  rw [stageInput_out]
  exact startPass_nodup ..

theorem iteratePasses_steps (P : Input n) (select : WindowSelector n) (d : Nat) (hd : 0 < d)
    (initial : List (Mark n)) (last : Nat) :
    (iteratePasses P select d hd initial last).steps =
      ((List.range (last + 1)).map fun k =>
        (startPass P select (scaleWidth d k) (scale k) (scaleWidth_pos hd k)
          (stageInput P select d hd initial k)).steps).sum + 12 * last := by
  induction last with
  | zero => simp [stageInput, iteratePasses]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [iteratePasses]
    change (iteratePasses P select d hd initial k).steps +
      (startPass P select (scaleWidth d (k + 1)) (scale (k + 1)) (scaleWidth_pos hd _)
        (stageInput P select d hd initial (k + 1))).steps + 12 = _
    rw [ih]
    omega

theorem sum_map_le {f g : Nat → Nat} (xs : List Nat) (h : ∀ i ∈ xs, f i ≤ g i) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simpa only [List.map_cons, List.sum_cons] using
      Nat.add_le_add (h a List.mem_cons_self) (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))

/-- Sum measured per-window budgets and the measured outer passes. `cap`
    concerns output size after one selector call; its window multiplier uses
    the number of distinct blocks actually possible among the ranks. -/
theorem selectStarts_steps {P : Input n} (hx : Function.Injective fun i => (P.pt i).1)
    (select : WindowSelector n) (sorted : Array ℝ) (d last : Nat) (hd : 0 < d)
    (perMark perWindow cap : Nat → Nat)
    (hSelect : ∀ k ≤ last, let w := scaleWidth d k; let t := scale k
      let current := stageInput P select d hd (initialMarks P sorted (scaleWidth d 0)).out k
      ∀ g ∈ (blockGroups w current).out, let pool := (roundPool P w t (scaleWidth_pos hd k) g).out
      (select w t pool).steps + 12 * (select w t pool).out.length ≤ perMark k * g.length + perWindow k)
    (hCap : ∀ k ≤ last, let w := scaleWidth d k; let t := scale k
      let current := stageInput P select d hd (initialMarks P sorted (scaleWidth d 0)).out k
      ∀ g ∈ (blockGroups w current).out,
        (select w t (roundPool P w t (scaleWidth_pos hd k) g).out).out.length ≤ cap k) :
    let initial := initialMarks P sorted (scaleWidth d 0)
    let costs := (List.range (last + 1)).map fun k =>
      let w := scaleWidth d k
      let curr := (stageInput P select d hd initial.out k).length
      let blocks := n / w + 1
      sortBudget curr + (roundMarkBudget w (scale k) + perMark k) * curr +
        (perWindow k + 20) * blocks + sortBudget (cap k * blocks) + 12
    (selectStarts P select sorted d last hd).steps ≤
      ((24 * (sorted.size.log2 + 1) + 56) * scaleWidth d 0 + 28) * n + costs.sum + 12 * last + 28 := by
  let initial := initialMarks P sorted (scaleWidth d 0)
  have hInit := (initialMarks_bounds P sorted (scaleWidth d 0)).2
  unfold selectStarts
  dsimp only
  rw [iteratePasses_steps]
  have hSum := sum_map_le (List.range (last + 1)) (fun k hk =>
    startPass_steps hx select (scaleWidth d k) (scale k) (scaleWidth_pos hd k)
      (stageInput P select d hd initial.out k) (perMark k) (perWindow k) (cap k)
      (hSelect k (by simpa using hk)) (hCap k (by simpa using hk)))
  dsimp only [initial] at hSum
  omega

theorem iteratePasses_invariant {P : Input n} {select : WindowSelector n} (covers : SelectorCovers P select)
    {a b : Fin n} {upper reference : List (Fin n)} {i d last : Nat} (hd : 0 < d)
    (hx : Function.Injective fun j => (P.pt j).1)
    (hRank : ∀ u v, (P.pt u).1 < (P.pt v).1 → u.val ≤ v.val)
    (hRef : 3 ≤ reference.length + upper.length) (hPos : 0 < i)
    (hEnd : i + 2 * scale last < reference.length)
    (hDense : ∀ k ≤ last, ∀ l r, reference[i - 1]? = some l →
      reference[i + 2 * scale k]? = some r → r.val ≤ l.val + scaleWidth d k)
    {initial : List (Mark n)} (inv : ScaleInvariant P a b upper reference i (scale 0) initial) :
    ∀ k ≤ last, ScaleInvariant P a b upper reference i (scale (k + 1)) (iteratePasses P select d hd initial k).out := by
  intro k hk
  induction k with
  | zero =>
    rw [scale_succ]
    exact advance_invariant hx hRank hRef hPos (by decide) (scaleWidth_pos hd 0)
      (by have h := scale_mono hk; omega) (hDense 0 hk) inv
      (startPass_covers covers (scaleWidth d 0) (scale 0) (scale_ge_four 0) (scaleWidth_pos hd 0) initial)
  | succ j ih =>
    rw [scale_succ]
    have hT := scale_ge_four (j + 1)
    have hW := scaleWidth_pos hd (j + 1)
    have hCurrent := ih (by omega)
    exact advance_invariant hx hRank hRef hPos (by omega) hW
      (by have h := scale_mono hk; omega) (hDense _ hk) hCurrent
      (startPass_covers covers (scaleWidth d (j + 1)) (scale (j + 1)) hT hW
        (iteratePasses P select d hd initial j).out)

/-- For the run whose increasing arc is long enough, the chosen marks hit
    an optimum with the same two chain lengths. The input is already indexed
    in horizontal order and the supplied slopes are the global slope set. -/
theorem selectStarts_hits {P : Input n} {select : WindowSelector n} (covers : SelectorCovers P select)
    {a b : Fin n} {lower upper : List (Fin n)} (S : Finset ℝ) {d U last : Nat}
    (hd : 0 < d) (hU : 32 ≤ U) (hBudget : n ≤ d * U) (hLast : scale last ≤ U / 8)
    (hx : Function.Injective fun j => (P.pt j).1)
    (hRank : ∀ u v, (P.pt u).1 < (P.pt v).1 → u.val < v.val)
    (hSlopes : ∀ e : ChainReplacement.Edge n, Directions.Rightward P e → Directions.edgeSlope P e ∈ S)
    (hChains : StrictChains P a b lower upper) (hOptimal : Optimal P (boundary a b lower upper))
    (hLong : U / 2 ≤ lower.length + 1) :
    ∃ lower' mark, mark ∈ (selectStarts P select (RayRank.sortedMarks S) d last hd).out ∧
      HitsInternal P mark (trail a (lower' ++ [b])) ∧ lower'.length = lower.length ∧
      StrictChains P a b lower' upper ∧ Optimal P (boundary a b lower' upper) := by
  let reference := a :: lower ++ [b]
  have hLen : reference.length = lower.length + 1 + 1 := by simp [reference]
  let ranks : Fin (lower.length + 1 + 1) → Fin n := fun j => reference[j.val]'(by rw [hLen]; exact j.isLt)
  obtain ⟨i, hPos, _, hEnd, hAt⟩ := exists_dense_offset ranks hU hLong hBudget hLast
  have hDense (k : Nat) (hk : k ≤ last) (l r : Fin n) (hl : reference[i - 1]? = some l)
      (hr : reference[i + 2 * scale k]? = some r) : r.val ≤ l.val + scaleWidth d k := by
    have hT := scale_ge_four k
    have hk' := scale_mono hk
    have hb := hAt (scale k) (by omega) hk'
    obtain ⟨hlv, hl'⟩ := List.getElem?_eq_some_iff.mp hl
    obtain ⟨hrv, hr'⟩ := List.getElem?_eq_some_iff.mp hr
    have hL : rankAt ranks (i - 1) = l.val := by
      have hlv' : i - 1 < lower.length + 1 + 1 := by omega
      simpa only [rankAt, dite_eq_left hlv', ranks] using congrArg Fin.val hl'
    have hR : rankAt ranks (i + 2 * scale k) = r.val := by
      have hrv' : i + 2 * scale k < lower.length + 1 + 1 := by omega
      simpa only [rankAt, dite_eq_left hrv', ranks] using congrArg Fin.val hr'
    rwa [hL, hR] at hb
  let initial := initialMarks P (RayRank.sortedMarks S) (scaleWidth d 0)
  have hInit : ScaleInvariant P a b upper reference i (scale 0) initial.out :=
    initial_invariant S hChains hOptimal hRank hSlopes hPos (by have h := scale_ge_four last; omega) (hDense 0 (by omega))
  have hStep := iteratePasses_invariant covers hd hx (fun u v h => (hRank u v h).le)
    (by omega : 3 ≤ reference.length + upper.length) hPos (by omega : i + 2 * scale last < reference.length)
    hDense hInit last le_rfl
  obtain ⟨lower', mark, j, hm, _, _, hHit, hStrict, hOpt, hAgree⟩ := hStep
  have hLength : lower'.length = lower.length := by
    have hSame := hAgree.1
    simp only [List.length_cons, List.length_append, List.length_nil, hLen] at hSame
    omega
  exact ⟨lower', mark, hm, ⟨j, hHit⟩, hLength, hStrict, hOpt⟩

end ConvexLean.StartWindows
