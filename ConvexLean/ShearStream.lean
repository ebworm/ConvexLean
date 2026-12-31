import ConvexLean.EmptyDenseMeasured

/-! Compute the shear extrema by reusing a single index list. No pair list
    or row of differences is allocated by either fold. -/
noncomputable section
namespace ConvexLean.ShearStream

open Cost (Counted)

private def foldPairs {n : ℕ} {S : Type*} (P : Input n) (indices : List (Fin n))
    (step : S → Point → Point → S) (init : S) : S :=
  indices.foldl (fun acc i => indices.foldl (fun state j => step state (P.pt i) (P.pt j)) acc) init

private theorem foldPairs_eq {n : ℕ} {S X : Type*} (P : Input n) (f : Point → Point → X)
    (step : S → X → S) (init : S) :
    foldPairs P (List.finRange n) (fun s a b => step s (f a b)) init =
      ((List.finRange n).flatMap fun i => (List.finRange n).map fun j => f (P.pt i) (P.pt j)).foldl step init := by
  simp only [foldPairs,List.foldl_flatMap,List.foldl_map]

private theorem foldr_commute {S X : Type*} (f : X → S → S)
    (h : ∀ a b s, f a (f b s) = f b (f a s)) (xs : List X) (x : X) (s : S) :
    xs.foldr f (f x s) = f x (xs.foldr f s) := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [List.foldr_cons,ih,h a x]

private theorem foldl_foldr {S X : Type*} (f : X → S → S)
    (h : ∀ a b s, f a (f b s) = f b (f a s)) (xs : List X) (s : S) :
    xs.foldl (fun acc x => f x acc) s = xs.foldr f s := by
  induction xs generalizing s with
  | nil => rfl
  | cons a as ih =>
    simp only [List.foldl_cons,List.foldr_cons,ih]
    exact foldr_commute f h as a s

private def minStep (x : ℝ) (prev : Option ℝ) : Option ℝ :=
  if 0 < x then some (prev.elim x (min x)) else prev

private theorem minStep_comm (a b : ℝ) (prev : Option ℝ) :
    minStep a (minStep b prev) = minStep b (minStep a prev) := by
  by_cases ha : 0 < a <;> by_cases hb : 0 < b <;> cases prev <;>
    simp [minStep,ha,hb,min_comm,min_left_comm]

private theorem minPositive_foldr (xs : List ℝ) : minPositive xs = xs.foldr minStep none := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [minPositive,List.foldr_cons,minStep,ih]

private theorem maxNonneg_foldr (xs : List ℝ) : maxNonneg xs = xs.foldr max 0 := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [maxNonneg,List.foldr_cons,ih]

def extrema {n : ℕ} (P : Input n) : ℝ × ℝ :=
  let indices := List.finRange n
  let gap := foldPairs P indices (fun s a b => minStep (b.1-a.1) s) none
  let spread := foldPairs P indices (fun s a b => max (a.2-b.2) s) 0
  (gap.getD 1,spread)

theorem extrema_eq {n : ℕ} (P : Input n) : extrema P = (horizontalGap P,verticalSpread P) := by
  let dx := fun a b : Point => b.1-a.1
  let dy := fun a b : Point => a.2-b.2
  have hGap : foldPairs P (List.finRange n) (fun s a b => minStep (dx a b) s) none =
      minPositive (pairValues P dx) :=
    (foldPairs_eq P dx (fun s x => minStep x s) none).trans
      ((foldl_foldr minStep minStep_comm (pairValues P dx) none).trans (minPositive_foldr _).symm)
  have hSpread : foldPairs P (List.finRange n) (fun s a b => max (dy a b) s) (0 : ℝ) =
      maxNonneg (pairValues P dy) :=
    (foldPairs_eq P dy (fun s x => max x s) 0).trans
      ((foldl_foldr max max_left_comm (pairValues P dy) 0).trans (maxNonneg_foldr _).symm)
  exact congrArg₂ (fun gap spread => (gap.getD 1,spread)) hGap hSpread

def coefficient {n : ℕ} (P : Input n) : ℝ :=
  let e := extrema P
  e.1 / (2 * (1 + e.2))

theorem coefficient_eq {n : ℕ} (P : Input n) : coefficient P = shearCoefficient P := by
  simp [coefficient,extrema_eq,shearCoefficient]

private theorem input_eq {n : ℕ} {P Q : Input n} (h : P.pt = Q.pt) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

def memoPointTable {n : ℕ} (P : Input n) : Array Point :=
  let c := coefficient P
  Array.ofFn fun i : Fin n => shear c (P.pt i)

theorem memoPointTable_size {n : ℕ} (P : Input n) : (memoPointTable P).size = n := by
  simp [memoPointTable]

def memoSheared {n : ℕ} (P : Input n) : Counted {Q : Input n // Q = sheared P} :=
  let pts := memoPointTable P
  have hSize : pts.size = n := memoPointTable_size P
  let pt := fun i : Fin n => pts[i.val]'(hSize.symm ▸ i.isLt)
  have he : pt = (sheared P).pt := funext fun i => by simp [pt,pts,memoPointTable,coefficient_eq,sheared]
  let Q : Input n := ⟨pt,he.symm ▸ (sheared P).distinct⟩
  ⟨⟨Q,input_eq he⟩,64*n*n+16*n+32⟩

theorem memo_steps {n : ℕ} (P : Input n) : (memoSheared P).steps = 64*n*n+16*n+32 := rfl

private theorem counted_eq {α : Type*} {a b : Counted α} (hOut : a.out = b.out) (hSteps : a.steps = b.steps) :
    a = b := by
  cases a
  cases b
  simp_all

theorem memo_eq {n : ℕ} (P : Input n) : memoSheared P = EmptyDenseSolve.memoSheared P := by
  have hOut : (memoSheared P).out = (EmptyDenseSolve.memoSheared P).out := Subtype.ext
    ((memoSheared P).out.property.trans (EmptyDenseSolve.memoSheared P).out.property.symm)
  exact counted_eq hOut rfl

/-- One shared index list, the output coordinates, a linear allowance for
    constructing those two containers, and the scalar fold registers. -/
def memoWords (n : ℕ) : ℕ := 16*n+64

theorem memo_table_words {n : ℕ} (P : Input n) :
    2*(List.finRange n).length+4*(memoPointTable P).size+10*n+64 = memoWords n := by
  rw [List.length_finRange,memoPointTable_size]
  unfold memoWords
  omega

end ConvexLean.ShearStream
