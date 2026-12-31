import ConvexLean.EmptySparseInteger

/-! Word widths for the integer maximum empty convex subset algorithm.
The same envelope covers all operand families, graph sizes, allocation
addresses and operation counters of the counted run. -/

namespace ConvexLean.EmptySparseWords

open GeometricWordSize Projection

variable {n : ℕ}

/-- One more than the binary logarithm of n+1, so the input and endpoint
counters fit even at small or dyadic values of n. -/
def integerIndexBits (n : ℕ) : ℕ := (n+1).log2+1

def integerWordExponent (n degree : ℕ) : ℕ := wordExponent (integerIndexBits n) degree

private theorem indexBits_enough (n : ℕ) : n ≤ 2^(integerIndexBits n) :=
  (Nat.le_succ n).trans Nat.lt_log2_self.le

private theorem cubic_scale (n : ℕ) :
    let N := n+1
    let K := (n+1)*(n.log2+2)
    n ≤ N^3 ∧ n*n ≤ N^3 ∧ 1 ≤ N^3 ∧ K ≤ 2*N^3 ∧ n*K ≤ 2*N^3 := by
  let N := n+1
  let K := (n+1)*(n.log2+2)
  have hN : 0 < N := Nat.succ_pos n
  have hSquare : N^2 ≤ N^3 := by
    rw [pow_succ _ 2]
    exact Nat.le_mul_of_pos_right _ hN
  have hLin : N ≤ N^3 := by
    have h := Nat.le_mul_of_pos_right N hN
    change N ≤ N*N at h
    rw [← pow_two] at h
    exact h.trans hSquare
  have hK : K ≤ 2*(N^2) := by
    have hLog : n.log2+2 ≤ 2*N := by
      have := Nat.log2_le_self (n := n)
      dsimp [N]
      omega
    calc
      _ ≤ N*(2*N) := Nat.mul_le_mul_left N hLog
      _ = _ := by ring
  have hNN : n*n ≤ N^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (Nat.le_succ n) (Nat.le_succ n)
  refine ⟨(Nat.le_succ n).trans hLin, hNN.trans hSquare, hN.trans_le hLin,
    hK.trans (Nat.mul_le_mul_left _ hSquare), ?_⟩
  calc
    _ ≤ N*(2*N^2) := Nat.mul_le_mul (Nat.le_succ n) hK
    _ = _ := by ring

private theorem counters_fit (n degree value : ℕ) (h : value ≤ 2^43*(n+1)^3) :
    value < 2^(integerWordExponent n degree) := by
  have hBound := Cost.cubic_word_bound n (2^43) value h
  rw [Nat.log2_two_pow] at hBound
  change value < 2^(44+integerIndexBits n*3) at hBound
  have hExp : 44+integerIndexBits n*3 ≤ integerWordExponent n degree := by
    unfold integerWordExponent wordExponent
    exact (by omega : 44+integerIndexBits n*3 ≤ 3*integerIndexBits n+45).trans (le_max_right ..)
  exact hBound.trans_le (Nat.pow_le_pow_right (by decide) hExp)

/-- The extra two bits cover signs and possible equalities at the magnitude
bound. For a fixed coordinate degree this is logarithmic in n. -/
theorem integerWordExponent_log (n degree : ℕ) :
    integerWordExponent n degree + 2 ≤
      (131072*degree+262191)*(integerIndexBits n+1) := by
  let bits := integerIndexBits n
  let g := 2*((bits*degree+2)*2^16)
  let c := 3*bits+45
  let limit := (131072*degree+262191)*(bits+1)
  have hGeom : g+2 ≤ limit := by
    rw [show g+2 = 131072*degree*bits+262146 by dsimp [g]; ring]
    rw [show limit = 131072*degree*bits + (131072*degree+262191*bits+262191) by dsimp [limit]; ring]
    omega
  have hCounter : c+2 ≤ limit := by
    have hSmall : 262191*(bits+1) ≤ limit := Nat.mul_le_mul_right _ (by omega)
    dsimp [c]
    simp only [Nat.mul_add] at hSmall
    omega
  change max g c + 2 ≤ limit
  rcases le_total g c with h | h
  · rw [max_eq_right h]
    exact hCounter
  · rw [max_eq_left h]
    exact hGeom

theorem runInteger_word_counters (P : Input n) (hGP : GeneralPosition P)
    (x y : Fin n → ℤ) (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2)
    (degree : ℕ) :
    let w := integerWordExponent n degree
    (runInteger P hGP x y hxy).steps < 2^w ∧ integerSpace n < 2^w ∧
    ∀ p,
      let A := prepareIntegerAnchor P hGP (integerCoordinatesRun x y).out
        (integerCoordinates_realizes P x y hxy) p
      A.steps < 2^w ∧ A.out.size < 2^w ∧ A.out.dag.arcCount < 2^w := by
  let N := n+1
  let K := (n+1)*(n.log2+2)
  obtain ⟨hN, hNN, hOne, hK, hNK⟩ := cubic_scale n
  change K ≤ 2*N^3 at hK
  change n*K ≤ 2*N^3 at hNK
  have hR := (runInteger_verified P hGP x y hxy).2.2
  have hRWork := integerSpace_steps n
  have hCutRate : n*(50000000000*K) ≤ 100000000000*N^3 := calc
    _ = 50000000000*(n*K) := by ring
    _ ≤ 50000000000*(2*N^3) := Nat.mul_le_mul_left _ hNK
    _ = _ := by ring
  have hRBound : (runInteger P hGP x y hxy).steps ≤ 2^43*N^3 := by
    change (runInteger P hGP x y hxy).steps ≤ 64 * n * n + 16 * n + 32 + n * (50000000000*K) + 2 at hR
    rw [Nat.mul_assoc 64 n n] at hR
    change n ≤ N^3 at hN
    change n*n ≤ N^3 at hNN
    change 1 ≤ N^3 at hOne
    norm_num only [Nat.reducePow]
    omega
  have hWBound : integerSpace n ≤ 2^43*N^3 := by
    change integerSpace n ≤ 3300000000000*K at hRWork
    have hMul := Nat.mul_le_mul_left 3300000000000 hK
    norm_num only [Nat.reducePow]
    omega
  refine ⟨counters_fit _ _ _ hRBound, counters_fit _ _ _ hWBound, ?_⟩
  intro p A
  have hFee := (prepareIntegerAnchor_verified P hGP (integerCoordinatesRun x y).out
    (integerCoordinates_realizes P x y hxy) p).2
  change A.steps+30*A.out.size+12*A.out.dag.arcCount+2*n+19 ≤ 50000000000*K at hFee
  have hMul := Nat.mul_le_mul_left 50000000000 hK
  have hFinite : A.steps ≤ 2^43*N^3 ∧ A.out.size ≤ 2^43*N^3 ∧
      A.out.dag.arcCount ≤ 2^43*N^3 := by
    norm_num only [Nat.reducePow]
    omega
  exact ⟨counters_fit _ _ _ hFinite.1, counters_fit _ _ _ hFinite.2.1, counters_fit _ _ _ hFinite.2.2⟩

/-- The arithmetic operands and the actual integer solver's address ranges
and counters fit a common word width. The non-strict arithmetic bounds use
the sign and endpoint allowance of integerWordExponent_log. -/
theorem runInteger_word_envelope (P : Input n) (hGP : GeneralPosition P)
    (x y : Fin n → ℤ) (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2)
    (degree : ℕ) (hn : 0 < n)
    (hx : ∀ i, |x i| ≤ (n : ℤ)^degree) (hy : ∀ i, |y i| ≤ (n : ℤ)^degree) :
    let w := integerWordExponent n degree
    let d := (integerCoordinatesRun x y).out
    EmptyOptimal P (runInteger P hGP x y hxy).out ∧
      (runInteger P hGP x y hxy).steps < 2^w ∧ integerSpace n < 2^w ∧
      ∀ l r : Operand n,
        let a := l.formula.eval d.fraction
        let b := r.formula.eval d.fraction
        a.Fits (2^w) ∧ b.Fits (2^w) ∧ |a.num*b.den| ≤ 2^w ∧ |b.num*a.den| ≤ 2^w ∧
        (compareRun d l r).steps ≤ 1179640 ∧ (compareLERun d l r).steps ≤ 1179641 := by
  obtain ⟨hSteps, hSpace, _⟩ := runInteger_word_counters P hGP x y hxy degree
  refine ⟨(runInteger_verified P hGP x y hxy).1, hSteps, hSpace, ?_⟩
  intro l r
  obtain ⟨hLeft, hRight, hProductLeft, hProductRight, hCompare⟩ :=
    (word_envelope P hGP x y degree (integerIndexBits n) hn (indexBits_enough n) hxy hx hy).2 l r
  exact ⟨hLeft,hRight,hProductLeft,hProductRight,hCompare,compareLERun_steps _ l r⟩

end ConvexLean.EmptySparseWords
