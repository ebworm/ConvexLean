import ConvexLean.AreaOuter

/-! Combine the charged anchor setup, leaf work and cubic-log cut work
into the quadratic, fourth-power logarithmic area bound. -/

noncomputable section

namespace ConvexLean.AreaRecurrence

open Cost (Counted)
open EmptyDagSolve (MatchesScores WeightedCandidate)

variable {n : Nat} {State : Type*}

abbrev areaHeight (n : Nat) := n.log2 + 1

abbrev anchorAreaBudget (n layers : Nat) := (n + 1) * (layers + 1) * (areaHeight n + 1) ^ 4

structure ChargedAnchor (layers A : Nat) (setup : Counted (BisectionProgram State n)) where
  leafFee : Nat → Nat
  setupSteps : setup.steps ≤ A * anchorAreaBudget n layers
  leafSteps : ∀ v st, (setup.out.leaf v st).steps ≤ leafFee v
  leafTotal : AreaTraversal.leafCharge leafFee 0 (areaHeight n) ≤ A * anchorAreaBudget n layers
  cutSteps : ∀ base j st, j < areaHeight n →
    (setup.out.cut base j st).steps ≤ A * (layers + 1) * 2 ^ j * (j + 1) ^ 3
  finishSteps : ∀ st, (setup.out.finish st).steps ≤ A * anchorAreaBudget n layers

private theorem area_pad (n : Nat) : 2 ^ areaHeight n ≤ 2 * (n + 1) := by
  by_cases hz : n = 0
  · simp [hz, areaHeight]
  · have h := Nat.log2_self_le hz
    rw [show areaHeight n = n.log2 + 1 from rfl, pow_succ, Nat.mul_comm _ 2]
    exact Nat.mul_le_mul_left _ (h.trans (Nat.le_succ _))

theorem runAnchor_paper_steps (layers A : Nat) (setup : Counted (BisectionProgram State n))
    (charged : ChargedAnchor layers A setup) :
    (runAnchor (areaHeight n) setup).steps ≤ (5 * A + 32) * anchorAreaBudget n layers := by
  let h := areaHeight n
  let K := h + 1
  let C := A * (layers + 1) * K ^ 3
  let U := anchorAreaBudget n layers
  have hCut (base j : Nat) (st : State) (hj : j < h) :
      (setup.out.cut base j st).steps ≤ C * 2 ^ j := calc
    _ ≤ A * (layers + 1) * 2 ^ j * (j + 1) ^ 3 := charged.cutSteps base j st hj
    _ ≤ A * (layers + 1) * 2 ^ j * K ^ 3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hj.le) 3)
    _ = _ := by unfold C; ring
  have hTree := AreaTraversal.run_steps_leafCharge setup.out.leaf setup.out.cut 0 h setup.out.initial
    charged.leafFee C charged.leafSteps hCut
  have hK : 0 < K := Nat.succ_pos _
  have hPow : h * K ^ 3 ≤ K ^ 4 := by
    rw [show K ^ 4 = K * K ^ 3 by ring]
    exact Nat.mul_le_mul_right _ (Nat.le_succ h)
  have hKle : K ≤ K ^ 4 := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos hK)
  have hSlack : h ≤ (layers + 1) * K ^ 4 := (Nat.le_succ h).trans
    (hKle.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos layers)))
  have hCrossTotal : 2 ^ h * h * (C + 12) ≤ (2 * A + 24) * U := calc
    _ = 2 ^ h * (A * (layers + 1) * (h * K ^ 3) + 12 * h) := by unfold C; ring
    _ ≤ (2 * (n + 1)) * (A * (layers + 1) * K ^ 4 + 12 * ((layers + 1) * K ^ 4)) :=
      Nat.mul_le_mul (area_pad n) (Nat.add_le_add (Nat.mul_le_mul_left _ hPow) (Nat.mul_le_mul_left _ hSlack))
    _ = _ := by unfold U anchorAreaBudget K h; ring
  let tree := AreaTraversal.run setup.out.leaf setup.out.cut 0 h setup.out.initial
  have hTree' : tree.steps ≤ A * U + (2 * A + 24) * U := hTree.trans (Nat.add_le_add charged.leafTotal hCrossTotal)
  have hFinish : (setup.out.finish tree.out).steps ≤ A * U := charged.finishSteps tree.out
  have hSetup : setup.steps ≤ A * U := charged.setupSteps
  have hU : 0 < U := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.pow_pos hK)
  change setup.steps + tree.steps + (setup.out.finish tree.out).steps + 8 ≤ (5 * A + 32) * U
  simp only [Nat.add_mul, Nat.mul_assoc] at hTree' hSetup hFinish ⊢
  omega

def solveFromPlans (plans : Fin n → Counted (BisectionProgram State n)) : Counted (Option (WeightedCandidate n)) :=
  runAnchors (fun p => runAnchor (areaHeight n) (plans p)) (List.finRange n)

theorem solveFromPlans_correct (P : Input n) (hGP : Projection.GeneralPosition P) (size : Option Nat)
    (plans : Fin n → Counted (BisectionProgram State n))
    (hPlan : ∀ p, MatchesScores ((runAnchor (areaHeight n) (plans p)).out.map fun z => (p :: z.word, z.score))
      (AreaExhaustive.Represented P (sheared P) size [p])) :
    AreaExhaustive.GeometricBest P size (solveFromPlans plans).out :=
  solveAll_correct P hGP size _ hPlan

theorem solveFromPlans_steps (layers A : Nat) (plans : Fin n → Counted (BisectionProgram State n))
    (hCharge : ∀ p, ChargedAnchor layers A (plans p))
    (hLen : ∀ p tip, (runAnchor (areaHeight n) (plans p)).out = some tip → tip.word.length ≤ n) :
    (solveFromPlans plans).steps ≤ (5 * A + 55) * (n + 1) ^ 2 * (layers + 1) * (n.log2 + 2) ^ 4 := by
  let U := anchorAreaBudget n layers
  have hSpan := solveAll_steps (fun p => runAnchor (areaHeight n) (plans p)) ((5 * A + 32) * U)
    (fun p => runAnchor_paper_steps layers A (plans p) (hCharge p)) hLen
  have hAreaPower : 0 < (areaHeight n + 1) ^ 4 := Nat.pow_pos (Nat.succ_pos _)
  have hN : n + 1 ≤ U :=
    (Nat.le_mul_of_pos_right (n + 1) (Nat.succ_pos layers)).trans (Nat.le_mul_of_pos_right _ hAreaPower)
  have hLocal : (5 * A + 32) * U + 4 * n + 17 ≤ (5 * A + 53) * U := by
    simp only [Nat.add_mul]; omega
  have hU : 0 < U := (Nat.succ_pos n).trans_le hN
  have hSlack : 2 ≤ 2 * ((n + 1) * U) := by
    exact Nat.mul_le_mul_left 2 (Nat.mul_pos (Nat.succ_pos n) hU)
  calc
    _ ≤ n * ((5 * A + 32) * U + 4 * n + 17) + 2 := hSpan
    _ ≤ (n + 1) * ((5 * A + 53) * U) + 2 * ((n + 1) * U) :=
      Nat.add_le_add (Nat.mul_le_mul (Nat.le_succ _) hLocal) hSlack
    _ = _ := by unfold U anchorAreaBudget areaHeight; ring

end ConvexLean.AreaRecurrence
