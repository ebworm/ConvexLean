import ConvexLean.QuadRayProvider
import ConvexLean.QuadOriginalSpec
import ConvexLean.EmptySparseMeasured

/-! The measured quadrilateral solver with the actual sparse polygon-size
histogram. -/

noncomputable section

namespace ConvexLean.EmptyQuadIncidence

open Cost (Counted)
open Projection (GeneralPosition)
open EmptyDagSolve (AnchorDAG countPolygonSizes)

variable {n : Nat}

attribute [local irreducible] EmptySparseMeasured.forOriginal

def solveSparseQuadCounts (P : Input n) (hGP : GeneralPosition P) : Counted (Nat × Nat) :=
  solveRayQuadCounts P hGP (EmptySparseMeasured.forOriginal P hGP)

theorem solveSparseQuadCounts_correct (P : Input n) (hGP : GeneralPosition P) :
    (solveSparseQuadCounts P hGP).out = ((geometricConvexCycles P).card, (geometricNonconvexCycles P).card) := by
  rw [geometricConvexCycles_eq, geometricNonconvexCycles_eq]
  exact solveRayQuadCounts_correct P hGP _ (EmptySparseMeasured.forOriginal_unambiguous P hGP)

private theorem histogram_steps (P : Input n) (prepare : (p : Fin n) → Counted (AnchorDAG (sheared P) p))
    (hBounds : ∀ p, (prepare p).steps ≤ 14000000210 * anchorBudget n ∧
      (prepare p).out.size ≤ 1122010 * anchorBudget n ∧
      (prepare p).out.dag.arcCount ≤ 150000000 * anchorBudget n) :
    (countPolygonSizes P prepare 3).steps ≤ (n + 1) * (19000000010 * anchorBudget n) := by
  apply quadHistogram_steps_within P prepare 19000000000
  intro p
  obtain ⟨hP, hN, hA⟩ := hBounds p
  have hNonzero : 0 < anchorBudget n := Nat.mul_pos (Nat.succ_pos n) (by omega)
  omega

theorem solveSparseQuadCounts_steps (P : Input n) (hGP : GeneralPosition P) :
    (solveSparseQuadCounts P hGP).steps ≤ 64 * n * n + 16 * n + 36 +
      19048093160 * ((n + 1) * anchorBudget n) :=
  solveRayQuadCounts_steps P hGP _ 19000000010
    (fun memo => histogram_steps P _ (EmptySparseMeasured.forOriginal_bounds P hGP memo))

end ConvexLean.EmptyQuadIncidence
