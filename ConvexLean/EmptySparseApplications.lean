import ConvexLean.EmptySparseApplicationsCore
import ConvexLean.EmptySparseMeasured

/-! Exact counting, signed-weight optimization, size histograms and vertex
incidences using the measured sparse anchor DAGs. -/

noncomputable section

namespace ConvexLean.EmptySparseMeasured

open Projection (GeneralPosition)
open EmptyDagSolve (actualPolygons totalWeight)
open EmptySparseApplicationsCore (budget)
open scoped BigOperators Classical

variable {n : Nat}

private def applicationProvider (P : Input n) (hGP : GeneralPosition P) :
    EmptySparseApplicationsCore.Provider P where
  prepare := forOriginal P hGP
  unambiguous := forOriginal_unambiguous P hGP
  bounds := forOriginal_bounds P hGP

abbrev count (P : Input n) (hGP : GeneralPosition P) :=
  EmptySparseApplicationsCore.count P (applicationProvider P hGP)

theorem count_correct (P : Input n) (hGP : GeneralPosition P) : (count P hGP).out = (actualPolygons P).card :=
  EmptySparseApplicationsCore.count_correct P hGP (applicationProvider P hGP)

theorem count_steps (P : Input n) (hGP : GeneralPosition P) :
    (count P hGP).steps ≤ 64 * n * n + 16 * n + 38 + n * (15300000000 * budget n) :=
  EmptySparseApplicationsCore.count_steps P (applicationProvider P hGP)

abbrev histogram (P : Input n) (hGP : GeneralPosition P) (cap : Nat) :=
  EmptySparseApplicationsCore.histogram P (applicationProvider P hGP) cap

theorem histogram_correct (P : Input n) (hGP : GeneralPosition P) (cap : Nat) (k : Fin (cap + 1)) :
    (histogram P hGP cap).out[k.val]'k.isLt = ((actualPolygons P).filter fun s => s.card = k.val + 1).card :=
  EmptySparseApplicationsCore.histogram_correct P hGP (applicationProvider P hGP) cap k

theorem histogram_steps (P : Input n) (hGP : GeneralPosition P) (cap : Nat) :
    (histogram P hGP cap).steps ≤ 64 * n * n + 16 * n + 38 + 2 * (cap + 1) +
      n * ((cap + 1) * (15400000000 * budget n)) :=
  EmptySparseApplicationsCore.histogram_steps P (applicationProvider P hGP) cap

abbrev optimizeWeight (P : Input n) (hGP : GeneralPosition P) (weight : Fin n → ℝ) :=
  EmptySparseApplicationsCore.optimizeWeight P (applicationProvider P hGP) weight

theorem optimizeWeight_correct (P : Input n) (hGP : GeneralPosition P) (weight : Fin n → ℝ) :
    match (optimizeWeight P hGP weight).out with
    | none => ¬ ∃ s : Finset (Fin n), 3 ≤ s.card ∧ InEmptyConvexPosition P s
    | some (vs, score) =>
      vs.Nodup ∧ CCW P vs ∧ 3 ≤ vs.length ∧ InEmptyConvexPosition P vs.toFinset ∧
      score = totalWeight weight vs ∧
      ∀ s : Finset (Fin n), 3 ≤ s.card → InEmptyConvexPosition P s → (∑ v ∈ s, weight v) ≤ score :=
  EmptySparseApplicationsCore.optimizeWeight_correct P hGP (applicationProvider P hGP) weight

theorem optimizeWeight_steps (P : Input n) (hGP : GeneralPosition P) (weight : Fin n → ℝ) :
    (optimizeWeight P hGP weight).steps ≤ 64 * n * n + 16 * n + 38 + n * (16000000000 * budget n) :=
  EmptySparseApplicationsCore.optimizeWeight_steps P (applicationProvider P hGP) weight

abbrev incidences (P : Input n) (hGP : GeneralPosition P) :=
  EmptySparseApplicationsCore.incidences P (applicationProvider P hGP)

theorem incidences_correct (P : Input n) (hGP : GeneralPosition P) (q : Fin n) :
    (incidences P hGP).out.get q = ((actualPolygons P).filter fun s => q ∈ s).card :=
  EmptySparseApplicationsCore.incidences_correct P hGP (applicationProvider P hGP) q

theorem incidences_steps (P : Input n) (hGP : GeneralPosition P) :
    (incidences P hGP).steps ≤ 64 * n * n + 20 * n + 40 + n * (19000000000 * budget n) :=
  EmptySparseApplicationsCore.incidences_steps P (applicationProvider P hGP)

theorem count_le_pow (P : Input n) (hGP : GeneralPosition P) : (count P hGP).out ≤ 2 ^ n :=
  EmptySparseApplicationsCore.count_le_pow P hGP (applicationProvider P hGP)

theorem histogram_le_pow (P : Input n) (hGP : GeneralPosition P) (cap : Nat) (k : Fin (cap + 1)) :
    (histogram P hGP cap).out[k.val]'k.isLt ≤ 2 ^ n :=
  EmptySparseApplicationsCore.histogram_le_pow P hGP (applicationProvider P hGP) cap k

theorem incidences_le_pow (P : Input n) (hGP : GeneralPosition P) (q : Fin n) :
    (incidences P hGP).out.get q ≤ 2 ^ n :=
  EmptySparseApplicationsCore.incidences_le_pow P hGP (applicationProvider P hGP) q

end ConvexLean.EmptySparseMeasured
