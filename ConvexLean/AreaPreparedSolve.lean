import ConvexLean.AreaPreparedPlan
import ConvexLean.RayTerrainSized
import ConvexLean.EmptyDenseMeasured
import ConvexLean.TerrainSparse

/-! Prepare each actual ranked terrain once and evaluate its recorded
area cuts in left/cut/right traversal order. -/

noncomputable section

namespace ConvexLean.AreaRecurrence

open Cost (Counted)
open AreaBuckets (SupportBatch)
open Projection (GeneralPosition prepareSizedRayTerrain)
open CutSchedule.TerrainSparse
open EmptyDagSolve (WeightedCandidate)

variable {n : Nat}

def solvePointAnchor (B : SupportBatch) (Q : Input n) (p : Fin n) (hGP : GeneralPosition Q)
    (size : Option Nat) : Counted (Option (Prefix (Fin n))) :=
  let ranked := prepareSizedRayTerrain Q p hGP
  if hZero : ranked.out.size = 0 then ⟨none, ranked.steps + 8⟩ else
    let first : Fin ranked.out.size := ⟨0, Nat.pos_of_ne_zero hZero⟩
    let prepared := prepare ranked.out.terrain ranked.out.capped first
    let vertex : RankMap n := fun i =>
      if hi : i < ranked.out.size then some (ranked.out.vertices ⟨i, hi⟩).val else none
    let vectors : Fin n → Point := fun v => Q.pt v - Q.pt p
    let result := solvePreparedAnchor B prepared.out.graph vertex vectors size
    ⟨result.out, ranked.steps + prepared.steps + result.steps + 12⟩

def solveRecordedTerrain (B : SupportBatch) (P : Input n) (hGP : GeneralPosition P)
    (size : Option Nat) : Counted (Option (WeightedCandidate n)) :=
  let memo := EmptyDenseSolve.memoSheared P
  let hQ : GeneralPosition memo.out.val := memo.out.property.symm ▸ (generalPosition_sheared_iff P).mpr hGP
  let result := runAnchors (fun p => solvePointAnchor B memo.out.val p hQ size) (List.finRange n)
  ⟨result.out, memo.steps + result.steps + 8⟩

theorem solveRecordedTerrain_steps (B : SupportBatch) (P : Input n) (hGP : GeneralPosition P)
    (size : Option Nat) (T : Nat)
    (hAnchor : ∀ p Q (h : Q = sheared P),
      (solvePointAnchor B Q p (h.symm ▸ (generalPosition_sheared_iff P).mpr hGP) size).steps ≤ T)
    (hLength : ∀ p Q (h : Q = sheared P) tip,
      (solvePointAnchor B Q p (h.symm ▸ (generalPosition_sheared_iff P).mpr hGP) size).out = some tip →
        tip.word.length ≤ n) :
    (solveRecordedTerrain B P hGP size).steps ≤ 64 * n * n + 16 * n + 42 + n * (T + 4 * n + 17) := by
  let memo := EmptyDenseSolve.memoSheared P
  let hQ : GeneralPosition memo.out.val := memo.out.property.symm ▸ (generalPosition_sheared_iff P).mpr hGP
  let solve := fun p => solvePointAnchor B memo.out.val p hQ size
  have hRun := solveAll_steps solve T (fun p => hAnchor p memo.out.val memo.out.property)
    (fun p tip => hLength p memo.out.val memo.out.property tip)
  change 64 * n * n + 16 * n + 32 + (runAnchors solve (List.finRange n)).steps + 8 ≤ _
  omega

end ConvexLean.AreaRecurrence
