import ConvexLean.EmptySparseWordTerrainSized
import ConvexLean.EmptySparseWordHierarchy
import ConvexLean.EmptySparseWordFinish

/-! The integer-coordinate maximum empty convex subset algorithm.
The geometric stages use integer expressions and the path search uses
natural scores. Real-valued coordinates appear in the correctness model. -/

namespace ConvexLean.EmptySparseWords

open Cost (Counted)
open GeometricWordSize Projection EmptySparseWordFinish

variable {n : ℕ}

noncomputable def prepareIntegerAnchor (P : Input n) (hGP : GeneralPosition P)
    (d : Coordinates n) (hd : d.Realizes P) (p : Fin n) :
    Counted (EmptyDagSolve.AnchorDAG (sheared P) p) := by
  let terrain := prepareSizedWordTerrain P d hd p ((generalPosition_sheared_iff P).mpr hGP)
  let W := terrain.out
  have hCoords : TerrainRealizes W.data.terrain d false p W.read :=
    prepareSizedWordTerrain_realizes P d hd p ((generalPosition_sheared_iff P).mpr hGP)
  let cuts : CutRun W.data := fun _ =>
    prepareFlatWordCrossing hCoords W.data.capped (W.data.size.log2 + 1) Nat.lt_log2_self.le
  have hCuts : CutsMatch W.data cuts := fun _ =>
    (prepareFlatWordCrossing_refines hCoords W.data.capped _ Nat.lt_log2_self.le).1
  exact prepareFromTerrain W.data terrain.steps cuts hCuts

theorem prepareIntegerAnchor_verified (P : Input n) (hGP : GeneralPosition P)
    (d : Coordinates n) (hd : d.Realizes P) (p : Fin n) :
    let A := prepareIntegerAnchor P hGP d hd p
    A.out = providerOut P hGP p ∧
      A.steps + 30 * A.out.size + 12 * A.out.dag.arcCount + 2 * n + 19 ≤
        50000000000 * ((n + 1) * (n.log2 + 2)) := by
  let hQ := (generalPosition_sheared_iff P).mpr hGP
  let terrain := prepareSizedWordTerrain P d hd p hQ
  let W := terrain.out
  have hCoords : TerrainRealizes W.data.terrain d false p W.read :=
    prepareSizedWordTerrain_realizes P d hd p hQ
  let cuts : CutRun W.data := fun _ =>
    prepareFlatWordCrossing hCoords W.data.capped (W.data.size.log2 + 1) Nat.lt_log2_self.le
  have hCuts : CutsMatch W.data cuts := fun _ =>
    (prepareFlatWordCrossing_refines hCoords W.data.capped _ Nat.lt_log2_self.le).1
  let K := (n + 1) * (n.log2 + 2)
  have hTerrain := prepareSizedWordTerrain_out P d hd p hQ
  have hPrep := prepareSizedWordTerrain_steps P d hd p hQ
  have hSize : W.data.size ≤ n := by
    rw [show W.data = _ from hTerrain, prepareSizedRayTerrain_size]
    exact rightVertex_card_le _ _
  have hCut (f : Fin W.data.size) : (cuts f).steps ≤ 26002000200 * K := by
    have hBound := (prepareFlatWordCrossing_refines hCoords W.data.capped
      (W.data.size.log2 + 1) Nat.lt_log2_self.le).2
    have hPositive : 0 < W.data.size := Nat.zero_lt_of_lt f.isLt
    have hPow : 2 ^ (W.data.size.log2 + 1) ≤ 2 * W.data.size := by
      rw [Nat.pow_succ, Nat.mul_comm 2 W.data.size]
      exact Nat.mul_le_mul_right _ (Nat.log2_self_le hPositive.ne')
    have hLog := (Nat.le_log2 (by omega : n ≠ 0)).mpr
      ((Nat.log2_self_le hPositive.ne').trans hSize)
    have hMass : (W.data.size.log2 + 1 + 1) * 2 ^ (W.data.size.log2 + 1) ≤ 2 * K := by
      calc
        _ ≤ (n.log2 + 2) * (2 * (n + 1)) := Nat.mul_le_mul (by omega) (hPow.trans (by omega))
        _ = _ := by simp only [K]; ring
    exact (hBound.trans (Nat.mul_le_mul_left _ hMass)).trans_eq (Nat.mul_assoc 13001000100 2 K).symm
  have ⟨hs, hv, he⟩ := prepareFromTerrain_bounds hQ W.data terrain.steps cuts hCuts hTerrain hPrep hCut
  have ho := prepareFromTerrain_out hQ W.data terrain.steps cuts hCuts hTerrain
  have hK : n + 1 ≤ K := Nat.le_mul_of_pos_right _ (by omega)
  let A := prepareFromTerrain W.data terrain.steps cuts hCuts
  change A.out = _ ∧ A.steps + 30 * A.out.size + 12 * A.out.dag.arcCount + 2 * n + 19 ≤ _
  change A.steps ≤ _ at hs
  change A.out.size ≤ _ at hv
  change A.out.dag.arcCount ≤ _ at he
  exact ⟨ho, by omega⟩

noncomputable def runInteger (P : Input n) (hGP : GeneralPosition P)
    (x y : Fin n → ℤ) (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2) :
    Counted (List (Fin n)) :=
  let coordinates := integerCoordinatesRun x y
  let prepared := solveWithProvider P
    (prepareIntegerAnchor P hGP coordinates.out (integerCoordinates_realizes P x y hxy))
  ⟨prepared.out, coordinates.steps + prepared.steps⟩

def integerSpace (n : ℕ) : ℕ :=
  16 * n + 64 + EmptySparseSpace.outsideWords n +
    EmptySparseSpace.regionWords (50000000000 * ((n + 1) * (n.log2 + 2)))

theorem runInteger_verified (P : Input n) (hGP : GeneralPosition P)
    (x y : Fin n → ℤ) (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2) :
    let result := runInteger P hGP x y hxy
    EmptyOptimal P result.out ∧ result.out = (EmptySparseMeasured.solve P hGP).out ∧
      result.steps ≤ 64 * n * n + 16 * n + 32 + n * (50000000000 * ((n + 1) * (n.log2 + 2))) + 2 := by
  let d := (integerCoordinatesRun x y).out
  let hd : d.Realizes P := integerCoordinates_realizes P x y hxy
  let provider := prepareIntegerAnchor P hGP d hd
  have h (v : Fin n) := prepareIntegerAnchor_verified P hGP d hd v
  have opt := solveWithProvider_verified P hGP provider _ (fun v => (h v).2)
  have ho := solveWithProvider_out P hGP provider (fun v => (h v).1)
  exact ⟨opt.1, ho, (Nat.add_le_add_left opt.2 _).trans_eq (Nat.add_assoc _ _ _).symm⟩

theorem runInteger_space_envelope (P : Input n) (hGP : GeneralPosition P)
    (x y : Fin n → ℤ) (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2) :
    let d := (integerCoordinatesRun x y).out
    let provider := prepareIntegerAnchor P hGP d (integerCoordinates_realizes P x y hxy)
    let order := List.finRange n
    let metered := EmptySparseSpace.scan provider (order.take 2) order
    (runInteger P hGP x y hxy).out = metered.run.out ∧
      16 * n + 64 + EmptySparseSpace.outsideWords n + metered.words ≤ integerSpace n := by
  let d := (integerCoordinatesRun x y).out
  let hd : d.Realizes P := integerCoordinates_realizes P x y hxy
  have hm := solveWithProvider_space_envelope P (prepareIntegerAnchor P hGP d hd) _
    (fun v => (prepareIntegerAnchor_verified P hGP d hd v).2)
  refine ⟨(congrArg Counted.out hm.1).symm, ?_⟩
  have hSpace := Nat.add_le_add_left hm.2 (16 * n + 64)
  simpa only [integerSpace, Nat.add_assoc] using hSpace

theorem integerSpace_steps (n : ℕ) : integerSpace n ≤ 3300000000000 * ((n + 1) * (n.log2 + 2)) := by
  let K := (n + 1) * (n.log2 + 2)
  have hK : n + 1 ≤ K := Nat.le_mul_of_pos_right _ (by omega)
  change 16 * n + 64 + (48 * n + 96) + 64 * (50000000000 * K) ≤ 3300000000000 * K
  rw [← Nat.mul_assoc]
  change 16 * n + 64 + (48 * n + 96) + 3200000000000 * K ≤ 3300000000000 * K
  omega

end ConvexLean.EmptySparseWords
