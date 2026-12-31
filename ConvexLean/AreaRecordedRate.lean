import ConvexLean.AreaMassActual
import ConvexLean.AreaPreparedSolve
import ConvexLean.AreaCertifiedPlan

/-! Specialize the area bound to the actual recorded sparse terrains. -/

namespace ConvexLean.AreaRecurrence

open AreaBuckets (SupportBatch)
open Projection (GeneralPosition prepareSizedRayTerrain prepareSizedRayTerrain_steps prepareSizedRayTerrain_size
  rightVertex_card_le)

variable {n k : Nat} {T : RaySearch.Terrain (Fin k)} {first : Fin k}

theorem terrain_mass_rate (factor : Nat) (prep : CutSchedule.TerrainSparse.Prepared T first)
    (hX : T.visibilityGraph.Capped) (size : Option Nat) (setup work : Nat)
    (hSetupCost : setup = 4 * 2 ^ (k.log2 + 1) + 16 * prep.graph.runs.length +
      layerCount size * (4 * prep.graph.offsets.total + 4) + 20)
    (hRun : work ≤ setup +
      (88 * layerCount size * portMass prep.graph + (52 * layerCount size + 10) * 2 ^ (k.log2 + 2) +
        (layerCount size * ((8 * factor + 2400) * 9 * (k.log2 + 4) ^ 3 + 16) + 26) * ((k.log2 + 1) * 2 ^ (k.log2 + 1)) +
        4 * layerCount size * storeMass prep.graph) + finishFee prep.graph + 8) :
    work ≤ (72 * factor + 2300000) * (layerCount size + 1) * 2 ^ (k.log2 + 1) * (k.log2 + 4) ^ 4 := by
  let H := k.log2 + 1
  let D := H + 3
  let L := layerCount size
  let N := 2 ^ H
  let M := H * N
  let U := N * D ^ 4
  let X := L * U
  let C := 8 * factor + 2400
  have hH : 0 < H := Nat.succ_pos _
  have hD : 0 < D := by unfold D; omega
  have hU : 0 < U := Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos hD)
  have hN : N ≤ M := Nat.le_mul_of_pos_left _ hH
  have hK : k ≤ N := Nat.lt_log2_self.le
  have hD₄ : D ≤ D ^ 4 := by rw [pow_succ]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos hD)
  have hM : M ≤ U := by
    have hHD : H ≤ D := Nat.le_add_right _ _
    exact (Nat.mul_le_mul_right _ (hHD.trans hD₄)).trans_eq (Nat.mul_comm _ _)
  have hCubic : D ^ 3 * M ≤ U := calc
    _ ≤ D ^ 3 * (D * N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    _ = _ := by unfold U; ring
  have hR : prep.graph.runs.length ≤ U := (terrain_runs_length prep).trans hM
  have hS : storeMass prep.graph ≤ 280000 * U := (terrain_storeMass prep hX).trans (Nat.mul_le_mul_left _ hM)
  have hP : portMass prep.graph ≤ 12 * U := (terrain_portMass prep).trans (Nat.mul_le_mul_left _ hM)
  have hSetupA : 4 * N + 16 * prep.graph.runs.length + 20 ≤ 40 * U := by
    have he := hN.trans hM
    omega
  have hSetupB : 4 * prep.graph.offsets.total + 4 ≤ 1120004 * U := by
    rw [terrain_offsets_eq_storeMass]
    omega
  have hSetup : setup ≤ 1120004 * X + 40 * U := by
    rw [hSetupCost]
    change 4 * N + 16 * prep.graph.runs.length + L * (4 * prep.graph.offsets.total + 4) + 20 ≤ _
    calc
      _ = L * (4 * prep.graph.offsets.total + 4) + (4 * N + 16 * prep.graph.runs.length + 20) := by ring
      _ ≤ L * (1120004 * U) + 40 * U := Nat.add_le_add (Nat.mul_le_mul_left _ hSetupB) hSetupA
      _ = _ := by unfold X; ring
  have hPorts : 88 * L * portMass prep.graph ≤ 1056 * X := calc
    _ ≤ 88 * L * (12 * U) := Nat.mul_le_mul_left _ hP
    _ = _ := by unfold X; ring
  have hLeaves : (52 * L + 10) * 2 ^ (H + 1) ≤ 104 * X + 20 * U := by
    have hPad : 2 ^ (H + 1) ≤ 2 * U := by
      rw [pow_succ, Nat.mul_comm _ 2]
      exact Nat.mul_le_mul_left _ (hN.trans hM)
    calc
      _ ≤ (52 * L + 10) * (2 * U) := Nat.mul_le_mul_left _ hPad
      _ = _ := by unfold X; ring
  have hCuts : (L * (C * 9 * D ^ 3 + 16) + 26) * M ≤ (72 * factor) * X + 21616 * X + 26 * U := calc
    _ = L * (C * 9) * (D ^ 3 * M) + (L * 16 + 26) * M := by ring
    _ ≤ L * (C * 9) * U + (L * 16 + 26) * U := Nat.add_le_add
      (Nat.mul_le_mul_left _ hCubic) (Nat.mul_le_mul_left _ hM)
    _ = _ := by unfold C X; ring
  have hStorage : 4 * L * storeMass prep.graph ≤ 1120000 * X := calc
    _ ≤ 4 * L * (280000 * U) := Nat.mul_le_mul_left _ hS
    _ = _ := by unfold X; ring
  have hFinish : finishFee prep.graph ≤ 318 * U := by
    obtain ⟨hSize, hLen⟩ := terrain_finish_ports prep
    have hk := hK.trans (hN.trans hM)
    have hLen := hLen.trans hP
    simp only [finishFee, hSize]
    omega
  change _ ≤ setup +
    (88 * L * portMass prep.graph + (52 * L + 10) * 2 ^ (H + 1) +
      (L * (C * 9 * D ^ 3 + 16) + 26) * M + 4 * L * storeMass prep.graph) + finishFee prep.graph + 8 at hRun
  have hFinal : work ≤ (72 * factor) * X + 2300000 * X + 2300000 * U + (72 * factor) * U := by omega
  calc
    _ ≤ (72 * factor) * X + 2300000 * X + 2300000 * U + (72 * factor) * U := hFinal
    _ = _ := by unfold X U N D H L; ring

theorem solvePreparedAnchor_terrain_steps (B : SupportBatch) (prep : CutSchedule.TerrainSparse.Prepared T first)
    (hX : T.visibilityGraph.Capped) (vertex : RankMap n) (vectors : Fin n → Point) (size : Option Nat) :
    (solvePreparedAnchor B prep.graph vertex vectors size).steps ≤
      (72 * B.factor + 2300000) * (layerCount size + 1) * 2 ^ (k.log2 + 1) * (k.log2 + 4) ^ 4 :=
  terrain_mass_rate B.factor prep hX size _ _ (terrainPlan_steps B prep.graph vertex vectors size)
    (solvePreparedAnchor_mass B prep.graph vertex vectors size (CoversAreaCuts.terrain prep))

theorem solvePointAnchor_paper_steps (B : SupportBatch) (Q : Input n) (p : Fin n) (hGP : GeneralPosition Q)
    (size : Option Nat) : (solvePointAnchor B Q p hGP size).steps ≤
      (3000 * B.factor + 5000000000) * ((n + 1) * (layerCount size + 1) * (n.log2 + 2) ^ 4) := by
  let ranked := prepareSizedRayTerrain Q p hGP
  let k := ranked.out.size
  let D := n.log2 + 2
  let L := layerCount size + 1
  let U := (n + 1) * L * D ^ 4
  have hD : 0 < D := by unfold D; omega
  have hU : 0 < U := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.pow_pos hD)
  have hD₄ : D ≤ D ^ 4 := by rw [pow_succ]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos hD)
  have hBasic : (n + 1) * D ≤ U :=
    (Nat.mul_le_mul_left _ hD₄).trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  have hRanked : ranked.steps ≤ 200 * U := (prepareSizedRayTerrain_steps Q p hGP).trans (Nat.mul_le_mul_left _ hBasic)
  have hSize : k ≤ n := (prepareSizedRayTerrain_size Q p hGP).trans_le (rightVertex_card_le Q p)
  have hResult : (solvePointAnchor B Q p hGP size).steps ≤ (3000 * B.factor) * U + 5000000000 * U := by
    by_cases hZero : k = 0
    · change (prepareSizedRayTerrain Q p hGP).out.size = 0 at hZero
      simp only [solvePointAnchor, dite_eq_left hZero]
      change ranked.steps + 8 ≤ _
      omega
    · let first : Fin ranked.out.size := ⟨0, Nat.pos_of_ne_zero hZero⟩
      let prep := CutSchedule.TerrainSparse.prepare ranked.out.terrain ranked.out.capped first
      let vertex : RankMap n := fun i => if hi : i < ranked.out.size then some (ranked.out.vertices ⟨i, hi⟩).val else none
      let vectors : Fin n → Point := fun v => Q.pt v - Q.pt p
      have hLog : k.log2 ≤ n.log2 :=
        (Nat.le_log2 (Nat.zero_lt_of_lt p.isLt).ne').mpr ((Nat.log2_self_le hZero).trans hSize)
      have hPrepare : prep.steps ≤ 4910000000 * U :=
        (CutSchedule.TerrainSparse.prepare_steps ranked.out.terrain ranked.out.capped first).trans
          (Nat.mul_le_mul_left _ ((Nat.mul_le_mul (hSize.trans (Nat.le_succ _))
            (Nat.add_le_add_right hLog _)).trans hBasic))
      have hPad : 2 ^ (k.log2 + 1) ≤ 2 * (n + 1) := by
        rw [pow_succ, Nat.mul_comm _ 2]
        exact Nat.mul_le_mul_left _ ((Nat.log2_self_le hZero).trans (hSize.trans (Nat.le_succ _)))
      have hPow : (k.log2 + 4) ^ 4 ≤ (2 * D) ^ 4 := Nat.pow_le_pow_left (by unfold D; omega) 4
      let result := solvePreparedAnchor B prep.out.graph vertex vectors size
      have hRun : result.steps ≤ (2304 * B.factor) * U + 73600000 * U := calc
        _ ≤ (72 * B.factor + 2300000) * L * 2 ^ (k.log2 + 1) * (k.log2 + 4) ^ 4 :=
          solvePreparedAnchor_terrain_steps B prep.out ranked.out.capped vertex vectors size
        _ ≤ (72 * B.factor + 2300000) * L * (2 * (n + 1)) * (2 * D) ^ 4 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hPad) hPow
        _ = _ := by unfold U; ring
      change (prepareSizedRayTerrain Q p hGP).out.size ≠ 0 at hZero
      simp only [solvePointAnchor, dite_eq_right hZero]
      change ranked.steps + prep.steps + result.steps + 12 ≤ _
      have hFactor : (2304 * B.factor) * U ≤ (3000 * B.factor) * U :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      omega
  calc
    _ ≤ (3000 * B.factor) * U + 5000000000 * U := hResult
    _ = _ := by unfold U L D; ring

theorem solveRecordedTerrain_paper_steps (B : SupportBatch) (P : Input n) (hGP : GeneralPosition P)
    (size : Option Nat)
    (hCert : ∀ p Q (h : Q = sheared P), HasAnchorCertificate B P Q p
      (h.symm ▸ (generalPosition_sheared_iff P).mpr hGP) size) :
    (solveRecordedTerrain B P hGP size).steps ≤
      (3000 * B.factor + 5000000200) * (n + 1) ^ 2 * (layerCount size + 1) * (n.log2 + 2) ^ 4 := by
  let U := (n + 1) * (layerCount size + 1) * (n.log2 + 2) ^ 4
  let C := 3000 * B.factor + 5000000000
  have h := solveRecordedTerrain_certified_steps B P hGP size (C * U) hCert
    (fun p Q _ => solvePointAnchor_paper_steps B Q p _ size)
  have hU : n + 1 ≤ U :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  have hFixed : 64 * n * n + 16 * n + 42 ≤ 122 * ((n + 1) * U) := by
    have hQuad : n * n ≤ (n + 1) * U := Nat.mul_le_mul (Nat.le_succ n) ((Nat.le_succ n).trans hU)
    have hLower : n + 1 ≤ (n + 1) * U := Nat.le_mul_of_pos_right _ ((Nat.succ_pos _).trans_le hU)
    rw [Nat.mul_assoc 64 n n]
    omega
  have hExtra : 4 * n + 17 ≤ 21 * U := by omega
  calc
    _ ≤ 64 * n * n + 16 * n + 42 + n * (C * U + 4 * n + 17) := h
    _ ≤ 122 * ((n + 1) * U) + (n + 1) * (C * U + 21 * U) :=
      Nat.add_le_add hFixed (Nat.mul_le_mul (Nat.le_succ _) (by
        rw [Nat.add_assoc]
        exact Nat.add_le_add_left hExtra _))
    _ = (C + 143) * ((n + 1) * U) := by ring
    _ ≤ (C + 200) * ((n + 1) * U) := Nat.mul_le_mul_right _ (Nat.add_le_add_left (by decide) _)
    _ = _ := by unfold U C; ring

theorem solveRecordedTerrain_unrestricted_paper_steps (B : SupportBatch) (P : Input n) (hGP : GeneralPosition P)
    (hCert : ∀ p Q (h : Q = sheared P), HasAnchorCertificate B P Q p
      (h.symm ▸ (generalPosition_sheared_iff P).mpr hGP) none) :
    (solveRecordedTerrain B P hGP none).steps ≤
      (6000 * B.factor + 10000000400) * (n + 1) ^ 2 * (n.log2 + 2) ^ 4 := by
  have h := solveRecordedTerrain_paper_steps B P hGP none hCert
  calc
    _ ≤ (3000 * B.factor + 5000000200) * (n + 1) ^ 2 * 2 * (n.log2 + 2) ^ 4 := h
    _ = _ := by ring

theorem solveRecordedTerrain_exact_paper_steps (B : SupportBatch) (P : Input n) (hGP : GeneralPosition P)
    (size : Nat) (hSize : 3 ≤ size)
    (hCert : ∀ p Q (h : Q = sheared P), HasAnchorCertificate B P Q p
      (h.symm ▸ (generalPosition_sheared_iff P).mpr hGP) (some size)) :
    (solveRecordedTerrain B P hGP (some size)).steps ≤
      (3000 * B.factor + 5000000200) * (n + 1) ^ 2 * size * (n.log2 + 2) ^ 4 := by
  have hLayers : layerCount (some size) + 1 = size := by
    simp only [layerCount]
    omega
  simpa only [hLayers] using solveRecordedTerrain_paper_steps B P hGP (some size) hCert

end ConvexLean.AreaRecurrence
