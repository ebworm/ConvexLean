import ConvexLean.AreaUpperSolve

/-! Bound the executed geometric area solver from its counted hull constructor. -/
namespace ConvexLean.AreaRecurrence

open AreaBuckets (UpperHullBuilder)
open Projection (GeneralPosition prepareSizedRayTerrain prepareSizedRayTerrain_size prepareSizedRayTerrain_steps rightVertex_card_le)

noncomputable section

variable {n k : ℕ} {T : RaySearch.Terrain (Fin k)} {first : Fin k}

theorem solvePreparedUpperAnchor_terrain_steps (builder : UpperHullBuilder)
    (terrain : CutSchedule.TerrainSparse.Prepared T first) (hX : T.visibilityGraph.Capped)
    (vertex : Fin k → Fin n) (rankVertex : RankMap n) (hVertex : ∀ v : Fin k, rankVertex v.val = some (vertex v))
    (vectors : Fin n → Point) (geometry : RankedGeometry vertex vectors) (size : Option Nat) :
    (solvePreparedUpperAnchor terrain.setup.family terrain.setup.lastBound first (fun a b => (terrain.setup.test a b).out)
      builder vertex rankVertex hVertex vectors geometry size).steps ≤
      (72 * (builder.factor + 500070) + 2300000) * (layerCount size + 1) * 2 ^ (k.log2 + 1) * (k.log2 + 4) ^ 4 := by
  let test := fun a b => (terrain.setup.test a b).out
  let plan := terrainUpperPlan terrain.setup.family terrain.setup.lastBound first test builder vertex rankVertex hVertex
    vectors geometry size
  have hSetup := terrainUpperPlan_steps terrain.setup.family terrain.setup.lastBound first test builder vertex rankVertex hVertex
    vectors geometry size
  have hRun := solvePreparedUpperAnchor_jobSteps terrain.setup.family terrain.setup.lastBound first test builder vertex rankVertex
    hVertex vectors geometry size
  have hMass := areaJob_mass_withFactor (builder.factor + 500070) terrain.graph size
  rw [terrain.graph_eq] at hMass
  refine terrain_mass_rate (builder.factor + 500070) terrain hX size plan.steps _ ?_ ?_
  · simpa only [terrain.graph_eq] using hSetup
  · rw [terrain.graph_eq]
    exact hRun.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left hMass _) _) _)

theorem solvePointUpperAnchor_paper_steps (builder : UpperHullBuilder) (Q : Input n) (p : Fin n) (hGP : GeneralPosition Q)
    (hX : Function.Injective fun v => (Q.pt v).1) (size : Option Nat) :
    (solvePointUpperAnchor builder Q p hGP hX size).steps ≤
      (3000 * (builder.factor + 500070) + 5000000000) * ((n + 1) * (layerCount size + 1) * (n.log2 + 2) ^ 4) := by
  let ranked := prepareSizedRayTerrain Q p hGP
  let k := ranked.out.size
  let D := n.log2 + 2
  let L := layerCount size + 1
  let U := (n + 1) * L * D ^ 4
  let factor := builder.factor + 500070
  have hD : 0 < D := by unfold D; omega
  have hU : 0 < U := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.pow_pos hD)
  have hD₄ : D ≤ D ^ 4 := by rw [pow_succ]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos hD)
  have hBasic : (n + 1) * D ≤ U :=
    (Nat.mul_le_mul_left _ hD₄).trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  have hRanked : ranked.steps ≤ 200 * U := (prepareSizedRayTerrain_steps Q p hGP).trans (Nat.mul_le_mul_left _ hBasic)
  have hSize : k ≤ n := (prepareSizedRayTerrain_size Q p hGP).trans_le (rightVertex_card_le Q p)
  have hResult : (solvePointUpperAnchor builder Q p hGP hX size).steps ≤ (3000 * factor) * U + 5000000000 * U := by
    by_cases hZero : k = 0
    · change (prepareSizedRayTerrain Q p hGP).out.size = 0 at hZero
      simp only [solvePointUpperAnchor, dite_eq_left hZero]
      change ranked.steps + 8 ≤ _
      omega
    · let first : Fin k := ⟨0, Nat.pos_of_ne_zero hZero⟩
      let terrain := CutSchedule.TerrainSparse.prepare ranked.out.terrain ranked.out.capped first
      let vertex := fun i => (ranked.out.vertices i).val
      let rankVertex : RankMap n := fun i => if hi : i < k then some (vertex ⟨i, hi⟩) else none
      have hVertex (i : Fin k) : rankVertex i.val = some (vertex i) := by simp [rankVertex]
      let vectors := fun v => Q.pt v - Q.pt p
      let geometry := ranked_anchor_geometry Q p hGP hX vertex (fun _ _ he => ranked.out.vertices.injective (Subtype.ext he))
      have hLog : k.log2 ≤ n.log2 :=
        (Nat.le_log2 (Nat.zero_lt_of_lt p.isLt).ne').mpr ((Nat.log2_self_le hZero).trans hSize)
      have hPrepare : terrain.steps ≤ 4910000000 * U :=
        (CutSchedule.TerrainSparse.prepare_steps ranked.out.terrain ranked.out.capped first).trans
          (Nat.mul_le_mul_left _ ((Nat.mul_le_mul (hSize.trans (Nat.le_succ _))
            (Nat.add_le_add_right hLog _)).trans hBasic))
      have hPad : 2 ^ (k.log2 + 1) ≤ 2 * (n + 1) := by
        rw [pow_succ, Nat.mul_comm _ 2]
        exact Nat.mul_le_mul_left _ ((Nat.log2_self_le hZero).trans (hSize.trans (Nat.le_succ _)))
      have hPow : (k.log2 + 4) ^ 4 ≤ (2 * D) ^ 4 := Nat.pow_le_pow_left (by unfold D; omega) 4
      let result := solvePreparedUpperAnchor terrain.out.setup.family terrain.out.setup.lastBound first
        (fun a b => (terrain.out.setup.test a b).out) builder vertex rankVertex hVertex vectors geometry size
      have hRun : result.steps ≤ (2304 * factor) * U + 73600000 * U := calc
        _ ≤ (72 * factor + 2300000) * L * 2 ^ (k.log2 + 1) * (k.log2 + 4) ^ 4 :=
          solvePreparedUpperAnchor_terrain_steps builder terrain.out ranked.out.capped vertex rankVertex hVertex vectors geometry size
        _ ≤ (72 * factor + 2300000) * L * (2 * (n + 1)) * (2 * D) ^ 4 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hPad) hPow
        _ = _ := by unfold U; ring
      change (prepareSizedRayTerrain Q p hGP).out.size ≠ 0 at hZero
      simp only [solvePointUpperAnchor, dite_eq_right hZero, solvePreparedUpperAnchorWithGraph_eq]
      change ranked.steps + terrain.steps + result.steps + 12 ≤ _
      have hFactor : (2304 * factor) * U ≤ (3000 * factor) * U := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      omega
  calc
    _ ≤ (3000 * factor) * U + 5000000000 * U := hResult
    _ = _ := by unfold U L D factor; ring

private theorem solvePointUpperAnchor_output_length (builder : UpperHullBuilder) (P : Input n) (p : Fin n)
    (hGP : GeneralPosition (sheared P)) (size : Option Nat) (hSize : ∀ t, size = some t → 3 ≤ t)
    (tip : Prefix (Fin n)) (hTip : (solvePointUpperAnchor builder (sheared P) p hGP (sheared_x_injective P) size).out = some tip) :
    tip.word.length ≤ n := by
  have h := solvePointUpperAnchor_matches builder P p hGP size hSize
  rw [hTip] at h
  obtain ⟨q, _, word, _, hClique, _, hEq⟩ := h.1
  have hn := Projection.anchored_nodup_of_angular (Projection.clique_angular hClique)
  have he := congrArg Prod.fst hEq
  change p :: tip.word = q :: Projection.indices word at he
  rw [← he] at hn
  have hCard := Finset.card_le_univ (s := (p :: tip.word).toFinset)
  rw [List.toFinset_card_of_nodup hn, Fintype.card_fin, List.length_cons] at hCard
  exact (Nat.le_succ _).trans hCard

theorem solveUpperRecordedTerrain_steps (builder : UpperHullBuilder) (P : Input n) (hGP : GeneralPosition P)
    (size : Option Nat) (hSize : ∀ t, size = some t → 3 ≤ t) :
    (solveUpperRecordedTerrain builder P hGP size).steps ≤
      (3000 * (builder.factor + 500070) + 5000000200) * (n + 1) ^ 2 * (layerCount size + 1) * (n.log2 + 2) ^ 4 := by
  let U := (n + 1) * (layerCount size + 1) * (n.log2 + 2) ^ 4
  let C := 3000 * (builder.factor + 500070) + 5000000000
  let memo := EmptyDenseSolve.memoSheared P
  let hQ : GeneralPosition memo.out.val := memo.out.property.symm ▸ (generalPosition_sheared_iff P).mpr hGP
  let hX : Function.Injective (fun v => (memo.out.val.pt v).1) := memo.out.property.symm ▸ sheared_x_injective P
  let solve := fun p => solvePointUpperAnchor builder memo.out.val p hQ hX size
  have hLen (Q : Input n) (e : Q = sheared P) (hGQ : GeneralPosition Q) (hXQ : Function.Injective fun v => (Q.pt v).1)
      (p : Fin n) (tip : Prefix (Fin n)) (h : (solvePointUpperAnchor builder Q p hGQ hXQ size).out = some tip) :
      tip.word.length ≤ n := by
    subst Q
    exact solvePointUpperAnchor_output_length builder P p hGQ size hSize tip h
  have hRun := solveAll_steps solve (C * U) (fun p => solvePointUpperAnchor_paper_steps builder memo.out.val p hQ hX size)
    (hLen memo.out.val memo.out.property hQ hX)
  have hTotal : (solveUpperRecordedTerrain builder P hGP size).steps ≤
      64 * n * n + 16 * n + 42 + n * (C * U + 4 * n + 17) := by
    change 64 * n * n + 16 * n + 32 + (runAnchors solve (List.finRange n)).steps + 8 ≤ _
    omega
  have hU : n + 1 ≤ U :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  have hFixed : 64 * n * n + 16 * n + 42 ≤ 122 * ((n + 1) * U) := by
    have hQuad : n * n ≤ (n + 1) * U := Nat.mul_le_mul (Nat.le_succ n) ((Nat.le_succ n).trans hU)
    have hLower : n + 1 ≤ (n + 1) * U := Nat.le_mul_of_pos_right _ ((Nat.succ_pos _).trans_le hU)
    rw [Nat.mul_assoc 64 n n]
    omega
  have hExtra : 4 * n + 17 ≤ 21 * U := by omega
  calc
    _ ≤ 64 * n * n + 16 * n + 42 + n * (C * U + 4 * n + 17) := hTotal
    _ ≤ 122 * ((n + 1) * U) + (n + 1) * (C * U + 21 * U) :=
      Nat.add_le_add hFixed (Nat.mul_le_mul (Nat.le_succ _) (by
        rw [Nat.add_assoc]
        exact Nat.add_le_add_left hExtra _))
    _ = (C + 143) * ((n + 1) * U) := by ring
    _ ≤ (C + 200) * ((n + 1) * U) := Nat.mul_le_mul_right _ (Nat.add_le_add_left (by decide) _)
    _ = _ := by unfold U C; ring

theorem solveUpperRecordedTerrain_verified (builder : UpperHullBuilder) (P : Input n) (hGP : GeneralPosition P)
    (size : Option Nat) (hSize : ∀ t, size = some t → 3 ≤ t) :
    AreaExhaustive.GeometricBest P size (solveUpperRecordedTerrain builder P hGP size).out ∧
    (solveUpperRecordedTerrain builder P hGP size).steps ≤
      (3000 * (builder.factor + 500070) + 5000000200) * (n + 1) ^ 2 * (layerCount size + 1) * (n.log2 + 2) ^ 4 :=
  ⟨solveUpperRecordedTerrain_correct builder P hGP size hSize, solveUpperRecordedTerrain_steps builder P hGP size hSize⟩

end
end ConvexLean.AreaRecurrence
