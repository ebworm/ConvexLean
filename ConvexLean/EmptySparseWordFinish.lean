import ConvexLean.EmptySparseNatDP

/-! Feed counted cut arrays to the sparse terrain graph, compact its
vertices and arcs, and solve the resulting DAG with natural path scores. -/

namespace ConvexLean.EmptySparseWordFinish

open Cost (Counted)
open CutSchedule.TerrainSparse
open EmptyDagSolve Projection PathRepresentation
open DyadicCuts

variable {n k : ℕ} {P : Input n} {p : Fin n}

private def setupFromCuts (T : RaySearch.Terrain (Fin k)) (hX : T.visibilityGraph.Capped)
    (cutRun : Counted (CutFamily T.visibilityGraph (k.log2+1)))
    (hCuts : cutRun.out = (prepareFlatCrossing T hX (k.log2+1)).out) : Counted (Setup T) :=
  let logs := CutSchedule.SparseCutAdjacency.logarithms (2^(k.log2+1))
  ⟨⟨cutRun.out, by rw [hCuts]; exact prepareFlatCrossing_bounds T hX _, logs.out, rfl⟩,
    cutRun.steps+logs.steps+8⟩

private theorem setupFromCuts_out (T : RaySearch.Terrain (Fin k)) (hX : T.visibilityGraph.Capped)
    (cutRun : Counted (CutFamily T.visibilityGraph (k.log2+1)))
    (hCuts : cutRun.out = (prepareFlatCrossing T hX (k.log2+1)).out) :
    (setupFromCuts T hX cutRun hCuts).out = (setup T hX).out := by
  simp only [setupFromCuts, setup, hCuts]

private def graphFromCuts (T : RaySearch.Terrain (Fin k)) (hX : T.visibilityGraph.Capped)
    (fallback : Fin k) (cutRun : Counted (CutFamily T.visibilityGraph (k.log2+1)))
    (hCuts : cutRun.out = (prepareFlatCrossing T hX (k.log2+1)).out) :
    Counted (Prepared T fallback) :=
  let s := setupFromCuts T hX cutRun hCuts
  let g := CutSchedule.SparseMeasuredEntry.prepare s.out.family s.out.lastBound fallback s.out.test
  ⟨⟨s.out,g.out,CutSchedule.SparseMeasuredEntry.prepare_out _ _ _ _⟩,s.steps+g.steps+4⟩

private theorem graphFromCuts_out (T : RaySearch.Terrain (Fin k)) (hX : T.visibilityGraph.Capped)
    (fallback : Fin k) (cutRun : Counted (CutFamily T.visibilityGraph (k.log2+1)))
    (hCuts : cutRun.out = (prepareFlatCrossing T hX (k.log2+1)).out) :
    (graphFromCuts T hX fallback cutRun hCuts).out = (prepare T hX fallback).out := by
  simp only [graphFromCuts, prepare, setupFromCuts_out]

private theorem graphFromCuts_steps (T : RaySearch.Terrain (Fin k)) (hX : T.visibilityGraph.Capped)
    (fallback : Fin k) (cutRun : Counted (CutFamily T.visibilityGraph (k.log2+1)))
    (hCuts : cutRun.out = (prepareFlatCrossing T hX (k.log2+1)).out) :
    (graphFromCuts T hX fallback cutRun hCuts).steps ≤ (prepare T hX fallback).steps + cutRun.steps := by
  simp only [graphFromCuts, prepare, setupFromCuts_out]
  change cutRun.steps + _ + 8 + _ + 4 ≤ _ + _ + 4 + cutRun.steps
  unfold setup
  dsimp only
  omega

def anchorFromCuts (T : RaySearch.Terrain (Fin k)) (hX : T.visibilityGraph.Capped)
    (fallback : Fin k) (verts : Fin k ≃ RightVertex P p)
    (hLanguage : ∀ word : List (Fin k), T.visibilityGraph.Clique word ↔ TerrainClique (word.map verts))
    (cutRun : Counted (CutFamily T.visibilityGraph (k.log2+1)))
    (hCuts : cutRun.out = (prepareFlatCrossing T hX (k.log2+1)).out) : Counted (AnchorDAG P p) :=
  let q := graphFromCuts T hX fallback cutRun hCuts
  ⟨q.out.anchor hX verts hLanguage, q.steps+q.out.compactCost hX+4⟩

theorem anchorFromCuts_out (T : RaySearch.Terrain (Fin k)) (hX : T.visibilityGraph.Capped)
    (fallback : Fin k) (verts : Fin k ≃ RightVertex P p)
    (hLanguage : ∀ word : List (Fin k), T.visibilityGraph.Clique word ↔ TerrainClique (word.map verts))
    (cutRun : Counted (CutFamily T.visibilityGraph (k.log2+1)))
    (hCuts : cutRun.out = (prepareFlatCrossing T hX (k.log2+1)).out) :
    (anchorFromCuts T hX fallback verts hLanguage cutRun hCuts).out =
      (prepareAnchor hX fallback verts hLanguage).out := by
  simp only [anchorFromCuts, prepareAnchor, graphFromCuts_out]

theorem anchorFromCuts_steps (T : RaySearch.Terrain (Fin k)) (hX : T.visibilityGraph.Capped)
    (fallback : Fin k) (verts : Fin k ≃ RightVertex P p)
    (hLanguage : ∀ word : List (Fin k), T.visibilityGraph.Clique word ↔ TerrainClique (word.map verts))
    (cutRun : Counted (CutFamily T.visibilityGraph (k.log2+1)))
    (hCuts : cutRun.out = (prepareFlatCrossing T hX (k.log2+1)).out) :
    (anchorFromCuts T hX fallback verts hLanguage cutRun hCuts).steps ≤
      14000000000*(k*(k.log2+2)) + cutRun.steps := by
  have hReal := prepareAnchor_steps hX fallback verts hLanguage
  have hWord := graphFromCuts_steps T hX fallback cutRun hCuts
  simp only [anchorFromCuts, graphFromCuts_out]
  simp only [prepareAnchor] at hReal
  omega

private def noArcs : DagDP.Indexed 2 :=
  ⟨fun _ => [], (by intro u v h; cases h), fun _ => .nil⟩

private def noRight (vertices : Fin k ≃ RightVertex P p) (hZero : k = 0) : AnchorDAG P p where
  size := 2
  dag := noArcs
  source := 0
  target := 1
  emit := fun _ => none
  language word := by
    constructor
    · rintro ⟨_, h, _⟩
      have hNoMove {a b : Fin 2} {xs : List (Fin 2)} (hx : Walk noArcs.Arc a b xs) : a = b := by
        cases hx with
        | nil => rfl
        | cons he _ => exact (List.not_mem_nil he).elim
      exact (by decide : (0 : Fin 2) ≠ 1) (hNoMove h) |>.elim
    · rintro ⟨h, _⟩
      cases word with
      | nil => simp at h
      | cons a _ =>
        have hBound := (vertices.symm a).isLt
        omega

abbrev CutRun (data : SizedRayTerrain P p) :=
  Fin data.size → Counted (CutFamily data.terrain.visibilityGraph (data.size.log2+1))

abbrev CutsMatch (data : SizedRayTerrain P p) (cutRun : CutRun data) : Prop :=
  ∀ f, (cutRun f).out = (prepareFlatCrossing data.terrain data.capped (data.size.log2+1)).out

def prepareFromTerrain (data : SizedRayTerrain P p) (terrainSteps : ℕ)
    (cutRun : CutRun data) (hCuts : CutsMatch data cutRun) : Counted (AnchorDAG P p) :=
  if hZero : data.size = 0 then ⟨noRight data.vertices hZero, terrainSteps+8⟩ else
    let f : Fin data.size := ⟨0, Nat.pos_of_ne_zero hZero⟩
    let q := anchorFromCuts data.terrain data.capped f data.vertices data.cliques (cutRun f) (hCuts f)
    ⟨q.out, terrainSteps+q.steps+8⟩

attribute [local irreducible] prepareSizedRayTerrain prepareAnchor

theorem prepareFromTerrain_out (hGP : GeneralPosition P) (data : SizedRayTerrain P p) (terrainSteps : ℕ)
    (cutRun : CutRun data) (hCuts : CutsMatch data cutRun)
    (hTerrain : data = (prepareSizedRayTerrain P p hGP).out) :
    (prepareFromTerrain data terrainSteps cutRun hCuts).out = (EmptySparseMeasured.prepare P p hGP).out := by
  subst data
  unfold prepareFromTerrain EmptySparseMeasured.prepare
  dsimp only
  split
  · rfl
  · rename_i hZero
    let data := (prepareSizedRayTerrain P p hGP).out
    let f : Fin data.size := ⟨0,Nat.pos_of_ne_zero hZero⟩
    exact anchorFromCuts_out data.terrain data.capped f data.vertices data.cliques (cutRun f) (hCuts f)

theorem prepareFromTerrain_bounds (hGP : GeneralPosition P) (data : SizedRayTerrain P p) (terrainSteps : ℕ)
    (cutRun : CutRun data) (hCuts : CutsMatch data cutRun)
    (hTerrain : data = (prepareSizedRayTerrain P p hGP).out) {terrainFactor cutFactor : ℕ}
    (hTerrainSteps : terrainSteps ≤ terrainFactor * ((n+1)*(n.log2+2)))
    (hCutSteps : ∀ f, (cutRun f).steps ≤ cutFactor * ((n+1)*(n.log2+2))) :
    let K := (n+1)*(n.log2+2)
    let A := prepareFromTerrain data terrainSteps cutRun hCuts
    A.steps ≤ (terrainFactor+cutFactor+14000000008)*K ∧
      A.out.size ≤ 1122010*K ∧ A.out.dag.arcCount ≤ 150000000*K := by
  let K := (n+1)*(n.log2+2)
  have hSame := prepareFromTerrain_out hGP data terrainSteps cutRun hCuts hTerrain
  obtain ⟨_, hNodes, hArcs⟩ := EmptySparseMeasured.prepare_bounds P p hGP
  rw [← hSame] at hNodes hArcs
  refine ⟨?_,hNodes,hArcs⟩
  have hK : 0 < K := Nat.mul_pos (by omega) (by omega)
  change terrainSteps ≤ terrainFactor*K at hTerrainSteps
  have hFee_eq : (terrainFactor+cutFactor+14000000008)*K =
      terrainFactor*K+cutFactor*K+14000000008*K := by ring
  simp only [prepareFromTerrain]
  split
  · change terrainSteps+8 ≤ (terrainFactor+cutFactor+14000000008)*K
    rw [hFee_eq]
    omega
  · rename_i hZero
    let f : Fin data.size := ⟨0, Nat.pos_of_ne_zero hZero⟩
    let q := anchorFromCuts data.terrain data.capped f data.vertices data.cliques (cutRun f) (hCuts f)
    have hQ := anchorFromCuts_steps data.terrain data.capped f data.vertices data.cliques (cutRun f) (hCuts f)
    have hSize : data.size ≤ n := by
      rw [hTerrain, prepareSizedRayTerrain_size]
      exact rightVertex_card_le P p
    have hLog : data.size.log2 ≤ n.log2 :=
      (Nat.le_log2 (Nat.zero_lt_of_lt p.isLt).ne').mpr ((Nat.log2_self_le hZero).trans hSize)
    have hMass : data.size * (data.size.log2+2) ≤ K := Nat.mul_le_mul (by omega) (by omega)
    have hU := hCutSteps f
    change (cutRun f).steps ≤ cutFactor*K at hU
    have hMul := Nat.mul_le_mul_left 14000000000 hMass
    change q.steps ≤ _ at hQ
    change terrainSteps+q.steps+8 ≤ (terrainFactor+cutFactor+14000000008)*K
    rw [hFee_eq]
    omega

noncomputable def providerOut (P : Input n) (hGP : GeneralPosition P) (p : Fin n) : AnchorDAG (sheared P) p :=
  (EmptySparseMeasured.prepare (sheared P) p ((generalPosition_sheared_iff P).mpr hGP)).out

private theorem forOriginal_out (P : Input n) (hGP : GeneralPosition P)
    (memo : {Q : Input n // Q = sheared P}) (p : Fin n) :
    (EmptySparseMeasured.forOriginal P hGP memo p).out = providerOut P hGP p := by
  rcases memo with ⟨Q,hQ⟩
  subst Q
  rfl

private theorem scan_out_eq {Q : Input n}
    (new old : (v : Fin n) → Counted (AnchorDAG Q v))
    (hEq : ∀ v, (new v).out = (old v).out) (base order : List (Fin n)) :
    (EmptySparseNatDP.scan new base order).out = (EmptySparseNatDP.scan old base order).out := by
  induction order with
  | nil => rfl
  | cons v rest ih =>
    have hAnchor : (EmptySparseNatDP.runAnchor new v).out = (EmptySparseNatDP.runAnchor old v).out := by
      simp only [EmptySparseNatDP.runAnchor,hEq v]
    cases hRun : (EmptySparseNatDP.runAnchor old v).out <;>
      simp only [EmptySparseNatDP.scan,hAnchor,hRun,ih]

/-- The full scan retains one anchor witness and never keeps a previous DAG. -/
noncomputable def solveWithProvider (P : Input n) (provider : (v : Fin n) → Counted (AnchorDAG (sheared P) v)) :
    Counted (List (Fin n)) := EmptySparseNatDP.solve provider

theorem solveWithProvider_out (P : Input n) (hGP : GeneralPosition P)
    (provider : (v : Fin n) → Counted (AnchorDAG (sheared P) v))
    (hProvider : ∀ v, (provider v).out = providerOut P hGP v) :
    (solveWithProvider P provider).out = (EmptySparseMeasured.solve P hGP).out := by
  let old := EmptySparseMeasured.forOriginal P hGP (ShearStream.memoSheared P).out
  have hEq (v : Fin n) : (provider v).out = (old v).out := (hProvider v).trans (forOriginal_out _ _ _ _).symm
  have hScan := scan_out_eq provider old hEq ((List.finRange n).take 2) (List.finRange n)
  change (EmptySparseNatDP.solve provider).out = (EmptyDagSolve.solve P old).out
  rw [← EmptySparseNatDP.solve_eq P old]
  exact hScan

theorem solveWithProvider_verified (P : Input n) (hGP : GeneralPosition P)
    (provider : (v : Fin n) → Counted (AnchorDAG (sheared P) v)) (budget : ℕ)
    (hFee : ∀ v, (provider v).steps+30*(provider v).out.size+12*(provider v).out.dag.arcCount+2*n+19 ≤ budget) :
    EmptyOptimal P (solveWithProvider P provider).out ∧
      (solveWithProvider P provider).steps ≤ n*budget+2 := by
  refine ⟨EmptySparseNatDP.solve_optimal P hGP provider, ?_⟩
  let fee := fun v => (provider v).steps+30*(provider v).out.size+12*(provider v).out.dag.arcCount+2*n+19
  have hSum (xs : List (Fin n)) : (xs.map fee).sum ≤ xs.length*budget := by
    induction xs with
    | nil => simp
    | cons v rest ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      exact (Nat.add_le_add (hFee v) ih).trans_eq (Nat.add_comm ..)
  have hAll := hSum (List.finRange n)
  simp only [List.length_finRange] at hAll
  unfold solveWithProvider
  rw [EmptySparseNatDP.solve_eq P]
  exact (EmptyDagSolve.solve_steps P hGP provider).trans (Nat.add_le_add_right hAll 2)

/-- The natural-score scan has the same counted trace envelope as the
sequential anchor scan. Each anchor's temporary region is reused. -/
theorem solveWithProvider_space_envelope (P : Input n)
    (provider : (v : Fin n) → Counted (AnchorDAG (sheared P) v)) (budget : ℕ)
    (hFee : ∀ v, (provider v).steps+30*(provider v).out.size+12*(provider v).out.dag.arcCount+2*n+19 ≤ budget) :
    let order := List.finRange n
    let metered := EmptySparseSpace.scan provider (order.take 2) order
    metered.run = solveWithProvider P provider ∧
    EmptySparseSpace.outsideWords n + metered.words ≤
      EmptySparseSpace.outsideWords n + EmptySparseSpace.regionWords budget := by
  refine ⟨?_,?_⟩
  · unfold solveWithProvider
    rw [EmptySparseSpace.scan_run, EmptySparseNatDP.solve_eq P]
    rfl
  · apply Nat.add_le_add_left
    apply EmptySparseSpace.scan_words
    intro v
    have hSolve := EmptyDagSolve.solveAt_steps (provider v).out
    change (provider v).steps + (EmptyDagSolve.solveAt (provider v).out).steps ≤ _
    have hv := hFee v
    omega

end ConvexLean.EmptySparseWordFinish
