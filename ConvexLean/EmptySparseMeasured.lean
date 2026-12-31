import ConvexLean.TerrainCompact
import ConvexLean.RayTerrainSized
import ConvexLean.ShearStream

/-! The measured sparse solver for the maximum empty convex polygon. -/
namespace ConvexLean.EmptySparseMeasured

open Cost (Counted)
open Projection EmptyDagSolve PathRepresentation CutDAGAdapter
open CutSchedule.TerrainSparse

attribute [local irreducible] Projection.prepareSizedRayTerrain CutSchedule.TerrainSparse.prepareAnchor

variable {n : ℕ}

private def noArcs : DagDP.Indexed 2 :=
  ⟨fun _ => [],(by intro u v h; cases h),fun _ => .nil⟩

private theorem noPath {xs : List (Fin 2)} (h : Walk noArcs.Arc 0 1 xs) : False := by
  have noMove {a b : Fin 2} {xs : List (Fin 2)} (h : Walk noArcs.Arc a b xs) : a = b := by
    cases h with
    | nil => rfl
    | cons h _ => exact (List.not_mem_nil h).elim
  exact (by decide : (0 : Fin 2) ≠ 1) (noMove h)

private def noRight {P : Input n} {p : Fin n} {k : ℕ}
    (vertices : Fin k ≃ RightVertex P p) (h0 : k = 0) : AnchorDAG P p where
  size := 2
  dag := noArcs
  source := 0
  target := 1
  emit := fun _ => none
  language word := by
    constructor
    · rintro ⟨_,h,_⟩
      exact (noPath h).elim
    · rintro ⟨h,_⟩
      cases word with
      | nil => simp at h
      | cons a _ =>
        have hb := (vertices.symm a).isLt
        omega

noncomputable def prepare (P : Input n) (p : Fin n) (hGP : GeneralPosition P) : Counted (AnchorDAG P p) :=
  let T := prepareSizedRayTerrain P p hGP
  if hz : T.out.size = 0 then ⟨noRight T.out.vertices hz,T.steps+8⟩ else
    let fallback : Fin T.out.size := ⟨0,Nat.pos_of_ne_zero hz⟩
    let q := CutSchedule.TerrainSparse.prepareAnchor T.out.capped fallback T.out.vertices T.out.cliques
    ⟨q.out,T.steps+q.steps+8⟩

private theorem prepare_of_zero (P : Input n) (p : Fin n) (hGP : GeneralPosition P)
    (hz : (prepareSizedRayTerrain P p hGP).out.size = 0) :
    let T := prepareSizedRayTerrain P p hGP
    prepare P p hGP = ⟨noRight T.out.vertices hz,T.steps+8⟩ := by
  unfold prepare
  dsimp only
  rw [dite_eq_left hz]

private theorem prepare_of_nonzero (P : Input n) (p : Fin n) (hGP : GeneralPosition P)
    (hz : (prepareSizedRayTerrain P p hGP).out.size ≠ 0) :
    let T := prepareSizedRayTerrain P p hGP
    let f : Fin T.out.size := ⟨0,Nat.pos_of_ne_zero hz⟩
    let q := CutSchedule.TerrainSparse.prepareAnchor T.out.capped f T.out.vertices T.out.cliques
    prepare P p hGP = ⟨q.out,T.steps+q.steps+8⟩ := by
  unfold prepare
  dsimp only
  rw [dite_eq_right hz]

theorem prepare_unambiguous (P : Input n) (p : Fin n) (hGP : GeneralPosition P) :
    (prepare P p hGP).out.Unambiguous := by
  unfold prepare
  dsimp only
  split
  · intro _ _ hx _ _
    exact (noPath hx).elim
  · rename_i h0
    let T := (prepareSizedRayTerrain P p hGP).out
    exact prepareAnchor_unambiguous T.capped ⟨0,Nat.pos_of_ne_zero h0⟩ T.vertices T.cliques

theorem prepare_emit_endpoints (P : Input n) (p : Fin n) (hGP : GeneralPosition P) :
    let a := (prepare P p hGP).out
    a.emit a.source = none ∧ a.emit a.target = none := by
  dsimp only
  by_cases h0 : (prepareSizedRayTerrain P p hGP).out.size = 0
  · rw [prepare_of_zero P p hGP h0]
    exact ⟨rfl,rfl⟩
  · rw [prepare_of_nonzero P p hGP h0]
    let T := (prepareSizedRayTerrain P p hGP).out
    exact prepareAnchor_emit_endpoints T.capped ⟨0,Nat.pos_of_ne_zero h0⟩ T.vertices T.cliques

theorem prepare_emit_source (P : Input n) (p : Fin n) (hGP : GeneralPosition P) :
    (prepare P p hGP).out.emit (prepare P p hGP).out.source = none :=
  (prepare_emit_endpoints P p hGP).1

theorem prepare_emit_target (P : Input n) (p : Fin n) (hGP : GeneralPosition P) :
    (prepare P p hGP).out.emit (prepare P p hGP).out.target = none :=
  (prepare_emit_endpoints P p hGP).2

theorem prepare_bounds (P : Input n) (p : Fin n) (hGP : GeneralPosition P) :
    let K := (n+1)*(n.log2+2)
    (prepare P p hGP).steps ≤ 14000000210*K ∧
      (prepare P p hGP).out.size ≤ 1122010*K ∧
      (prepare P p hGP).out.dag.arcCount ≤ 150000000*K := by
  let T := prepareSizedRayTerrain P p hGP
  let k := T.out.size
  let K := (n+1)*(n.log2+2)
  have hPos : 0 < K := Nat.mul_pos (by omega) (by omega)
  have hT : T.steps ≤ 200*K := prepareSizedRayTerrain_steps P p hGP
  by_cases hz : k = 0
  · change (prepareSizedRayTerrain P p hGP).out.size = 0 at hz
    rw [prepare_of_zero P p hGP hz]
    have hArcs : noArcs.arcCount = 0 := rfl
    change T.steps+8 ≤ 14000000210*K ∧ 2 ≤ 1122010*K ∧ noArcs.arcCount ≤ 150000000*K
    rw [hArcs]
    omega
  · change (prepareSizedRayTerrain P p hGP).out.size ≠ 0 at hz
    let f : Fin k := ⟨0,Nat.pos_of_ne_zero hz⟩
    let q := CutSchedule.TerrainSparse.prepareAnchor T.out.capped f T.out.vertices T.out.cliques
    have hS := prepareAnchor_steps T.out.capped f T.out.vertices T.out.cliques
    have hB := prepareAnchor_bounds T.out.capped f T.out.vertices T.out.cliques
    have hk : k ≤ n := (prepareSizedRayTerrain_size P p hGP).trans_le (rightVertex_card_le P p)
    have hn : n ≠ 0 := by have := p.isLt; omega
    have hLog : k.log2 ≤ n.log2 := (Nat.le_log2 hn).mpr ((Nat.log2_self_le hz).trans hk)
    have hCost : k*(k.log2+2) ≤ K := Nat.mul_le_mul (by omega) (by omega)
    change T.out.size*(T.out.size.log2+2) ≤ K at hCost
    change q.steps ≤ _ at hS
    change q.out.size ≤ _ ∧ q.out.dag.arcCount ≤ _ at hB
    rw [prepare_of_nonzero P p hGP hz]
    change T.steps+q.steps+8 ≤ 14000000210*K ∧
      q.out.size ≤ 1122010*K ∧ q.out.dag.arcCount ≤ 150000000*K
    exact ⟨by omega,by omega,by omega⟩

noncomputable def forOriginal (P : Input n) (hGP : GeneralPosition P)
    (memo : {Q : Input n // Q = sheared P}) (p : Fin n) : Counted (AnchorDAG (sheared P) p) :=
  let q := prepare memo.val p (memo.property.symm ▸ (generalPosition_sheared_iff P).mpr hGP)
  ⟨memo.property ▸ q.out,q.steps⟩

theorem forOriginal_unambiguous (P : Input n) (hGP : GeneralPosition P)
    (memo : {Q : Input n // Q = sheared P}) (p : Fin n) : (forOriginal P hGP memo p).out.Unambiguous := by
  rcases memo with ⟨Q,hQ⟩
  subst Q
  exact prepare_unambiguous _ _ _

theorem forOriginal_bounds (P : Input n) (hGP : GeneralPosition P)
    (memo : {Q : Input n // Q = sheared P}) (p : Fin n) :
    let K := (n+1)*(n.log2+2)
    (forOriginal P hGP memo p).steps ≤ 14000000210*K ∧
      (forOriginal P hGP memo p).out.size ≤ 1122010*K ∧
      (forOriginal P hGP memo p).out.dag.arcCount ≤ 150000000*K := by
  rcases memo with ⟨Q,hQ⟩
  subst Q
  exact prepare_bounds _ _ _

noncomputable def solve (P : Input n) (hGP : GeneralPosition P) : Counted (List (Fin n)) :=
  let memo := ShearStream.memoSheared P
  let out := EmptyDagSolve.solve P (forOriginal P hGP memo.out)
  ⟨out.out,memo.steps+out.steps⟩

theorem solve_optimal (P : Input n) (hGP : GeneralPosition P) : EmptyOptimal P (solve P hGP).out :=
  EmptyDagSolve.solve_optimal P hGP (forOriginal P hGP (ShearStream.memoSheared P).out)

attribute [local irreducible] forOriginal

theorem forOriginal_anchor_fee (P : Input n) (hGP : GeneralPosition P)
    (memo : {Q : Input n // Q = sheared P}) (p : Fin n) :
    let A := forOriginal P hGP memo p
    A.steps+30*A.out.size+12*A.out.dag.arcCount+2*n+19 ≤ 16000000000*((n+1)*(n.log2+2)) := by
  let K := (n+1)*(n.log2+2)
  let prep := forOriginal P hGP memo p
  obtain ⟨hP,hN,hE⟩ := forOriginal_bounds P hGP memo p
  change prep.steps ≤ 14000000210*K at hP
  change prep.out.size ≤ 1122010*K at hN
  change prep.out.dag.arcCount ≤ 150000000*K at hE
  have hn : n+1 ≤ K := Nat.le_mul_of_pos_right _ (by omega)
  change prep.steps+30*prep.out.size+12*prep.out.dag.arcCount+2*n+19 ≤ 16000000000*K
  omega

private theorem solve_with_fee (P : Input n) (hGP : GeneralPosition P)
    (prep : (p : Fin n) → Counted (AnchorDAG (sheared P) p)) (budget : ℕ)
    (hFee : ∀ p, (prep p).steps+30*(prep p).out.size+12*(prep p).out.dag.arcCount+2*n+19 ≤ budget) :
    (EmptyDagSolve.solve P prep).steps ≤ n*budget+2 := by
  have h := EmptyDagSolve.solve_steps P hGP prep
  let fee := fun p => (prep p).steps+30*(prep p).out.size+12*(prep p).out.dag.arcCount+2*n+19
  have hSum (xs : List (Fin n)) : (xs.map fee).sum ≤ xs.length*budget := by
    induction xs with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      exact (Nat.add_le_add (hFee a) ih).trans_eq (Nat.add_comm ..)
  have hAll := hSum (List.finRange n)
  simp only [List.length_finRange] at hAll
  exact h.trans (Nat.add_le_add_right hAll 2)

theorem solve_steps (P : Input n) (hGP : GeneralPosition P) :
    (solve P hGP).steps ≤ 64*n*n+16*n+32+n*(16000000000*((n+1)*(n.log2+2)))+2 := by
  let memo := ShearStream.memoSheared P
  let prep := forOriginal P hGP memo.out
  let K := (n+1)*(n.log2+2)
  let budget := 16000000000*K
  have hMemo : memo.steps = 64*n*n+16*n+32 := rfl
  change memo.steps+(EmptyDagSolve.solve P prep).steps ≤ _
  rw [← hMemo]
  exact (Nat.add_le_add_left (solve_with_fee P hGP prep budget (forOriginal_anchor_fee P hGP memo.out)) memo.steps).trans_eq
    (Nat.add_assoc _ _ _).symm

end ConvexLean.EmptySparseMeasured
