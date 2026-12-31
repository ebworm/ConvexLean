import ConvexLean.DenseTerrainTable

/-! Measured dense preparation. Visibility is computed once per pair and
    the contracted successor rows and emissions are stored before the
    longest-path pass. -/
noncomputable section
namespace ConvexLean.EmptyDenseSolve

open Cost (Counted)
open CutDAGAdapter Projection EmptyDagSolve
variable {n : ℕ}

private theorem indexed_eq {m : ℕ} {A B : DagDP.Indexed m} (he : A.successors = B.successors) : A = B := by
  cases A
  cases B
  cases he
  rfl

private theorem with_array_read {P : Input n} {p : Fin n} (hGP : GeneralPosition P)
    {i : Fin (Nat.card (RightVertex P p))} : (sortTerrain P p).out.toArray[i.val]'(by
        rw [List.size_toArray, sortTerrain_eq P p hGP, List.length_map, List.length_finRange]
        exact i.isLt) = terrainIndex P p hGP i := by
  simp only [List.getElem_toArray]
  have h := sortTerrain_eq P p hGP
  simp only [h, List.getElem_map, List.getElem_finRange]
  congr 1

def prepareMeasured (P : Input n) (p : Fin n) (hGP : GeneralPosition P) : Counted (AnchorDAG P p) := by
  let k := Nat.card (RightVertex P p)
  let m := 1 + (k * (k+1) + 1)
  let sorted := sortTerrain P p
  let verts := sorted.out.toArray
  have hSize : verts.size = k := by simp [verts, sorted, k, sortTerrain_eq P p hGP]
  let atVertex := fun i : Fin k => verts[i.val]'(hSize.symm ▸ i.isLt)
  have hVertex (a : Fin k) : atVertex a = terrainIndex P p hGP a := with_array_read hGP
  let visibility := visibilityTable P p verts
  let edge := fun (a b : Fin k) => ((visibility.out.getD a.val #[]).getD b.val false)
  have hEdge (a b : Fin k) : edge a b = true ↔ (rankedTerrain P p hGP).edge a b := by
    change ((visibility.out.getD a.val #[]).getD b.val false) = true ↔ _
    rw [visibilityTable_get P p verts (hSize.symm ▸ a.isLt) (hSize.symm ▸ b.isLt), visibleTest_eq]
    change Visible P p (atVertex a) (atVertex b) ↔ _
    rw [hVertex, hVertex]
    rfl
  let g := (singletonPorts (rankedTerrain P p hGP)).groups
  let order := (nodeCode k).symm
  let test := fun a b : Fin m => denseCandidate edge (order a) (order b)
  have hTest (a b : Fin m) : test a b = true ↔ PolygonStep g (order a) (order b) := by
    have h := denseCandidate_spec (rankedTerrain P p hGP) edge hEdge (order a) (order b)
    simpa only [test, g, singletonGroups_eq] using h
  have hAdvance {a b : Fin m} (h : test a b = true) : a < b := by
    have h' := nodeCode_advances g ((hTest a b).mp h)
    change nodeCode k (order a) < nodeCode k (order b) at h'
    simpa [order] using h'
  let adj := materialized test hAdvance 64
  let ref := prepareAnchorDense P p hGP
  have hDag : adj.out = ref.dag := by
    apply indexed_eq
    funext a
    rw [materialized_successors]
    classical
    change (List.finRange m).filter (test a) = (List.finRange m).filter
      (fun b => decide (PolygonStep g (order a) (order b)))
    apply List.filter_congr
    intro b hb
    exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using hTest a b)
  let emissions := Array.ofFn fun a : Fin m => (CliquePrefix.Node.label (order a)).map atVertex
  let emit := fun a : Fin m => emissions[a.val]'(by simp [emissions])
  have hEmit : emit = ref.emit := by
    funext a
    change emissions[a.val]'(by simp [emissions]) = _
    change ((Array.ofFn fun a : Fin m => (CliquePrefix.Node.label (order a)).map atVertex)[a.val]'(by simp)) = _
    rw [Array.getElem_ofFn]
    change (CliquePrefix.Node.label (order a)).map atVertex = _
    have hv : atVertex = fun a => terrainIndex P p hGP a := funext hVertex
    rw [hv]
    rfl
  let result : AnchorDAG P p := ⟨m,adj.out,ref.source,ref.target,emit,by rw [hDag,hEmit]; exact ref.language⟩
  exact ⟨result, sorted.steps + 4 * verts.size + visibility.steps + adj.steps + 16 * m + 12⟩

theorem prepareMeasured_size (P : Input n) (p : Fin n) (hGP : GeneralPosition P) :
    (prepareMeasured P p hGP).out.size ≤ maxNodes n := by
  exact dense_anchor_size_le hGP

theorem prepareMeasured_steps (P : Input n) (p : Fin n) (hGP : GeneralPosition P) :
    (prepareMeasured P p hGP).steps ≤ 1000 * (n+2)^4 := by
  let k := Nat.card (RightVertex P p)
  let m := 1 + (k * (k+1) + 1)
  have hK : k ≤ n := by
    classical
    letI := Fintype.ofFinite (RightVertex P p)
    rw [show k = Fintype.card (RightVertex P p) from Nat.card_eq_fintype_card]
    simpa using Fintype.card_le_of_injective Subtype.val
      (Subtype.val_injective : Function.Injective (Subtype.val : RightVertex P p → Fin n))
  have hS : (sortTerrain P p).out.toArray.size = k := by
    simp [k, sortTerrain_eq P p hGP]
  change (sortTerrain P p).steps + 4 * (sortTerrain P p).out.toArray.size +
    ((160*n+32)*(sortTerrain P p).out.toArray.size*(sortTerrain P p).out.toArray.size +
      16*(sortTerrain P p).out.toArray.size + 8) + ((64+8)*m*m + 16*m + 8) + 16*m + 12 ≤ _
  rw [hS]
  let b := n+2
  have hKb : k ≤ b := by omega
  have hMb : m ≤ b^2 := by
    have hm : m ≤ n*(n+1)+2 := dense_anchor_size_le (P := P) (p := p) hGP
    have he : b^2 = n*(n+1) + (3*n+4) := by dsimp [b]; ring
    rw [he]
    omega
  have hPow (h j : ℕ) (hh : h ≤ j) : b^h ≤ b^j := Nat.pow_le_pow_right (by omega) hh
  have hC : 160*n+32 ≤ 160*b := by omega
  have hVis := Nat.mul_le_mul (Nat.mul_le_mul hC hKb) hKb
  have hDag := Nat.mul_le_mul (Nat.mul_le_mul_left 72 hMb) hMb
  have hSrt := sortTerrain_steps P p
  have hVis' : (160*n+32)*k*k ≤ 160*b^3 := hVis.trans_eq (by ring)
  have hDag' : 72*m*m ≤ 72*b^4 := hDag.trans_eq (by ring)
  have hB := hPow 1 4 (by decide)
  have hB2 := hPow 2 4 (by decide)
  have hB3 := hPow 3 4 (by decide)
  have hB0 := hPow 0 4 (by decide)
  change (sortTerrain P p).steps ≤ 160 * b^2 at hSrt
  change (sortTerrain P p).steps + 4*k + ((160*n+32)*k*k + 16*k + 8) +
    (72*m*m + 16*m + 8) + 16*m + 12 ≤ 1000 * b^4
  calc
    _ ≤ 160*b^2 + 4*b + (160*b^3 + 16*b + 8) + (72*b^4 + 16*b^2 + 8) + 16*b^2 + 12 := by omega
    _ ≤ _ := by
      simp only [Nat.pow_zero, Nat.pow_one] at hB0 hB
      omega

private theorem input_eq {P Q : Input n} (h : P.pt = Q.pt) : P = Q := by cases P; cases Q; cases h; rfl

def memoSheared (P : Input n) : Counted {Q : Input n // Q = sheared P} :=
  let c := shearCoefficient P
  let pts := Array.ofFn fun i : Fin n => shear c (P.pt i)
  let pt := fun i : Fin n => pts[i.val]'(by simp [pts])
  have he : pt = (sheared P).pt := funext fun i => by simp [pt, pts, c, sheared]
  let Q : Input n := ⟨pt, he.symm ▸ (sheared P).distinct⟩
  ⟨⟨Q, input_eq he⟩, 64*n*n + 16*n + 32⟩

def preparedForOriginal (P : Input n) (hGP : GeneralPosition P) (memo : {Q : Input n // Q = sheared P})
    (p : Fin n) : Counted (AnchorDAG (sheared P) p) :=
  let prepared := prepareMeasured memo.val p (memo.property.symm ▸ (generalPosition_sheared_iff P).mpr hGP)
  ⟨memo.property ▸ prepared.out, prepared.steps⟩

theorem preparedForOriginal_size (P : Input n) (hGP : GeneralPosition P) (memo : {Q : Input n // Q = sheared P})
    (p : Fin n) : (preparedForOriginal P hGP memo p).out.size ≤ maxNodes n := by
  rcases memo with ⟨Q,hQ⟩
  subst Q
  exact prepareMeasured_size _ _ _

def solveMeasured (P : Input n) (hGP : GeneralPosition P) : Counted (List (Fin n)) :=
  let memo := memoSheared P
  let best := EmptyDagSolve.solve P (preparedForOriginal P hGP memo.out)
  ⟨best.out, memo.steps + best.steps⟩

theorem solveMeasured_optimal (P : Input n) (hGP : GeneralPosition P) : EmptyOptimal P (solveMeasured P hGP).out :=
  EmptyDagSolve.solve_optimal P hGP (preparedForOriginal P hGP (memoSheared P).out)

theorem solveMeasured_steps (P : Input n) (hGP : GeneralPosition P) :
    (solveMeasured P hGP).steps ≤ 64*n*n + 16*n + 32 +
      n * (1000 * (n+2)^4 + anchorPathBudget n) + 2 := by
  let memo := memoSheared P
  let prepared := preparedForOriginal P hGP memo.out
  let B := 1000 * (n+2)^4 + anchorPathBudget n
  have h := EmptyDagSolve.solve_steps P hGP prepared
  have hEach (p : Fin n) : (prepared p).steps + 30*(prepared p).out.size +
      12*(prepared p).out.dag.arcCount + 2*n + 19 ≤ B := by
    have hQ : GeneralPosition memo.out.val := memo.out.property.symm ▸ (generalPosition_sheared_iff P).mpr hGP
    have hS : (prepared p).steps ≤ 1000 * (n+2)^4 := prepareMeasured_steps memo.out.val p hQ
    have hM : (prepared p).out.size ≤ maxNodes n := preparedForOriginal_size P hGP memo.out p
    have hArc := (arcCount_le_square (prepared p).out.dag).trans (Nat.mul_le_mul hM hM)
    unfold B anchorPathBudget
    omega
  let fee := fun p => (prepared p).steps + 30*(prepared p).out.size +
      12*(prepared p).out.dag.arcCount + 2*n + 19
  have hSum (xs : List (Fin n)) : (xs.map fee).sum ≤ xs.length * B := by
    induction xs with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      exact (Nat.add_le_add (hEach a) ih).trans_eq (Nat.add_comm ..)
  have hAll := hSum (List.finRange n)
  simp only [List.length_finRange] at hAll
  exact Nat.add_le_add_left (h.trans (Nat.add_le_add_right hAll 2)) memo.steps

end ConvexLean.EmptyDenseSolve
