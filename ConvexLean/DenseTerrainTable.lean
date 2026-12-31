import ConvexLean.EmptyDenseSolve

/-! Explicitly sort the rightward terrain and tabulate visibility by
    scanning intervening vertices. The counts use the paper's real-RAM
    convention for individual real comparisons and arithmetic. -/
noncomputable section
namespace ConvexLean.EmptyDenseSolve

open Cost (Counted)
open CutDAGAdapter Projection
variable {n : ℕ}

def asRight (P : Input n) (p i : Fin n) : Option (RightVertex P p) :=
  if h : (P.pt p).1 < (P.pt i).1 then some ⟨i,h⟩ else none

def rightward (P : Input n) (p : Fin n) : List (RightVertex P p) :=
  (List.finRange n).filterMap (asRight P p)

theorem rightward_complete (P : Input n) (p : Fin n) (x : RightVertex P p) : x ∈ rightward P p :=
  List.mem_filterMap.mpr ⟨x.val, List.mem_finRange _, by simp [asRight, x.property]⟩

theorem rightward_nodup (P : Input n) (p : Fin n) : (rightward P p).Nodup := by
  apply List.Pairwise.filterMap (asRight P p) _ (List.nodup_finRange n)
  intro a b h u hu v hv he
  have hA : a = u.val := by unfold asRight at hu; split at hu <;> cases hu <;> rfl
  have hB : b = v.val := by unfold asRight at hv; split at hv <;> cases hv <;> rfl
  exact h (hA.trans (congrArg Subtype.val he |>.trans hB.symm))

def terrainLE (P : Input n) (p : Fin n) (a b : RightVertex P p) : Bool :=
  decide ((terrainPoint P p a).1 ≤ (terrainPoint P p b).1)

def sortTerrain (P : Input n) (p : Fin n) : Counted (List (RightVertex P p)) :=
  let s := Cost.sort (terrainLE P p) 32 (rightward P p)
  ⟨s.out, s.steps + 16*n + 8⟩

theorem sortTerrain_eq (P : Input n) (p : Fin n) (hGP : GeneralPosition P) :
    (sortTerrain P p).out = (List.finRange (Nat.card (RightVertex P p))).map (terrainIndex P p hGP) := by
  let e := (terrainIndex P p hGP).toEquiv
  let ys := (List.finRange (Nat.card (RightVertex P p))).map e
  have hn : (sortTerrain P p).out.Nodup :=
    ((Cost.sort_perm (terrainLE P p) 32 (rightward P p)).nodup_iff).mpr (rightward_nodup P p)
  have hY : ys.Nodup := (List.nodup_finRange _).map e.injective
  have hSet : (sortTerrain P p).out.toFinset = ys.toFinset := by
    ext v
    rw [List.mem_toFinset, List.mem_toFinset]
    constructor
    · intro h
      exact List.mem_map.mpr ⟨e.symm v, List.mem_finRange _, e.apply_symm_apply v⟩
    · intro h
      exact (Cost.sort_perm (terrainLE P p) 32 (rightward P p)).mem_iff.mpr (rightward_complete P p v)
  apply List.Perm.eq_of_pairwise (le := fun a b => (terrainPoint P p a).1 ≤ (terrainPoint P p b).1)
  · intro a b ha hb hAB hBA
    exact terrainSlope_injective hGP (le_antisymm hAB hBA)
  · have hSort := Cost.sort_pairwise (terrainLE P p) 32 (rightward P p)
      (fun a b c h1 h2 => decide_eq_true ((of_decide_eq_true h1).trans (of_decide_eq_true h2)))
      (by intro a b; simp only [terrainLE, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
    exact hSort.imp fun h => of_decide_eq_true h
  · rw [List.pairwise_map]
    exact (List.pairwise_lt_finRange _).imp fun h => ((terrainIndex_lt P p hGP).mpr h).le
  · exact List.perm_of_nodup_nodup_toFinset_eq hn hY hSet

theorem sortTerrain_steps (P : Input n) (p : Fin n) : (sortTerrain P p).steps ≤ 160 * (n+2) ^ 2 := by
  have hLen : (rightward P p).length ≤ n := by
    simpa only [rightward, List.length_finRange] using List.length_filterMap_le (asRight P p) (List.finRange n)
  have h := Cost.sort_steps_log (terrainLE P p) 32 (rightward P p)
  have hLog : (rightward P p).length.log2 + 2 ≤ n+2 := by
    have := Nat.log2_le_self (n := (rightward P p).length)
    omega
  have hMax : max 1 (rightward P p).length ≤ n+2 := max_le (by omega) (by omega)
  have hMul := Nat.mul_le_mul (Nat.mul_le_mul_left 128 hLog) hMax
  have hB : (Cost.sort (terrainLE P p) 32 (rightward P p)).steps ≤ 128 * (n+2)^2 := by
    apply h.trans
    simpa [Nat.pow_two, Nat.mul_assoc, Nat.add_assoc] using hMul
  have hN : n ≤ (n+2)^2 := by
    rw [Nat.pow_two]
    exact (show n ≤ n+2 by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hP : 1 ≤ (n+2)^2 := Nat.succ_le_of_lt (Nat.pow_pos (by omega))
  change (Cost.sort (terrainLE P p) 32 (rightward P p)).steps + 16*n + 8 ≤ _
  omega

def visibleTest (P : Input n) (p : Fin n) (a b : RightVertex P p) : Bool :=
  let A := terrainPoint P p a
  let B := terrainPoint P p b
  decide (A.1 < B.1) && (List.finRange n).all (fun i =>
    match asRight P p i with
    | none => true
    | some z =>
      let Z := terrainPoint P p z
      decide (A.1 < Z.1 → Z.1 < B.1 → Z.2 < height A B Z.1))

theorem visibleTest_eq (P : Input n) (p : Fin n) (a b : RightVertex P p) :
    visibleTest P p a b = true ↔ Visible P p a b := by
  simp only [visibleTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange, true_implies, Visible]
  constructor
  · rintro ⟨h,hAll⟩
    exact ⟨h, fun z => by simpa only [asRight, dite_eq_left z.property, decide_eq_true_eq] using hAll z.val⟩
  · rintro ⟨h,hAll⟩
    refine ⟨h, fun z => ?_⟩
    by_cases hz : (P.pt p).1 < (P.pt z).1
    · simpa only [asRight, dite_eq_left hz, decide_eq_true_eq] using hAll ⟨z,hz⟩
    · simp [asRight, hz]

def visibilityTable (P : Input n) (p : Fin n) (verts : Array (RightVertex P p)) :
    Counted (Array (Array Bool)) :=
  let table := Array.ofFn (fun a : Fin verts.size =>
    Array.ofFn (fun b : Fin verts.size => visibleTest P p verts[a.val] verts[b.val]))
  ⟨table, (160*n+32)*verts.size*verts.size + 16*verts.size + 8⟩

theorem visibilityTable_get (P : Input n) (p : Fin n) (verts : Array (RightVertex P p))
    {a b : ℕ} (ha : a < verts.size) (hb : b < verts.size) :
    ((visibilityTable P p verts).out.getD a #[]).getD b false = visibleTest P p verts[a] verts[b] := by
  simp [visibilityTable, Array.getD, ha, hb]

end ConvexLean.EmptyDenseSolve
