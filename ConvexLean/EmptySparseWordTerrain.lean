import ConvexLean.EmptySparseWords

/-! Build the terrain order from integer coordinate formulas. The resulting
list contains only original input indices. -/

namespace ConvexLean.EmptySparseWords

open Cost (Counted)
open GeometricWordSize Projection

variable {n : ℕ}

def rightwardWord (d : Coordinates n) (p : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun i => (compareRun d (.shearedX p) (.shearedX i)).out

private def orderedWord (d : Coordinates n) (p a b : Fin n) : Bool :=
  (compareLERun d (.x false p a) (.x false p b)).out

def sortTerrainWord (d : Coordinates n) (p : Fin n) : Counted (List (Fin n)) :=
  let ordered := Cost.sort (orderedWord d p) 1179641 (rightwardWord d p)
  ⟨ordered.out, ordered.steps + 1179660 * n + 8⟩

theorem sortTerrainWord_steps (d : Coordinates n) (p : Fin n) :
    (sortTerrainWord d p).steps ≤ 2359420 * ((n + 1) * (n.log2 + 2)) := by
  let xs := rightwardWord d p
  have hLen : xs.length ≤ n := by
    simp only [xs, rightwardWord]
    simpa using List.length_filter_le _ (List.finRange n)
  have hLog : xs.length.log2 ≤ n.log2 := by
    by_cases hz : xs.length = 0
    · simp [hz]
    · exact (Nat.le_log2 (by omega : n ≠ 0)).mpr ((Nat.log2_self_le hz).trans hLen)
  have hSort := Cost.sort_steps_log (orderedWord d p) 1179641 xs
  have hMul : ((1179641 + 96) * (xs.length.log2 + 2)) * max 1 xs.length ≤
      1179737 * ((n + 1) * (n.log2 + 2)) := by
    calc
      _ ≤ (1179737 * (n.log2 + 2)) * (n + 1) := by
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (max_le (by omega) (by omega))
      _ = _ := by ac_rfl
  have hn : n + 1 ≤ (n + 1) * (n.log2 + 2) := Nat.le_mul_of_pos_right _ (by omega)
  change (Cost.sort (orderedWord d p) 1179641 xs).steps + 1179660 * n + 8 ≤ _
  omega

private theorem rightwardWord_mem (P : Input n) (d : Coordinates n) (hd : d.Realizes P)
    (p i : Fin n) :
    i ∈ rightwardWord d p ↔ ((sheared P).pt p).1 < ((sheared P).pt i).1 := by
  simp only [rightwardWord, List.mem_filter, List.mem_finRange, true_and, compareRun_spec]
  change ((fixedPoint p).1).value d < ((fixedPoint i).1).value d ↔ _
  rw [← show ((fixedPoint p).value d).1 = ((fixedPoint p).1).value d from rfl,
    ← show ((fixedPoint i).value d).1 = ((fixedPoint i).1).value d from rfl,
    fixedPoint_value d P hd, fixedPoint_value d P hd]

private theorem orderedWord_spec (P : Input n) (d : Coordinates n) (hd : d.Realizes P)
    (p a b : Fin n) :
    orderedWord d p a b = true ↔
      (project ((sheared P).pt p) ((sheared P).pt a)).1 ≤
        (project ((sheared P).pt p) ((sheared P).pt b)).1 := by
  rw [orderedWord, compareLERun_spec]
  change ((projected p a).value d).1 ≤ ((projected p b).value d).1 ↔ _
  rw [projected_value d P hd, projected_value d P hd]

set_option maxHeartbeats 500000 in
theorem sortTerrainWord_out (P : Input n) (d : Coordinates n) (hd : d.Realizes P)
    (p : Fin n) (hGP : GeneralPosition (sheared P)) :
    (sortTerrainWord d p).out =
      (EmptyDenseSolve.sortTerrain (sheared P) p).out.map Subtype.val := by
  let Q := sheared P
  let word := (sortTerrainWord d p).out
  let real := (EmptyDenseSolve.sortTerrain Q p).out
  let key (a : Fin n) := (project (Q.pt p) (Q.pt a)).1
  have hPerm := Cost.sort_perm (orderedWord d p) 1179641 (rightwardWord d p)
  have hWord (v : Fin n) : v ∈ word ↔ (Q.pt p).1 < (Q.pt v).1 :=
    hPerm.mem_iff.trans (rightwardWord_mem P d hd p v)
  have hReal (v : Fin n) : v ∈ real.map Subtype.val ↔ (Q.pt p).1 < (Q.pt v).1 := by
    constructor
    · intro hv
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
      exact u.property
    · intro hv
      refine List.mem_map.mpr ⟨⟨v, hv⟩, ?_, rfl⟩
      exact (Cost.sort_perm (EmptyDenseSolve.terrainLE Q p) 32 (EmptyDenseSolve.rightward Q p)).mem_iff.mpr
        (EmptyDenseSolve.rightward_complete Q p _)
  apply List.Perm.eq_of_pairwise (le := fun a b => key a ≤ key b)
  · intro a b ha hb hAB hBA
    have ea : key a = key b := le_antisymm hAB hBA
    let u : RightVertex Q p := ⟨a, (hWord a).mp ha⟩
    let v : RightVertex Q p := ⟨b, (hReal b).mp hb⟩
    have eq : u = v := terrainSlope_injective hGP ea
    exact congrArg Subtype.val eq
  · have hSort := Cost.sort_pairwise (orderedWord d p) 1179641 (rightwardWord d p)
      (fun a b c hab hbc => (orderedWord_spec P d hd p a c).mpr
        (((orderedWord_spec P d hd p a b).mp hab).trans ((orderedWord_spec P d hd p b c).mp hbc)))
      (fun a b => by
        simpa only [Bool.or_eq_true] using (le_total (key a) (key b)).imp
          (orderedWord_spec P d hd p a b).mpr (orderedWord_spec P d hd p b a).mpr)
    exact hSort.imp fun h => (orderedWord_spec P d hd p _ _).mp h
  · change (real.map Subtype.val).Pairwise (fun a b => key a ≤ key b)
    rw [List.pairwise_map]
    have hSort := Cost.sort_pairwise (EmptyDenseSolve.terrainLE Q p) 32 (EmptyDenseSolve.rightward Q p)
      (fun _ _ _ h1 h2 => decide_eq_true ((of_decide_eq_true h1).trans (of_decide_eq_true h2)))
      (fun a b => by simp only [EmptyDenseSolve.terrainLE, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
    exact hSort.imp fun h => of_decide_eq_true h
  · have hn := hPerm.nodup_iff.mpr ((List.nodup_finRange n).filter _)
    have hr := (Cost.sort_perm (EmptyDenseSolve.terrainLE Q p) 32 (EmptyDenseSolve.rightward Q p)).nodup_iff.mpr
      (EmptyDenseSolve.rightward_nodup Q p)
    apply List.perm_of_nodup_nodup_toFinset_eq hn (hr.map Subtype.val_injective)
    ext v
    change v ∈ word.toFinset ↔ v ∈ (real.map Subtype.val).toFinset
    rw [List.mem_toFinset, List.mem_toFinset, hWord v, hReal v]

end ConvexLean.EmptySparseWords
