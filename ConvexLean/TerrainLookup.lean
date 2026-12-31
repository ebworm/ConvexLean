import ConvexLean.DenseTerrainTable

/-! The inverse angular rank lookup, filled while traversing the measured
sorted terrain. The original index is the address of each rank. -/

noncomputable section

namespace ConvexLean.Projection

open Cost (Counted)
open EmptyDenseSolve (sortTerrain sortTerrain_eq)
open CutDAGAdapter (terrainIndex)

variable {n : Nat} {P : Input n} {p : Fin n}

private def placeRanks (start : Nat) : List (RightVertex P p) → Array Nat → Counted (Array Nat)
  | [], acc => ⟨acc, 4⟩
  | x :: xs, acc =>
    let next := placeRanks (start + 1) xs (acc.modify x.val.val (fun _ => start))
    ⟨next.out, next.steps + 12⟩

private theorem placeRanks_size (start : Nat) (xs : List (RightVertex P p)) (acc : Array Nat) :
    (placeRanks start xs acc).out.size = acc.size := by
  induction xs generalizing start acc with
  | nil => rfl
  | cons a xs ih => simp [placeRanks, ih]

private theorem placeRanks_steps (start : Nat) (xs : List (RightVertex P p)) (acc : Array Nat) :
    (placeRanks start xs acc).steps = 12 * xs.length + 4 := by
  induction xs generalizing start acc with
  | nil => rfl
  | cons a xs ih => simp [placeRanks, ih, Nat.mul_succ]

private theorem rankWrite (acc : Array Nat) (x : Fin n) (i : Nat) {u : Nat} (hu : u < acc.size) :
    (acc.modify x.val (fun _ => i)).getD u 0 = if u = x.val then i else acc.getD u 0 := by
  have h' : u < (acc.modify x.val (fun _ => i)).size := by simpa using hu
  rw [← Array.getElem_eq_getD (h := h'), ← Array.getElem_eq_getD (h := hu), Array.getElem_modify]
  split <;> simp_all [eq_comm]

private theorem placeRanks_get_other (start : Nat) (xs : List (RightVertex P p)) (acc : Array Nat)
    {u : Fin n} (hu : u.val < acc.size) (hNot : u ∉ xs.map Subtype.val) :
    (placeRanks start xs acc).out.getD u.val 0 = acc.getD u.val 0 := by
  induction xs generalizing start acc with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hNot
    let next := acc.modify a.val.val (fun _ => start)
    have hu' : u.val < next.size := by simpa [next] using hu
    change (placeRanks (start + 1) xs next).out.getD u.val 0 = _
    rw [ih (start + 1) next hu' hNot.2, rankWrite acc a.val start hu,
      ite_eq_right (fun h => hNot.1 (Fin.ext h))]

private theorem placeRanks_get (start : Nat) (xs : List (RightVertex P p)) (acc : Array Nat)
    (hFull : n ≤ acc.size) (hNo : (xs.map Subtype.val).Nodup) (i : Fin xs.length) :
    (placeRanks start xs acc).out.getD xs[i.val].val.val 0 = start + i.val := by
  induction xs generalizing start acc with
  | nil => exact Fin.elim0 i
  | cons a xs ih =>
    obtain ⟨hi, hNoTail⟩ := List.nodup_cons.mp hNo
    let next := acc.modify a.val.val (fun _ => start)
    have hNext : n ≤ next.size := by simpa [next] using hFull
    have hA : a.val.val < acc.size := a.val.isLt.trans_le hFull
    cases i with
    | mk i hiLt =>
      cases i with
      | zero =>
        have hA' : a.val.val < next.size := a.val.isLt.trans_le hNext
        change (placeRanks (start + 1) xs next).out.getD a.val.val 0 = start + 0
        rw [placeRanks_get_other _ _ _ hA' hi, rankWrite acc a.val start hA]
        simp
      | succ i =>
        have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hiLt
        exact (ih (start + 1) next hNext hNoTail ⟨i, hi'⟩).trans (by
          change start + 1 + i = start + (i + 1)
          omega)

def rankLookup (P : Input n) (p : Fin n) : Counted (Array Nat) :=
  let ordered := sortTerrain P p
  let ranks := placeRanks 0 ordered.out (Array.replicate n 0)
  ⟨ranks.out, ordered.steps + ranks.steps + 4 * n + 4⟩

theorem rankLookup_get (P : Input n) (p : Fin n) (hGP : GeneralPosition P)
    (i : Fin (Nat.card (RightVertex P p))) :
    (rankLookup P p).out.getD (terrainIndex P p hGP i).val.val 0 = i.val := by
  let xs := (List.finRange (Nat.card (RightVertex P p))).map (terrainIndex P p hGP)
  have hNo : (xs.map Subtype.val).Nodup := by
    exact ((List.nodup_finRange _).map (terrainIndex P p hGP).toEquiv.injective).map Subtype.val_injective
  have hi : i.val < xs.length := by simpa [xs] using i.isLt
  have hRead : xs[i.val] = terrainIndex P p hGP i := by
    simp only [xs, List.getElem_map, List.getElem_finRange]
    exact congrArg (terrainIndex P p hGP).toEquiv (Fin.ext rfl)
  have h := placeRanks_get 0 xs (Array.replicate n 0) (by simp) hNo ⟨i.val, hi⟩
  change (placeRanks 0 (sortTerrain P p).out (Array.replicate n 0)).out.getD _ 0 = _
  rw [sortTerrain_eq P p hGP]
  simpa [hRead] using h

theorem rankLookup_steps (P : Input n) (p : Fin n) :
    (rankLookup P p).steps ≤ (sortTerrain P p).steps + 16 * n + 8 := by
  have hLen : (sortTerrain P p).out.length ≤ n := by
    have hSort := Cost.sort_perm (EmptyDenseSolve.terrainLE P p) 32 (EmptyDenseSolve.rightward P p)
    change (Cost.sort (EmptyDenseSolve.terrainLE P p) 32 (EmptyDenseSolve.rightward P p)).out.length ≤ n
    rw [hSort.length_eq]
    simpa [EmptyDenseSolve.rightward] using
      List.length_filterMap_le (EmptyDenseSolve.asRight P p) (List.finRange n)
  simp only [rankLookup, placeRanks_steps]
  omega

theorem rankLookup_steps_log (P : Input n) (p : Fin n) :
    (rankLookup P p).steps ≤ 128 * (n.log2 + 2) * max 1 n + 32 * n + 16 := by
  let xs := EmptyDenseSolve.rightward P p
  have hLen : xs.length ≤ n := by
    simpa [xs, EmptyDenseSolve.rightward] using
      List.length_filterMap_le (EmptyDenseSolve.asRight P p) (List.finRange n)
  have hLog : xs.length.log2 ≤ n.log2 := by
    by_cases h : xs.length = 0
    · simp [h]
    · have hN : n ≠ 0 := by omega
      exact (Nat.le_log2 hN).mpr ((Nat.log2_self_le h).trans hLen)
  have hMax : max 1 xs.length ≤ max 1 n := max_le_max_left 1 hLen
  have hCost := Cost.sort_steps_log (EmptyDenseSolve.terrainLE P p) 32 xs
  have hProduct := Nat.mul_le_mul (Nat.mul_le_mul_left 128 (Nat.add_le_add_right hLog 2)) hMax
  have hSortCost : (sortTerrain P p).steps ≤ 128 * (n.log2 + 2) * max 1 n + 16 * n + 8 := by
    exact Nat.add_le_add_right (Nat.add_le_add_right (hCost.trans hProduct) _) _
  exact (rankLookup_steps P p).trans (by omega)

end ConvexLean.Projection
