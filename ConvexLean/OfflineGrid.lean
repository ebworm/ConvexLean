import ConvexLean.OfflineTimeTree

/-! The number of stored blocks in the time tree is the occupied-cell
    count of the same operations at their original times. -/
namespace ConvexLean.CutSchedule.OfflineTimeTree

open OccupiedCells
open scoped BigOperators

def marks (atTime : ℕ → Option Operation) (base H : ℕ) : List Mark :=
  (List.range (2 ^ H)).flatMap fun i => (keysAt (atTime (base + i))).map fun key => (i,key)

private theorem cells_mem (atTime : ℕ → Option Operation) (base H width : ℕ) (a b : ℕ) :
    (a,b) ∈ cells width (marks atTime base H) ↔
      ∃ i < 2 ^ H, ∃ key ∈ keysAt (atTime (base+i)), i / width = a ∧ key / width = b := by
  simp only [cells, List.mem_toFinset, List.mem_map, marks, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨p, ⟨i, hi, key, hk, rfl⟩, h⟩
    exact ⟨i, hi, key, hk, congrArg Prod.fst h, congrArg Prod.snd h⟩
  · rintro ⟨i, hi, key, hk, ht, hy⟩
    exact ⟨(i,key), ⟨i, hi, key, hk, rfl⟩, Prod.ext ht hy⟩

private theorem root_scale (atTime : ℕ → Option Operation) (base H : ℕ) :
    scaleCells H 0 (marks atTime base H) = (build atTime base H).out.keys.length := by
  let t := (build atTime base H).out
  have he : cells (2 ^ H) (marks atTime base H) = t.keys.toFinset.image (fun j => (0,j)) := by
    ext p
    obtain ⟨a,b⟩ := p
    rw [cells_mem, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, key, hk, hA, hB⟩
      have ha : a = 0 := hA.symm.trans (Nat.div_eq_of_lt hi)
      have hHere : Occupied atTime base H b := ⟨base+i, by omega, by omega, key, hk, hB⟩
      exact ⟨b, List.mem_toFinset.mpr ((build_keys atTime base H b).mpr hHere), Prod.ext ha.symm rfl⟩
    · rintro ⟨j, hj, he⟩
      have hA : a = 0 := (congrArg Prod.fst he).symm
      have hB : b = j := (congrArg Prod.snd he).symm
      subst a b
      obtain ⟨i, hLo, hHi, key, hk, hB⟩ := (build_keys atTime base H j).mp (List.mem_toFinset.mp hj)
      have hi : i - base < 2 ^ H := by omega
      exact ⟨i-base, hi, key, by simpa [Nat.add_sub_of_le hLo, Nat.add_comm] using hk,
        Nat.div_eq_of_lt hi, hB⟩
  change (cells (2 ^ H) (marks atTime base H)).card = t.keys.length
  rw [he, Finset.card_image_of_injective _ (fun _ _ he => congrArg Prod.snd he)]
  exact List.toFinset_card_of_nodup ((build_order atTime base H).imp fun h => h.ne)

private theorem cells_split (atTime : ℕ → Option Operation) (base H w : ℕ) (hw : w ≤ H) :
    (cells (2 ^ w) (marks atTime base (H+1))).card =
      (cells (2 ^ w) (marks atTime base H)).card + (cells (2 ^ w) (marks atTime (base + 2 ^ H) H)).card := by
  let u := (2 : ℕ) ^ w
  let B := (2 : ℕ) ^ (H-w)
  let left := cells u (marks atTime base H)
  let right := cells u (marks atTime (base + 2 ^ H) H)
  let shift : Mark → Mark := fun p => (p.1 + B, p.2)
  have hu : 0 < u := Nat.pow_pos (by decide)
  have hWidth : B * u = 2 ^ H := by
    dsimp [B,u]
    rw [← Nat.pow_add, Nat.sub_add_cancel hw]
  have hShift (i : ℕ) : (2 ^ H + i) / u = i / u + B := by
    rw [Nat.add_comm, ← hWidth, Nat.add_mul_div_right _ _ hu]
  have he : cells u (marks atTime base (H+1)) = left ∪ right.image shift := by
    ext p
    obtain ⟨a,b⟩ := p
    change (a,b) ∈ cells u (marks atTime base (H+1)) ↔
      (a,b) ∈ cells u (marks atTime base H) ∪ (cells u (marks atTime (base+2^H) H)).image shift
    rw [cells_mem, Finset.mem_union, cells_mem, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, key, hk, ht, hy⟩
      by_cases hLeft : i < 2 ^ H
      · exact Or.inl ⟨i, hLeft, key, hk, ht, hy⟩
      · have hj : i - 2 ^ H < 2 ^ H := by rw [Nat.pow_succ] at hi; omega
        have hPos : i = 2 ^ H + (i - 2 ^ H) := by omega
        refine Or.inr ⟨((i - 2 ^ H) / u,b), (cells_mem _ _ _ _ _ _).mpr ⟨i-2^H, hj, key, ?_, rfl, hy⟩, ?_⟩
        · rwa [Nat.add_assoc, ← hPos]
        · rw [hPos, hShift] at ht
          exact Prod.ext ht rfl
    · rintro (⟨i, hi, key, hk, ht, hy⟩ | ⟨⟨a',b'⟩, hp, hEq⟩)
      · exact ⟨i, by rw [Nat.pow_succ]; omega, key, hk, ht, hy⟩
      · obtain ⟨i, hi, key, hk, ht, hy⟩ := (cells_mem _ _ _ _ _ _).mp hp
        refine ⟨2 ^ H + i, by rw [Nat.pow_succ]; omega, key, ?_, ?_, ?_⟩
        · simpa only [← Nat.add_assoc] using hk
        · rw [hShift, ht]
          exact congrArg Prod.fst hEq
        · exact hy.trans (congrArg Prod.snd hEq)
  have hd : Disjoint left (right.image shift) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨a,b⟩ hL hR
    obtain ⟨i, hi, key, hk, ht, hy⟩ := (cells_mem _ _ _ _ _ _).mp hL
    have ha : a < B := by
      rw [← ht]
      exact (Nat.div_lt_iff_lt_mul hu).mpr (hWidth ▸ hi)
    obtain ⟨⟨a',b'⟩, _, he⟩ := Finset.mem_image.mp hR
    have hShift' : a' + B = a := congrArg Prod.fst he
    omega
  have hInj : Function.Injective shift := by
    intro a b h
    exact Prod.ext (Nat.add_right_cancel (congrArg Prod.fst h)) (show (shift a).2 = (shift b).2 from congrArg Prod.snd h)
  change (cells u (marks atTime base (H+1))).card = left.card + right.card
  rw [he, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ hInj]

theorem q_eq_total (atTime : ℕ → Option Operation) (base H : ℕ) :
    (build atTime base H).out.q = total H (marks atTime base H) := by
  induction H generalizing base with
  | zero => simpa [build, Tree.q, Tree.keys, total, Finset.sum_range_succ] using (root_scale atTime base 0).symm
  | succ H ih =>
    change (build atTime base (H+1)).out.keys.length + (build atTime base H).out.q +
      (build atTime (base+2^H) H).out.q = total (H+1) (marks atTime base (H+1))
    rw [← root_scale atTime base (H+1), ih, ih]
    simp only [total]
    rw [Finset.sum_range_succ' (fun i => scaleCells (H+1) i (marks atTime base (H+1)))]
    have hSum :
        (∑ i ∈ Finset.range (H+1), scaleCells (H+1) (i+1) (marks atTime base (H+1))) =
        ∑ i ∈ Finset.range (H+1), (scaleCells H i (marks atTime base H) +
          scaleCells H i (marks atTime (base+2^H) H)) := by
      apply Finset.sum_congr rfl
      intro i _
      simpa only [scaleCells, Nat.succ_sub_succ_eq_sub] using
        cells_split atTime base H (H-i) (Nat.sub_le _ _)
    rw [hSum, Finset.sum_add_distrib]
    omega

end ConvexLean.CutSchedule.OfflineTimeTree
