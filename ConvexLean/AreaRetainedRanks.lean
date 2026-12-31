import ConvexLean.AreaBoundaryConcat

/-! Store both directions of the stable rank map used to compact a merged upper hull. -/
namespace ConvexLean.AreaEnvelope

open Cost (Counted)

structure RetainedRanks (n : ℕ) where
  old : Array (Fin n)
  fresh : Vector (Option (Fin old.size)) n

def RetainedRanks.oldIndex {n : ℕ} (rank : RetainedRanks n) (i : Fin rank.old.size) : Fin n := rank.old[i.val]

def RetainedRanks.newIndex {n : ℕ} (rank : RetainedRanks n) (i : Fin n) : Option (Fin rank.old.size) := rank.fresh[i.val]

private def storeRetainedRanks {n : ℕ} (old : Array (Fin n)) :
    List (Fin old.size) → Vector (Option (Fin old.size)) n → Counted (Vector (Option (Fin old.size)) n)
  | [], table => ⟨table, 4⟩
  | i :: ids, table =>
    let rest := storeRetainedRanks old ids table
    let dest := old[i.val]
    ⟨rest.out.set dest.val (some i), rest.steps + 16⟩

private theorem storeRetainedRanks_steps {n : ℕ} (old : Array (Fin n)) (ids : List (Fin old.size))
    (table : Vector (Option (Fin old.size)) n) : (storeRetainedRanks old ids table).steps = 16 * ids.length + 4 := by
  induction ids with
  | nil => rfl
  | cons i tail ih => simp only [storeRetainedRanks, ih, List.length_cons, Nat.mul_succ]

private theorem storeRetainedRanks_found {n : ℕ} (old : Array (Fin n))
    (hInject : Function.Injective fun i : Fin old.size => old[i.val]) (ids : List (Fin old.size))
    (table : Vector (Option (Fin old.size)) n) (i : Fin old.size) (hi : i ∈ ids) :
    (storeRetainedRanks old ids table).out[(old[i.val]).val] = some i := by
  induction ids with
  | nil => simp at hi
  | cons head tail ih =>
    by_cases he : head = i
    · subst head
      simp only [storeRetainedRanks, Vector.getElem_set_self]
    · have hNe : (old[head.val]).val ≠ (old[i.val]).val := fun h => he (hInject (Fin.ext h))
      have ht : i ∈ tail := (List.mem_cons.mp hi).resolve_left (Ne.symm he)
      simp only [storeRetainedRanks, Vector.getElem_set_ne _ _ hNe]
      exact ih ht

private theorem storeRetainedRanks_origin {n : ℕ} (old : Array (Fin n)) (ids : List (Fin old.size))
    (table : Vector (Option (Fin old.size)) n) (j : Fin n) (i : Fin old.size)
    (hi : (storeRetainedRanks old ids table).out[j.val] = some i) : table[j.val] = some i ∨ old[i.val] = j := by
  induction ids with
  | nil => exact Or.inl hi
  | cons head tail ih =>
    by_cases he : old[head.val] = j
    · have hj := congrArg Fin.val he
      simp only [storeRetainedRanks, ← hj, Vector.getElem_set_self] at hi
      exact Or.inr ((Option.some.inj hi) ▸ he)
    · have hNe : (old[head.val]).val ≠ j.val := fun h => he (Fin.ext h)
      simp only [storeRetainedRanks, Vector.getElem_set_ne _ _ hNe] at hi
      exact ih hi

def prepareRetainedRanks {n : ℕ} (mask : Vector Bool n) : Counted (RetainedRanks n) :=
  let old := ((List.finRange n).filter (fun i => mask[i.val])).toArray
  let fill := storeRetainedRanks old (List.finRange old.size) (Vector.replicate n none)
  ⟨⟨old, fill.out⟩, fill.steps + 28 * n + 8 * old.size + 8⟩

theorem prepareRetainedRanks_verified {n : ℕ} (mask : Vector Bool n) :
    let result := prepareRetainedRanks mask
    StrictMono result.out.oldIndex ∧ (∀ j, mask[j.val] = true ↔ ∃ i, result.out.oldIndex i = j) ∧
      (∀ i, result.out.newIndex (result.out.oldIndex i) = some i) ∧
      result.out.old.size ≤ n ∧ result.steps ≤ 52 * n + 12 := by
  let kept := (List.finRange n).filter (fun i => mask[i.val])
  let old := kept.toArray
  have hPairs : (List.finRange n).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.getElem_finRange, List.getElem_finRange]
    exact hij
  have hOrder := hPairs.sublist (List.filter_sublist (p := fun i : Fin n => mask[i.val]) (l := List.finRange n))
  have hMono : StrictMono fun i : Fin old.size => old[i.val] := by
    intro i j h
    have hi : i.val < kept.length := by simpa [old] using i.isLt
    have hj : j.val < kept.length := by simpa [old] using j.isLt
    exact List.pairwise_iff_getElem.mp hOrder i.val j.val hi hj h
  have hSmall : old.size ≤ n := by
    simpa only [old, kept, List.size_toArray, List.length_finRange] using
      List.length_filter_le (fun i : Fin n => mask[i.val]) (List.finRange n)
  refine ⟨hMono, ?_, ?_, hSmall, ?_⟩
  · intro j
    change mask[j.val] = true ↔ ∃ i : Fin old.size, old[i.val] = j
    have hMem : j ∈ kept ↔ mask[j.val] = true := by simp [kept]
    constructor
    · intro hj
      obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp (hMem.mpr hj)
      exact ⟨⟨k, by simpa [old] using hk⟩, he⟩
    · rintro ⟨i, rfl⟩
      exact hMem.mp (List.getElem_mem (show i.val < kept.length by simpa [old] using i.isLt))
  · intro i
    exact storeRetainedRanks_found old hMono.injective (List.finRange old.size) (Vector.replicate n none)
      i (List.mem_finRange _)
  · change (storeRetainedRanks old (List.finRange old.size) (Vector.replicate n none)).steps +
      28 * n + 8 * old.size + 8 ≤ _
    rw [storeRetainedRanks_steps, List.length_finRange]
    omega

theorem prepareRetainedRanks_newIndex {n : ℕ} (mask : Vector Bool n) :
    let rank := (prepareRetainedRanks mask).out
    ∀ j i, rank.newIndex j = some i ↔ rank.oldIndex i = j := by
  intro rank j i
  constructor
  · have hWrite (h : rank.newIndex j = some i) :=
      storeRetainedRanks_origin rank.old (List.finRange rank.old.size) (Vector.replicate n none) j i h
    intro h
    rcases hWrite h with hEmpty | he
    · simp at hEmpty
    · exact he
  · rintro rfl
    exact (prepareRetainedRanks_verified mask).2.2.1 i

end ConvexLean.AreaEnvelope
