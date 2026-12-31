import ConvexLean.OfflineReturn

/-! Absolute locations and consecutive ranges of the retained pieces. -/
namespace ConvexLean.QueryAggregates.OfflineGaps

open SegmentQueries (Tree)

theorem Contents.block_bounds {g : Store} {h base : ℕ} {ps : List Piece} {xs : List (Option ℕ)}
    (hv : Contents g h base ps xs) {i : ℕ} {t : Tree} (hm : (i,t) ∈ blocks ps) :
    base ≤ i * 2 ^ h ∧ i * 2 ^ h + 2 ^ h ≤ base + xs.length := by
  induction hv with
  | nil => simp [blocks] at hm
  | gap ha hT ih =>
    have h := ih hm
    simp only [List.length_append]
    omega
  | @block base j p ps ys hBase hD hV hLen hT ih =>
    simp only [blocks, List.mem_cons] at hm
    rcases hm with hm | hm
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hm
      simp only [List.length_append, hLen]
      omega
    · have h := ih hm
      simp only [List.length_append, hLen]
      omega

theorem Contents.block_valid {g : Store} {h base : ℕ} {ps : List Piece} {xs : List (Option ℕ)}
    (hv : Contents g h base ps xs) {i : ℕ} {t : Tree} (hm : (i,t) ∈ blocks ps) :
    t.Valid g ∧ Depth h t ∧ t.contents.length = 2 ^ h := by
  induction hv with
  | nil => simp [blocks] at hm
  | gap ha hT ih => exact ih hm
  | @block base j p ps ys hBase hD hV hLen hT ih =>
    simp only [blocks, List.mem_cons] at hm
    rcases hm with hm | hm
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hm
      exact ⟨hV, hD, hLen⟩
    · exact ih hm

theorem Contents.block_slice {g : Store} {h base : ℕ} {ps : List Piece} {xs : List (Option ℕ)}
    (hv : Contents g h base ps xs) {i : ℕ} {t : Tree} (hm : (i,t) ∈ blocks ps) :
    ((xs.drop (i * 2 ^ h - base)).take (2 ^ h)) = t.contents := by
  induction hv with
  | nil => simp [blocks] at hm
  | @gap base a ps pre post hA hTail ih =>
    have hTailB := (hTail.block_bounds hm).1
    have hEq : i * 2 ^ h - base = pre.length + (i * 2 ^ h - (base + pre.length)) := by omega
    rw [hEq, List.drop_length_add_append]
    exact ih hm
  | @block base j p ps ys hBase hD hV hLen hT ih =>
    simp only [blocks, List.mem_cons] at hm
    rcases hm with hm | hm
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hm
      rw [hBase, Nat.sub_self, List.drop_zero, ← hLen, List.take_append_length]
    · have hTailB := (hT.block_bounds hm).1
      have hEq : i * 2 ^ h - base = p.contents.length + (i * 2 ^ h - (base + 2 ^ h)) := by omega
      rw [hEq, List.drop_length_add_append]
      exact ih hm

theorem keys_eq_blocks (ps : List Piece) : keys ps = (blocks ps).map Prod.fst := by
  induction ps with
  | nil => rfl
  | cons p ps ih => cases p <;> simp [keys, blocks, ih]

theorem Contents.ordered {g : Store} {h base : ℕ} {ps : List Piece} {xs : List (Option ℕ)}
    (hv : Contents g h base ps xs) : (keys ps).Pairwise (· < ·) := by
  induction hv with
  | nil => exact .nil
  | gap ha hTail ih => exact ih
  | @block base i t ps ys hBase hD hV hLen hT ih =>
    refine List.pairwise_cons.mpr ⟨?_, ih⟩
    intro j hj
    rw [keys_eq_blocks] at hj
    obtain ⟨⟨k,u⟩, hm, rfl⟩ := List.mem_map.mp hj
    have hB := (hT.block_bounds hm).1
    change base + 2 ^ h ≤ k * 2 ^ h at hB
    change i < k
    by_contra! hk
    have hLe := Nat.mul_le_mul_right (2 ^ h) hk
    have hp : 0 < (2 : ℕ) ^ h := Nat.pow_pos (by decide)
    omega

end ConvexLean.QueryAggregates.OfflineGaps
