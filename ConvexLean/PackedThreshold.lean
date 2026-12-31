import ConvexLean.MarkedRotation

/-! A comparison against a length power tests whether one supplied mark
accepts a polygon of at least that length. -/

namespace ConvexLean.PackedCounts

variable {n r U : Nat}

private theorem diagonalCount_pos (marks : Nat) (counts : Counts) (length : Nat) :
    0 < diagonalCount marks counts length ↔ ∃ i : Fin marks, 0 < counts i.val i.val length := by
  rw [diagonalCount, Finset.sum_pos_iff]
  constructor
  · rintro ⟨i, hi, hp⟩
    exact ⟨⟨i, Finset.mem_range.mp hi⟩, hp⟩
  · rintro ⟨i, hp⟩
    exact ⟨i.val, Finset.mem_range.mpr i.isLt, hp⟩

theorem twoCopy_return_length_lt (P : Input n) (marks : Fin r → Mark n) (i j : Fin r)
    (hx : Function.Injective (fun i => (P.pt i).1)) (hU : ChainBound P U)
    (length : Nat) (h : 0 < (coefficientRun (twoCopyEvents P marks)).returned i.val j.val length) :
    length < 4 * U := by
  rw [← historyRun_counts] at h
  obtain ⟨trace, ht⟩ := List.exists_mem_of_length_pos h
  obtain ⟨hlen, hp, hs⟩ :=
    (twoCopy_historyRun_valid P marks (marks i).point).returned i.val j.val length |>.valid trace ht
  rw [← hlen]
  exact selected_twoCopy_length_lt P marks hx hU hs hp

theorem markedBatchWord_threshold (P : Input n) (marks : Fin r → Mark n) (b k : Nat)
    (hx : Function.Injective (fun i => (P.pt i).1)) (hU : ChainBound P U)
    (hr0 : 0 < r) (hr : r ≤ n ^ 3) (hb : 0 < b) (hlog : 2 * n ≤ 2 ^ b) (hk : k ≤ 4 * U + 1) :
    ((2 : ℝ) ^ (16 * (U + 1) * b)) ^ k ≤ markedBatchWord P marks U b ↔
      ∃ i : Fin r, ∃ path, Scan.Walk (marks i).point (markedGroups P (marks i)) (marks i).point path ∧
        k ≤ path.length := by
  let default := (marks ⟨0, hr0⟩).point
  unfold markedBatchWord
  rw [realBatchDecode_threshold _ _ _ _ _ hr0 hk (twoCopyEvents_ready P marks default hx hU)
    (twoCopyEvents_digitsFit P marks default b hr hb hlog)]
  simp_rw [diagonalCount_pos]
  constructor
  · rintro ⟨len, hmin, _, i, hi⟩
    obtain ⟨es, hw, rfl⟩ := (twoCopy_self_count_positive_iff P marks i len).mp hi
    exact ⟨i, es, hw, hmin⟩
  · rintro ⟨i, es, hw, hlen⟩
    have hp := (twoCopy_self_count_positive_iff P marks i es.length).mpr ⟨es, hw, rfl⟩
    have hlt := twoCopy_return_length_lt P marks i i hx hU es.length hp
    exact ⟨es.length, hlen, by omega, i, hp⟩

theorem markedBatchWord_polygon_threshold (P : Input n) (marks : Fin r → Mark n) (b k : Nat)
    (hx : Function.Injective (fun i => (P.pt i).1)) (hU : ChainBound P U)
    (hr0 : 0 < r) (hr : r ≤ n ^ 3) (hb : 0 < b) (hlog : 2 * n ≤ 2 ^ b)
    (hk : 3 ≤ k) (hktop : k ≤ 4 * U + 1) (hvalid : ∀ i, (marks i).Valid P) :
    ((2 : ℝ) ^ (16 * (U + 1) * b)) ^ k ≤ markedBatchWord P marks U b ↔
      ∃ i : Fin r, ∃ s : Finset (Fin n), (marks i).Accepts P s ∧ k ≤ s.card := by
  rw [markedBatchWord_threshold P marks b k hx hU hr0 hr hb hlog hktop]
  constructor
  · rintro ⟨i, es, hw, hLen⟩
    obtain ⟨hnd, _, ha⟩ := markedWalk_sound P (marks i) hx (hvalid i) es hw (hk.trans hLen)
    exact ⟨i, (es.map Prod.fst).toFinset, ha, by
      simpa only [List.toFinset_card_of_nodup hnd, List.length_map] using hLen⟩
  · rintro ⟨i, s, ha, hs⟩
    obtain ⟨es, hw, _, hlen⟩ := markedWalk_complete P (marks i) hx (hvalid i) s ha (hk.trans hs)
    exact ⟨i, es, hw, hlen.symm ▸ hs⟩

end ConvexLean.PackedCounts
