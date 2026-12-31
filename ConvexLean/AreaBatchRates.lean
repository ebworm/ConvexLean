import ConvexLean.AreaBatch

/-! The actual cut-batch program uses a cubic logarithmic budget. The
bound includes all record construction, sorting, and backend invocations. -/

namespace ConvexLean.AreaBuckets

open AreaBlocks (writeKeys queryKeys ancestors_length pieces_length_linear)

abbrev recordWidth (c : Cut) : Nat := (c.time.height + 1) * (c.key.height + 1)

theorem emitTaggedWrite_bound (c : Cut) (w : Write) :
    (emitTaggedWrite c w).out.length ≤ 2 * recordWidth c ∧
      (emitTaggedWrite c w).steps ≤ 148 * recordWidth c := by
  have hLen : (emitTaggedWrite c w).out.length ≤ 2 * recordWidth c := by
    simp only [emitTaggedWrite, List.length_map, AreaBlocks.runWriteKeys_out]
    change ((AreaBlocks.pieces w.start w.stop c.time.base c.time.height) ×ˢ
      (AreaBlocks.ancestors w.key c.key.base c.key.height)).length ≤ _
    rw [List.length_product, ancestors_length]
    have h := pieces_length_linear w.start w.stop c.time.base c.time.height
    have h' : (AreaBlocks.pieces w.start w.stop c.time.base c.time.height).length ≤ 2 * (c.time.height + 1) := by omega
    simpa only [recordWidth, Nat.mul_assoc] using Nat.mul_le_mul_right (c.key.height + 1) h'
  refine ⟨hLen, ?_⟩
  have hWidth : 0 < recordWidth c := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hRun := AreaBlocks.runWriteKeys_steps w.start w.stop w.key c.time.base c.time.height c.key.base c.key.height
  rw [Nat.mul_assoc] at hRun
  change (AreaBlocks.runWriteKeys w.start w.stop w.key c.time.base c.time.height c.key.base c.key.height).steps ≤
    128 * recordWidth c at hRun
  change _ + 8 * (AreaBlocks.runWriteKeys w.start w.stop w.key c.time.base c.time.height c.key.base
    c.key.height).out.length + 4 ≤ _
  simp only [emitTaggedWrite, List.length_map] at hLen
  omega

theorem emitTaggedQuery_bound (c : Cut) (q : TaggedQuery) :
    (emitTaggedQuery c q).out.length ≤ 2 * recordWidth c ∧
      (emitTaggedQuery c q).steps ≤ 148 * recordWidth c := by
  have hLen : (emitTaggedQuery c q).out.length ≤ 2 * recordWidth c := by
    simp only [emitTaggedQuery, List.length_map, AreaBlocks.runQueryKeys_out]
    change ((AreaBlocks.ancestors q.query.time c.time.base c.time.height) ×ˢ
      (AreaBlocks.pieces q.query.lo q.query.hi c.key.base c.key.height)).length ≤ _
    rw [List.length_product, ancestors_length]
    have h := pieces_length_linear q.query.lo q.query.hi c.key.base c.key.height
    have h' : (AreaBlocks.pieces q.query.lo q.query.hi c.key.base c.key.height).length ≤ 2 * (c.key.height + 1) := by omega
    simpa only [recordWidth, Nat.mul_left_comm 2] using Nat.mul_le_mul_left (c.time.height + 1) h'
  refine ⟨hLen, ?_⟩
  have hWidth : 0 < recordWidth c := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hRun := AreaBlocks.runQueryKeys_steps q.query.time q.query.lo q.query.hi c.time.base c.time.height
    c.key.base c.key.height
  rw [Nat.mul_assoc] at hRun
  change (AreaBlocks.runQueryKeys q.query.time q.query.lo q.query.hi c.time.base c.time.height c.key.base
    c.key.height).steps ≤ 128 * recordWidth c at hRun
  change _ + 8 * (AreaBlocks.runQueryKeys q.query.time q.query.lo q.query.hi c.time.base c.time.height
    c.key.base c.key.height).out.length + 4 ≤ _
  simp only [emitTaggedQuery, List.length_map] at hLen
  omega

private theorem log_record_bound {R m H : Nat} (hM : m ≤ 2 ^ H)
    (hR : R ≤ 2 * (m + 1) * (H + 1) ^ 2) : R.log2 + 2 ≤ 4 * (H + 1) := by
  have hS : H + 1 ≤ 2 ^ H := Nat.succ_le_of_lt Nat.lt_two_pow_self
  have hN : m + 1 ≤ 2 * 2 ^ H := by have := Nat.two_pow_pos H; omega
  have hP := Nat.pow_le_pow_left hS 2
  have hPow : R ≤ 2 ^ (3 * H + 2) := calc
    _ ≤ 2 * (m + 1) * (H + 1) ^ 2 := hR
    _ ≤ 2 * (2 * 2 ^ H) * (2 ^ H) ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hN) hP
    _ = _ := by rw [pow_add, mul_comm 3 H, pow_mul]; ring
  by_cases hZero : R = 0
  · simp [hZero]; omega
  · have hLog := (Nat.le_log2 (Nat.two_pow_pos (3 * H + 2)).ne').mpr ((Nat.log2_self_le hZero).trans hPow)
    rw [Nat.log2_two_pow] at hLog
    omega

theorem chargeCutBatches_span (factor cost : Nat) (c : Cut) (ws : List Write) (qs : List TaggedQuery)
    (H : Nat) (ht : c.time.height ≤ H) (hk : c.key.height ≤ H) (hEvents : ws.length + qs.length ≤ 2 ^ H)
    (hRun : let W := recordsFrom (emitTaggedWrite c) ws
            let Q := recordsFrom (emitTaggedQuery c) qs
            let R := W.out.length + Q.out.length
            cost ≤ W.steps + Q.steps + 4 * W.out.length + 144 * (R.log2 + 2) * max 1 R + 48 * R +
              (factor * (R.log2 + 2) + 28) * R + 20) :
    cost ≤ (8 * factor + 2000) * (ws.length + qs.length + 1) * (H + 1) ^ 3 := by
  let W := recordsFrom (emitTaggedWrite c) ws
  let Q := recordsFrom (emitTaggedQuery c) qs
  let R := W.out.length + Q.out.length
  let m := ws.length + qs.length
  let K := H + 1
  let Y := (m + 1) * K ^ 2
  let Z := Y * K
  have hK : 1 ≤ K := Nat.succ_pos H
  have hWidth : recordWidth c ≤ K ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (Nat.succ_le_succ ht) (Nat.succ_le_succ hk)
  have hy : Y ≤ Z := Nat.le_mul_of_pos_right _ hK
  have hY : 0 < Y := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos hK)
  have hZ : 0 < Z := Nat.mul_pos hY hK
  have ⟨hWL, hWC⟩ := recordsFrom_bound (emitTaggedWrite c) ws (2 * recordWidth c) (148 * recordWidth c)
    (fun w _ => (emitTaggedWrite_bound c w).1) (fun w _ => (emitTaggedWrite_bound c w).2)
  have ⟨hQL, hQC⟩ := recordsFrom_bound (emitTaggedQuery c) qs (2 * recordWidth c) (148 * recordWidth c)
    (fun q _ => (emitTaggedQuery_bound c q).1) (fun q _ => (emitTaggedQuery_bound c q).2)
  have hR : R ≤ 2 * Y := calc
    _ ≤ ws.length * (2 * recordWidth c) + qs.length * (2 * recordWidth c) := Nat.add_le_add hWL hQL
    _ = m * (2 * recordWidth c) := by rw [← Nat.add_mul]
    _ ≤ (m + 1) * (2 * K ^ 2) := Nat.mul_le_mul (Nat.le_succ _) (Nat.mul_le_mul_left _ hWidth)
    _ = _ := by unfold Y; ring
  have hLog : R.log2 + 2 ≤ 4 * K := log_record_bound hEvents (by simpa only [Y, K, Nat.mul_assoc] using hR)
  have hRone : max 1 R ≤ 2 * Y := max_le (by omega) hR
  have hLoad : W.steps + Q.steps ≤ 164 * Y + 8 := calc
    _ ≤ ws.length * (148 * recordWidth c + 4 * (2 * recordWidth c) + 8) + 4 +
          (qs.length * (148 * recordWidth c + 4 * (2 * recordWidth c) + 8) + 4) := Nat.add_le_add hWC hQC
    _ = m * (156 * recordWidth c + 8) + 8 := by unfold m; ring
    _ ≤ (m + 1) * (164 * K ^ 2) + 8 := by
      have hPowPos : 0 < K ^ 2 := Nat.pow_pos hK
      exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.le_succ _) (by omega)) _
    _ = _ := by unfold Y; ring
  have hSort : 144 * (R.log2 + 2) * max 1 R ≤ 1152 * Z := calc
    _ ≤ 144 * (4 * K) * (2 * Y) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hLog) hRone
    _ = _ := by unfold Z; ring
  have hBackend : (factor * (R.log2 + 2) + 28) * R ≤ (8 * factor) * Z + 56 * Y := calc
    _ ≤ (factor * (4 * K) + 28) * (2 * Y) :=
      Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left _ hLog) _) hR
    _ = _ := by unfold Z; ring
  change cost ≤ W.steps + Q.steps + 4 * W.out.length +
    144 * (R.log2 + 2) * max 1 R + 48 * R + (factor * (R.log2 + 2) + 28) * R + 20 at hRun
  have hLeft : W.out.length ≤ R := Nat.le_add_right _ _
  have hResult : cost ≤ (8 * factor) * Z + 2000 * Z := by omega
  calc
    _ ≤ (8 * factor) * Z + 2000 * Z := hResult
    _ = _ := by unfold Z Y m K; ring

theorem cutBatches_steps_span (B : SupportBatch) (c : Cut) (ws : List Write) (qs : List TaggedQuery)
    (H : Nat) (ht : c.time.height ≤ H) (hk : c.key.height ≤ H) (hEvents : ws.length + qs.length ≤ 2 ^ H) :
    (cutBatches B c ws qs).steps ≤ (8 * B.factor + 2000) * (ws.length + qs.length + 1) * (H + 1) ^ 3 :=
  chargeCutBatches_span B.factor (cutBatches B c ws qs).steps c ws qs H ht hk hEvents
    (cutBatches_steps B c ws qs)

end ConvexLean.AreaBuckets
