import ConvexLean.PackedBatchCorrectness

/-! Register magnitude bounds for the exact-real packed sweep of Lemma 8.3. -/

noncomputable section

namespace ConvexLean.PackedCounts

variable {n r U : Nat}

private theorem TraceCellValid.card_le {p q : Fin n} {length : Nat}
    {blocks : List (List (TaggedEdge (Fin n)))} {cell : List (History (Fin n))}
    (h : TraceCellValid p q length blocks cell) : cell.length ≤ (2 * n) ^ length := by
  have he := HistoryBound.card_twoCopy_histories (start := p) length cell.toFinset
    (fun trace ht => (h.valid trace (List.mem_toFinset.mp ht)).1)
    (fun trace ht => ⟨q, (h.valid trace (List.mem_toFinset.mp ht)).2.1⟩)
  rwa [List.toFinset_card_of_nodup h.nodup] at he

private theorem ReadyRun.prefix (marks top : Nat) (left right : List (Event (Fin n)))
    (state : CountState (Fin n)) (h : ReadyRun marks top (left ++ right) state) :
    ReadyRun marks top left state := by
  induction left generalizing state with
  | nil => trivial
  | cons e es ih => exact ⟨h.1, ih _ h.2⟩

theorem twoCopy_prefix_encode_bound (P : Input n) (marks : Fin r → Mark n)
    (default : Fin n) (b : Nat) (hr0 : 0 < r) (hr : r ≤ n ^ 3)
    (hb : 0 < b) (hlog : 2 * n ≤ 2 ^ b)
    {pre post : List (Event (Fin n))} (hsplit : twoCopyEvents P marks = pre ++ post) :
    let base := 2 ^ (16 * (U + 1) * b)
    let radix := base ^ (4 * U + 1)
    let cs := coefficientRun pre
    (∀ v, encodeTable base r (4 * U) cs.table v < radix ^ r) ∧
      packedAccumulator base r (4 * U + 1) cs.returned < radix ^ (2 * r - 1) := by
  have hvalid := twoCopy_historyRun_valid_prefix P marks default hsplit
  have hn : 0 < 2 * n := by have := default.isLt; omega
  have hbudget := walk_bound_lt_radix n r U b hr hb hlog
  have hpow (length : Nat) (hl : length < 4 * U + 1) :
      (2 * n) ^ length ≤ (2 * n) ^ (4 * U) :=
    Nat.pow_le_pow_right hn (Nat.le_of_lt_succ hl)
  dsimp only
  rw [← historyRun_counts]
  constructor
  · intro v
    apply pack_lt_pow
    intro i _
    apply pack_lt_pow
    intro length hl
    have hc := (hvalid.table v i length).card_le
    have hm := Nat.le_mul_of_pos_left ((2 * n) ^ (4 * U)) hr0
    exact (hc.trans ((hpow length hl).trans hm)).trans_lt hbudget
  · apply packedAccumulator_lt
    apply digitsFit_of_walk_bound n U b r _ hr hb hlog
    intro i _ j _ length hl
    exact (hvalid.returned i j length).card_le.trans (hpow length hl)

/-- At every scheduled event boundary the real registers are integers of the
    specified word width. The vertex table uses only the first r lanes. -/
theorem twoCopy_prefix_registers (P : Input n) (marks : Fin r → Mark n) (default : Fin n)
    (b : Nat) (hx : Function.Injective (fun i => (P.pt i).1)) (hU : ChainBound P U)
    (hr0 : 0 < r) (hr : r ≤ n ^ 3) (hb : 0 < b) (hlog : 2 * n ≤ 2 ^ b)
    {pre post : List (Event (Fin n))} (hsplit : twoCopyEvents P marks = pre ++ post) :
    let bits := 16 * (U + 1) * b
    let base : ℝ := 2 ^ bits
    let wordBits := bits * (4 * U + 1)
    let state := pre.foldl (fun s e => realStep base (base ^ (4 * U + 1)) r e s)
      (zeroReal (Fin n))
    (∀ v, ∃ k : Nat, state.table v = k ∧ k < 2 ^ (wordBits * r)) ∧
      ∃ k : Nat, state.total = k ∧ k < 2 ^ (wordBits * (2 * r - 1)) := by
  have hready := twoCopyEvents_ready P marks default hx hU
  rw [hsplit] at hready
  have hp := ReadyRun.prefix r (4 * U) pre post (zeroCount (Fin n)) hready
  have hs := realRun_spec (2 ^ (16 * (U + 1) * b)) r (4 * U) pre (zeroCount (Fin n)) hp
  rw [encode_zeroCount] at hs
  push_cast at hs
  have hbnd := twoCopy_prefix_encode_bound (U := U) P marks default b hr0 hr hb hlog hsplit
  dsimp only at hbnd ⊢
  rw [hs]
  constructor
  · intro v
    refine ⟨_, rfl, ?_⟩
    simpa only [coefficientRun, ← Nat.pow_mul] using hbnd.1 v
  · refine ⟨_, rfl, ?_⟩
    simpa only [coefficientRun, ← Nat.pow_mul] using hbnd.2

theorem packedBits_le (r U b : Nat) :
    (16 * (U + 1) * b) * (4 * U + 1) * (2 * r - 1) ≤
      128 * (((U + 1) ^ 2 * b) * r) := by
  calc
    _ ≤ (16 * (U + 1) * b) * (4 * (U + 1)) * (2 * r) := by
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    _ = _ := by ring

/-- Evaluating a block from its tail uses vertex registers no larger than
    the final registers of the whole block. -/
theorem packedBlock_suffix_le {V : Type} [DecidableEq V] (base : Nat)
    (src : V → Nat) (done todo : List (Scan.Edge V)) (v : V) :
    packedBlock base src done v ≤ packedBlock base src (todo ++ done) v := by
  induction todo with
  | nil => exact le_rfl
  | cons e es ih =>
    rw [List.cons_append, packedBlock, packedRelax]
    by_cases hv : v = e.2
    · rw [ite_eq_left hv]
      exact ih.trans (Nat.le_add_right ..)
    · rw [ite_eq_right hv]
      exact ih

/-- Each factor B times a source register fits within its destination at
    the end of the block, because every summand is nonnegative. -/
theorem packedBlock_increment_le {V : Type} [DecidableEq V] (base : Nat) (src : V → Nat)
    (es : List (Scan.Edge V)) (edge : Scan.Edge V) (he : edge ∈ es) :
    base * src edge.1 ≤ packedBlock base src es edge.2 := by
  induction es with
  | nil => simp at he
  | cons e es ih =>
    rcases List.mem_cons.mp he with rfl | ht
    · rw [packedBlock, packedRelax, ite_eq_left rfl]
      exact Nat.le_add_left ..
    · exact (ih ht).trans (packedBlock_suffix_le base src es [e] edge.2)

theorem packedCounter_polynomial (n r U b : Nat) (hr : r ≤ n ^ 3) (hU : U ≤ n)
    (hb : b ≤ 2 * n + 1) :
    (16 * (U + 1) * b) * (4 * U + 1) * (2 * r - 1) ≤
      128 * (((n + 1) ^ 2 * (2 * n + 1)) * n ^ 3) := by
  apply (packedBits_le r U b).trans
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.succ_le_succ hU) 2) hb) hr)

/-- The doubling phase and all preceding multiples are bounded by the
    larger of the original divisor and twice the dividend. -/
theorem doubleUntil_peak_le (dividend multiple : ℝ) (fuel : Nat) :
    (doubleUntil dividend fuel multiple).2 ≤ max multiple (2 * dividend) := by
  induction fuel generalizing multiple with
  | zero => exact le_max_left ..
  | succ fuel ih =>
    by_cases h : dividend < multiple
    · simp [doubleUntil, h]
    · rw [doubleUntil, ite_eq_right h]
      have hsum : multiple + multiple ≤ 2 * dividend := by
        linarith only [le_of_not_gt h]
      exact (ih (multiple + multiple)).trans (max_le (hsum.trans (le_max_right ..)) (le_max_right ..))

end ConvexLean.PackedCounts
