import ConvexLean.PackedHistoryInvariant
import ConvexLean.TurnBounds

/-! Width and no-carry validation for the actual marked two-copy schedule. -/

namespace ConvexLean.PackedCounts

variable {n r U : Nat}

theorem selected_twoCopy_length_lt (P : Input n) (marks : Fin r → Mark n)
    (hx : Function.Injective (fun i => (P.pt i).1)) (hU : ChainBound P U)
    {p q : Fin n} {trace : History (Fin n)}
    (htrace : TraceSelected (taggedBlocks (twoCopyEvents P marks)) trace)
    (hpath : Scan.Path p q (trace.map Prod.snd)) : trace.length < 4 * U := by
  rw [taggedBlocks_twoCopyEvents] at htrace
  obtain ⟨first, second, rfl, hfirst, hsecond⟩ := htrace.split
  rw [List.map_append] at hpath
  obtain ⟨m, hp, hq⟩ := Scan.Path.append_iff.mp hpath
  have hlen := two_copy_walk_length_lt P hx hU ⟨hfirst.erase_tags, hp⟩ ⟨hsecond.erase_tags, hq⟩
  simpa only [List.length_append, List.length_map] using hlen

theorem twoCopyEvents_ready (P : Input n) (marks : Fin r → Mark n) (default : Fin n)
    (hx : Function.Injective (fun i => (P.pt i).1)) (hU : ChainBound P U) :
    ReadyRun r (4 * U) (twoCopyEvents P marks) (zeroCount (Fin n)) := by
  let events := twoCopyEvents P marks
  apply readyRun_of_prefix
  intro pre event post hwhole
  change events = pre ++ event :: post at hwhole
  have hvalid := twoCopy_historyRun_valid_prefix P marks default hwhole
  have he : event ∈ events := by
    rw [hwhole]
    exact List.mem_append_right _ (List.mem_cons_self ..)
  have hevent := twoCopyEvents_markPoint P marks default he
  cases event with
  | inject i v => exact hevent.1
  | read i v => exact hevent.1
  | edges copy block =>
    intro v i _
    change (coefficientRun pre).table v i (4 * U) = 0
    rw [← historyRun_counts]
    change ((historyRun pre).table v i (4 * U)).length = 0
    apply List.length_eq_zero_iff.mpr
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro trace ht
    obtain ⟨hlen, hp, hs⟩ := (hvalid.table v i (4 * U)).valid trace ht
    have hall := hs.append_skip (taggedBlocks (Event.edges copy block :: post))
    rw [← taggedBlocks_append, ← hwhole] at hall
    exact (Nat.ne_of_lt (selected_twoCopy_length_lt P marks hx hU hall hp)) hlen

theorem twoCopyEvents_digitsFit (P : Input n) (marks : Fin r → Mark n) (default : Fin n)
    (b : Nat) (hr : r ≤ n ^ 3) (hb : 0 < b) (hlog : 2 * n ≤ 2 ^ b) :
    DigitsFit (2 ^ (16 * (U + 1) * b)) r (4 * U + 1)
      (coefficientRun (twoCopyEvents P marks)).returned := by
  apply digitsFit_of_walk_bound n U b r _ hr hb hlog
  intro i _ j _ length hl
  have hn : 0 < 2 * n := by have := default.isLt; omega
  exact Nat.le_trans (twoCopy_pairCount_le P marks default i j length)
    (Nat.pow_le_pow_right hn (Nat.le_of_lt_succ hl))

noncomputable def markedBatchWord (P : Input n) (marks : Fin r → Mark n) (U b : Nat) : ℝ :=
  realBatchDecode (16 * (U + 1) * b) r (4 * U) (twoCopyEvents P marks)

/-- The actual two-copy program returns the diagonal length word with the
    lane width and radix prescribed by Lemma 8.3. -/
theorem markedBatchWord_spec (P : Input n) (marks : Fin r → Mark n) (b : Nat)
    (hx : Function.Injective (fun i => (P.pt i).1)) (hU : ChainBound P U)
    (hr0 : 0 < r) (hr : r ≤ n ^ 3) (hb : 0 < b) (hlog : 2 * n ≤ 2 ^ b) :
    markedBatchWord P marks U b =
      (pack (2 ^ (16 * (U + 1) * b))
        (diagonalCount r (coefficientRun (twoCopyEvents P marks)).returned) (4 * U + 1) : Nat) := by
  let default := (marks ⟨0, hr0⟩).point
  exact realBatchDecode_spec _ _ _ _ hr0 (twoCopyEvents_ready P marks default hx hU)
    (twoCopyEvents_digitsFit P marks default b hr hb hlog)

end ConvexLean.PackedCounts
