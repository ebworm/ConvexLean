import ConvexLean.OrdinaryCutSolver

/-! Sizes of the retained states used in the ordinary algorithm. The claims
    count the history slots and endpoint records themselves. -/
noncomputable section
namespace ConvexLean.OrdinaryRetainedStorage

open ChainReplacement (Layer Threshold)
open GeometricWordSize (Coordinates)
open StartWindows (Mark RoundChoice Slice rankSlice roundPool)

variable {n : ℕ}

/-- One predecessor entry per vertex per retained dynamic layer. -/
def historySlots (history : Layer n × List (Layer n)) : ℕ := n*(history.2.length+1)

theorem historySlots_eq (P : Input n) (start : Fin n) (θ : Threshold) (steps : ℕ) :
    historySlots (FastChains.tables P Finset.univ start θ steps).out = n*(steps+1) := by
  simp only [historySlots, FastChains.tables_past_length]

theorem local_historySlots (P : Input n) (width : ℕ) (start : Fin n) (θ : Threshold) (steps : ℕ)
    (q : Fin (rankSlice width start).count) :
    historySlots (FastChains.tables ((rankSlice width start).input P) Finset.univ q θ steps).out ≤ 2*width*(steps+1) := by
  rw [historySlots_eq]
  have hCount : (rankSlice width start).count ≤ 2*width := Nat.min_le_left _ _
  exact Nat.mul_le_mul_right (steps+1) hCount

/-- An occurrence retains its source and its endpoint, followed by its edge list. -/
def poolRecordWords (pool : List (RoundChoice n)) : ℕ :=
  (pool.map fun c => 8 + 4*c.chosen.edges.length).sum

private theorem poolRecordWords_eq (t : ℕ) (pool : List (RoundChoice n))
    (hSize : ∀ c ∈ pool, c.chosen.edges.length = t) : poolRecordWords pool = (8+4*t)*pool.length := by
  induction pool with
  | nil => simp [poolRecordWords]
  | cons c cs ih =>
    have hHead := hSize c List.mem_cons_self
    have hTail := ih (fun a ha => hSize a (List.mem_cons_of_mem _ ha))
    change 8+4*c.chosen.edges.length + poolRecordWords cs = (8+4*t)*(cs.length+1)
    rw [hHead, hTail, Nat.mul_succ]
    omega

theorem roundPoolRecordWords_bound {P : Input n} (hx : Function.Injective fun i => (P.pt i).1)
    (width t : ℕ) (hWidth : 0 < width) (marks : List (Mark n)) :
    poolRecordWords (roundPool P width t hWidth marks).out ≤ (8+4*t)*(2*width*marks.length) := by
  let pool := (roundPool P width t hWidth marks).out
  have hSize (c : RoundChoice n) (h : c ∈ pool) : c.chosen.edges.length = t :=
    (StartWindows.roundPool_sound hx width t hWidth marks h).2.1
  change poolRecordWords pool ≤ _
  rw [poolRecordWords_eq t pool hSize]
  exact Nat.mul_le_mul_left _ (StartWindows.roundPool_length P width t hWidth marks)

/-- Each persistent slope entry stores two original point indices. -/
theorem slopeTableWords_bound (P : Input n) (d : Coordinates n) (hd : d.Realizes P) :
    let prep := (OrdinaryPairTable.prepare P d hd).out
    2*prep.up.size+2*prep.down.size ≤ 4*n^2 := by
  let rank := (OrdinaryPairTable.rankWord P d hd).out
  have up : (OrdinaryPairTable.originals d rank false).out.size ≤ n^2 := by
    rw [OrdinaryPairTable.originals_size d hd rank false]
    exact CrossingBound.pairSlopes_card_le _
  have down : (OrdinaryPairTable.originals d rank true).out.size ≤ n^2 := by
    rw [OrdinaryPairTable.originals_size d hd rank true]
    exact CrossingBound.pairSlopes_card_le _
  change 2*(OrdinaryPairTable.originals d rank false).out.size+
    2*(OrdinaryPairTable.originals d rank true).out.size ≤ 4*n^2
  omega

end ConvexLean.OrdinaryRetainedStorage
