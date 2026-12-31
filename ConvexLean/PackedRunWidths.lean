import ConvexLean.FastPackedWords
import ConvexLean.OrdinaryWordCoverage

/-! Connect the packed radix bound to the concrete array sweep and the
    nonempty sublists tested by the counted bisection. -/
noncomputable section
namespace ConvexLean.MarkBisection

open Cost (Counted)

variable {A : Type}

private def traceSearch (test : List A → Counted Bool) : ℕ → List A → List (List A)
  | 0, _ => []
  | fuel + 1, xs =>
    if xs.length ≤ 1 then []
    else
      let left := xs.take (xs.length/2)
      let right := xs.drop (xs.length/2)
      left :: traceSearch test fuel (if (test left).out then left else right)

private theorem traceSearch_sublist (test : List A → Counted Bool) (fuel : ℕ) (xs : List A) :
    ∀ ys ∈ traceSearch test fuel xs, 0 < ys.length ∧ ys.Sublist xs := by
  induction fuel generalizing xs with
  | zero => simp [traceSearch]
  | succ fuel ih =>
    by_cases hSmall : xs.length ≤ 1
    · simp [traceSearch, hSmall]
    · let pivot := xs.length/2
      let left := xs.take pivot
      let right := xs.drop pivot
      let next := if (test left).out then left else right
      have hLeft : left.Sublist xs := List.take_sublist ..
      have hPos : 0 < left.length := by
        have hPivot : 0 < pivot := by dsimp [pivot]; omega
        have hBound : pivot ≤ xs.length := by dsimp [pivot]; omega
        simpa [left, List.length_take, Nat.min_eq_left hBound] using hPivot
      have hNext : next.Sublist xs := by
        cases ht : (test left).out
        · simpa [next, ht] using (List.drop_sublist pivot xs)
        · simpa [next, ht] using hLeft
      intro ys hys
      have hMem : ys ∈ left :: traceSearch test fuel next := by simpa [traceSearch, hSmall, left, right, next] using hys
      rcases List.mem_cons.mp hMem with he | he
      · subst ys; exact ⟨hPos, hLeft⟩
      · obtain ⟨hl, hs⟩ := ih next ys he
        exact ⟨hl, hs.trans hNext⟩

/-- Record the initial list and every prefix passed to the measured test. -/
def testedLists (test : List A → Counted Bool) (xs : List A) : List (List A) :=
  xs :: traceSearch test (xs.length.log2+1) xs

theorem testedLists_sublist (test : List A → Counted Bool) (xs : List A) (hNonempty : 0 < xs.length)
    (ys : List A) (hy : ys ∈ testedLists test xs) : 0 < ys.length ∧ ys.Sublist xs := by
  rcases List.mem_cons.mp hy with h | h
  · subst ys; exact ⟨hNonempty, List.Sublist.refl _⟩
  · exact traceSearch_sublist test _ xs ys h

/-- The counted recursion augmented by its tested-list trace. -/
private def tracedSearch (test : List A → Counted Bool) : ℕ → List A → Counted (Result A) × List (List A)
  | 0, xs => (⟨⟨xs.head?, 0, 0⟩, 4⟩, [])
  | fuel + 1, xs =>
    if xs.length ≤ 1 then (⟨⟨xs.head?, 0, 0⟩, 16⟩, [])
    else
      let left := xs.take (xs.length/2)
      let right := xs.drop (xs.length/2)
      let trial := test left
      let rest := tracedSearch test fuel (if trial.out then left else right)
      (⟨⟨rest.1.out.mark, rest.1.out.tests+1, rest.1.out.testedSize+left.length⟩,
        trial.steps + rest.1.steps + 64*xs.length + 16⟩, left :: rest.2)

private theorem tracedSearch_ref (test : List A → Counted Bool) (fuel : ℕ) (xs : List A) :
    tracedSearch test fuel xs = (measuredSearch test fuel xs, traceSearch test fuel xs) := by
  induction fuel generalizing xs with
  | zero => rfl
  | succ fuel ih =>
    by_cases hs : xs.length ≤ 1 <;> simp only [tracedSearch, measuredSearch, traceSearch, hs, ite_true, ite_false, ih]

/-- Replaying the traced search returns the original measured result and cost. -/
def tracedRun (test : List A → Counted Bool) (xs : List A) : Counted (Result A) × List (List A) :=
  let traced := tracedSearch test (xs.length.log2+1) xs
  (traced.1, xs :: traced.2)

theorem tracedRun_ref (test : List A → Counted Bool) (xs : List A) :
    tracedRun test xs = (measuredRun test xs, testedLists test xs) := by
  simp only [tracedRun, tracedSearch_ref, measuredRun, testedLists]

end ConvexLean.MarkBisection

namespace ConvexLean.PackedCounts

variable {n r U : ℕ}

/-- Bounds for the actual counted array sweep, at every emitted event boundary. -/
theorem measured_prefix_registers (P : Input n) (marks : Fin r → Mark n) (p : Fin n) (b : ℕ)
    (hx : Function.Injective fun i => (P.pt i).1) (hU : ChainBound P U) (hr0 : 0 < r) (hr : r ≤ n^3)
    (hb : 0 < b) (hlog : 2*n ≤ 2^b) {pre post : List (Event (Fin n))}
    (hSplit : (batchEventsRun P (Directions.schedule P) marks).out = pre++post) :
    let bits := 16*(U+1)*b
    let base : ℝ := 2^bits
    let width := bits*(4*U+1)
    let state := (arrayFold base (radixPowers (base^(4*U+1)) r).out r pre (arrayInitial n)).out
    (∀ v, ∃ k : ℕ, state.table.get v = k ∧ k < 2^(width*r)) ∧
      ∃ k : ℕ, state.total = k ∧ k < 2^(width*(2*r-1)) := by
  let bits := 16*(U+1)*b
  let base : ℝ := 2^bits
  let radix := base^(4*U+1)
  have hLayout : twoCopyEvents P marks = pre++post := (batchEventsRun_out P marks).symm.trans hSplit
  have hValid : ∀ e ∈ pre, ArrayEventValid r e := by
    intro e he
    apply twoCopyEvents_array_valid P marks hx e
    rw [hLayout]
    exact List.mem_append_left _ he
  have hState := arrayFold_out base radix r pre (arrayInitial n) hValid
  have hInit : (arrayInitial n).logical = zeroReal (Fin n) := by
    simp only [arrayInitial, ArrayState.logical, zeroReal]
    congr 1
    funext v
    change (Vector.replicate n (0 : ℝ))[v.val]'v.isLt = 0
    simp
  rw [hInit] at hState
  have hReg := twoCopy_prefix_registers (U := U) P marks p b hx hU hr0 hr hb hlog hLayout
  change
    (∀ v, ∃ k : ℕ, (pre.foldl (fun s e => realStep base radix r e s) (zeroReal (Fin n))).table v = k ∧
      k < 2^(bits*(4*U+1)*r)) ∧
      ∃ k : ℕ, (pre.foldl (fun s e => realStep base radix r e s) (zeroReal (Fin n))).total = k ∧
        k < 2^(bits*(4*U+1)*(2*r-1)) at hReg
  rw [← hState] at hReg
  exact hReg

/-- Frozen-source products and the actual suffix arrays of a direction block
    are bounded by its final destination registers. -/
theorem arrayBlock_temporaries_fit (base : ℕ) (table : Vector ℝ n) (src : Fin n → ℕ)
    (hSource : ∀ v, table.get v = src v) (todo done : List (Scan.Edge (Fin n)))
    (hSafe : Scan.Safe (todo++done)) (limit : ℝ)
    (hBudget : ∀ v, (arrayBlock base table (todo++done)).out.get v < limit) :
    (∀ v, (arrayBlock base table done).out.get v < limit) ∧
      ∀ e ∈ todo++done, (base : ℝ)*table.get e.1 < limit := by
  have hSource' : table.get = fun v => (src v : ℝ) := funext hSource
  have hSuffix : Scan.Safe done := hSafe.sublist (List.sublist_append_right todo done)
  have hEnd (v : Fin n) : ((packedBlock base src (todo++done) v : ℕ) : ℝ) < limit := by
    have h := hBudget v
    rw [arrayBlock_out _ _ _ hSafe, hSource', packedBlock_cast] at h
    exact h
  constructor
  · intro v
    rw [arrayBlock_out _ _ _ hSuffix, hSource', packedBlock_cast]
    exact (show ((packedBlock base src done v : ℕ) : ℝ) ≤ ((packedBlock base src (todo++done) v : ℕ) : ℝ) by
      exact_mod_cast packedBlock_suffix_le base src done todo v).trans_lt (hEnd v)
  · intro e he
    rw [hSource]
    exact (show (base : ℝ)*(src e.1 : ℝ) ≤ ((packedBlock base src (todo++done) e.2 : ℕ) : ℝ) by
      exact_mod_cast packedBlock_increment_le base src (todo++done) e he).trans_lt (hEnd e.2)

open Cost (Counted)

/-- The actual batch, augmented with the input lists of its packed calls. -/
def traceBatch (P : Input n) (marks : List (Mark n)) (U b : ℕ) :
    Counted (Option (BatchAnswer n)) × List (List (Mark n)) :=
  let shared := ScheduleCost.prepare P
  let blocks := shared.out.blocks
  let word := listedWordRun P blocks U b marks
  let base := fieldPower 2 (16*(U+1)*b)
  let bound := polygonLength base.out word.out (4*U)
  let setupSteps := shared.steps+word.steps+base.steps+bound.steps+16
  match bound.out with
  | none => (⟨none, setupSteps⟩, [marks])
  | some k =>
    let search := MarkBisection.tracedRun (testedLength P blocks U b k) marks
    let result : Counted (Option (BatchAnswer n)) := match search.1.out.mark with
      | none => ⟨none, setupSteps+search.1.steps⟩
      | some mark =>
        let result := recoverMarked P blocks mark
        ⟨result.out.map (fun vertices => ⟨mark, vertices⟩), setupSteps+search.1.steps+result.steps+8⟩
    (result, search.2)

theorem traceBatch_run (P : Input n) (marks : List (Mark n)) (U b : ℕ) :
    (traceBatch P marks U b).1 = runBatch P marks U b := by
  unfold traceBatch runBatch
  dsimp only
  split <;> simp_all only [MarkBisection.tracedRun_ref] <;> rfl

theorem traceBatch_sublist (P : Input n) (marks : List (Mark n)) (U b : ℕ) (hPos : 0 < marks.length)
    (xs : List (Mark n)) (hx : xs ∈ (traceBatch P marks U b).2) : 0 < xs.length ∧ xs.Sublist marks := by
  unfold traceBatch at hx
  dsimp only at hx
  split at hx
  · obtain rfl : xs = marks := List.mem_singleton.mp hx
    exact ⟨hPos, List.Sublist.refl _⟩
  · simp only [MarkBisection.tracedRun_ref] at hx
    exact MarkBisection.testedLists_sublist _ _ hPos xs hx

end ConvexLean.PackedCounts

namespace ConvexLean.FastOrdinary

open StartWindows (wordBits wordBits_pos wordBits_bound inRun startDriver intervalSelector SelectsGlobal)
open CrossingBound (pairSlopes)
open PackedCounts (Mark Event batchEventsRun arrayFold radixPowers arrayInitial)
open PackedCounts.PackedStarts (prepared_targets_length targetMarks)

variable {n : ℕ}

/-- One spare bit also accommodates doubling a bounded packed accumulator. -/
def packedRunBits (n : ℕ) : ℕ := 2990080000000000*(n^2*(wordBits n)^2)+1

theorem selected_trialExponent_lt (Q : Input n) (hx : Function.Injective fun i => (Q.pt i).1)
    (hU : 0 < (Estimate.estimate Q).out) (hUn : (Estimate.estimate Q).out ≤ n) (tag : Bool)
    (r : ℕ)
    (hr : r ≤ (targetMarks (startDriver Q .packed (fun tag => intervalSelector (inRun Q tag))
      (fun tag => RayRank.sortedMarks (pairSlopes (inRun Q tag)))).out.2 tag).length) :
    (16*((Estimate.estimate Q).out+1)*wordBits n)*(4*(Estimate.estimate Q).out+1)*(2*r-1) < packedRunBits n := by
  have hRadix := packed_selected_radix_bits Q hx hU hUn tag
  have hSize := Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 hr) 1
  have hActive := Nat.mul_le_mul_left ((16*((Estimate.estimate Q).out+1)*wordBits n)*(4*(Estimate.estimate Q).out+1)) hSize
  have hCap := hActive.trans hRadix
  unfold packedRunBits
  omega

/-- The selected batch, and every sublist used by its measured bisection, use
    the same run-level bit budget at each counted array-sweep boundary. -/
theorem ranked_packed_prefix_fit (Q : Input n) (hx : Function.Injective fun i => (Q.pt i).1)
    {triangle : List (Fin n)} (hTriangle : (OrdinaryPrecheck.run Q).out = .hasTriangle triangle)
    (tag : Bool) (xs : List (Mark n)) (hPos : 0 < xs.length)
    (hSub : xs.Sublist (targetMarks (startDriver Q .packed (fun tag => intervalSelector (inRun Q tag))
      (fun tag => RayRank.sortedMarks (pairSlopes (inRun Q tag)))).out.2 tag))
    {pre post : List (Event (Fin n))}
    (hSplit : (batchEventsRun (inRun Q tag) (Directions.schedule (inRun Q tag)) (PackedCounts.listMarks xs)).out = pre++post) :
    let U := (Estimate.estimate Q).out
    let base : ℝ := 2^(16*(U+1)*wordBits n)
    let X := base^(4*U+1)
    let state := (arrayFold base (radixPowers X xs.length).out xs.length pre (arrayInitial n)).out
    (∀ v, ∃ k : ℕ, state.table.get v = k ∧ k < 2^packedRunBits n) ∧
      ∃ k : ℕ, state.total = k ∧ k < 2^packedRunBits n := by
  let A := inRun Q tag
  let select := fun tag => intervalSelector (inRun Q tag)
  let sorted := fun tag => RayRank.sortedMarks (pairSlopes (inRun Q tag))
  let targets := (startDriver Q .packed select sorted).out.2
  let U := (Estimate.estimate Q).out
  let capacity := (16*(U+1)*wordBits n)*(4*U+1)
  have hxTag (tag : Bool) : Function.Injective fun i => ((inRun Q tag).pt i).1 := by
    simpa only [StartWindows.inRun_x] using hx
  have hGlobal (tag : Bool) : SelectsGlobal (inRun Q tag) (select tag) :=
    StartWindows.fastWindowSelector_selectsGlobal _ (hxTag tag)
  obtain ⟨s, hSize, hPosition, hOptimal⟩ := OrdinaryPrecheck.triangle_outcome_maximum Q hTriangle
  obtain ⟨hEstimate, _, hSizeU⟩ := Estimate.estimate_bounds Q hx hSize hPosition hOptimal
  have hU : 0 < U := by change 3 ≤ U at hEstimate; omega
  have hUn : U ≤ n := hSizeU.trans (by simpa using s.card_le_univ)
  have hCard : xs.length ≤ n^3 := hSub.length_le.trans (prepared_targets_length Q select sorted hGlobal tag)
  have hRadix : capacity*(2*xs.length-1) < packedRunBits n := selected_trialExponent_lt Q hx hU hUn tag xs.length hSub.length_le
  have hTable : capacity*xs.length ≤ packedRunBits n :=
    (Nat.mul_le_mul_left capacity (by omega : xs.length ≤ 2*xs.length-1)).trans hRadix.le
  let p := (PackedCounts.listMarks xs ⟨0,hPos⟩).point
  obtain ⟨hVertices, total, hTotal, hTotalSize⟩ := PackedCounts.measured_prefix_registers (U := U)
    A (PackedCounts.listMarks xs) p (wordBits n) (hxTag tag)
    (ShortMark.inRun_chainBound Q tag (Estimate.estimate_chainBound Q hx)) hPos hCard (wordBits_pos n) (wordBits_bound n) hSplit
  refine ⟨?_, ⟨total, hTotal, hTotalSize.trans_le (Nat.pow_le_pow_right (by decide) hRadix.le)⟩⟩
  intro v
  obtain ⟨k, he, hk⟩ := hVertices v
  exact ⟨k, he, hk.trans_le (Nat.pow_le_pow_right (by decide) hTable)⟩

/-- The ranked input used by the actual packed entry point. -/
def packedRankedInput (P : Input n) : Input n :=
  (RankInput.run (CoordinateCost.run P).out (prepared_x_injective P)).out.input

def packedTargetMarks (Q : Input n) (tag : Bool) : List (Mark n) :=
  let sorted := fun tag => RayRank.sortedMarks (pairSlopes (inRun Q tag))
  let select := fun tag => intervalSelector (inRun Q tag)
  targetMarks (startDriver Q .packed select sorted).out.2 tag

theorem packedRunBits_log (n : ℕ) :
    packedRunBits n ≤ 2990080000000001*((n+1)^2*(n.log2+2)^2) := by
  let A := (n+1)^2*(n.log2+2)^2
  have hN := Nat.pow_le_pow_left (Nat.le_succ n) 2
  have hBits := Nat.pow_le_pow_left (OrdinaryWordCoverage.wordBits_log n) 2
  have hProduct : n^2*(wordBits n)^2 ≤ A := Nat.mul_le_mul hN hBits
  have hA : 1 ≤ A := Nat.mul_pos (by positivity) (by positivity)
  unfold packedRunBits
  change 2990080000000000 * (n^2*(wordBits n)^2)+1 ≤ (2990080000000000+1)*A
  rw [Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hProduct) hA

/-- This applies to the original batch and the precise smaller batches
    visited by its measured bisection after the full solver's preparation. -/
theorem run_packed_tested_registers (P : Input n) (tag : Bool) (xs : List (Mark n)) :
    let Q := packedRankedInput P
    let U := (Estimate.estimate Q).out
    let marks := packedTargetMarks Q tag
    (∀ triangle, (OrdinaryPrecheck.run Q).out = .hasTriangle triangle → 0 < marks.length →
      xs ∈ (PackedCounts.traceBatch (inRun Q tag) marks U (wordBits n)).2 →
      ∀ pre post : List (Event (Fin n)),
        (batchEventsRun (inRun Q tag) (ScheduleCost.prepare (inRun Q tag)).out.blocks
          (PackedCounts.listMarks xs)).out = pre++post →
        let base : ℝ := 2^(16*(U+1)*wordBits n)
        let X := base^(4*U+1)
        let state := (arrayFold base (radixPowers X xs.length).out xs.length pre (arrayInitial n)).out
        (∀ v, ∃ k : ℕ, state.table.get v = k ∧ k < 2^packedRunBits n) ∧
          ∃ k : ℕ, state.total = k ∧ k < 2^packedRunBits n) := by
  let Q := packedRankedInput P
  let U := (Estimate.estimate Q).out
  let marks := packedTargetMarks Q tag
  have hX : Function.Injective fun i => (Q.pt i).1 :=
    (RankInput.run (CoordinateCost.run P).out (prepared_x_injective P)).out.input_x_injective
  dsimp only
  intro triangle hTriangle hPos hTrace pre post hSplit
  obtain ⟨hSize, hSub⟩ := PackedCounts.traceBatch_sublist (inRun Q tag) marks U (wordBits n) hPos xs hTrace
  rw [ScheduleCost.prepare_out] at hSplit
  exact ranked_packed_prefix_fit Q hX hTriangle tag xs hSize hSub hSplit

theorem run_packed_optimal_time_bits (P : Input n) :
    Optimal P (run P .packed).out ∧
      ((run P .packed).steps : ℝ) ≤ (656000000 * selectionFactor + 3500) *
        PackedCounts.PackedStarts.paperRate (n+1) (wordBits n) ∧
      packedRunBits n ≤ 2990080000000001*((n+1)^2*(n.log2+2)^2) :=
  ⟨run_optimal P .packed, run_packed_steps P, packedRunBits_log n⟩

end ConvexLean.FastOrdinary
