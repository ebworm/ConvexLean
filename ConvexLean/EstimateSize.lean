import ConvexLean.EstimateSweep
import ConvexLean.ScheduleCost
import ConvexLean.StartRuns
import ConvexLean.TurnBounds

/-! Compute the largest number of vertices in either kind of monotone
    chain by reusing the sorted rightward direction blocks in both orders. -/
noncomputable section
namespace ConvexLean.Estimate

open scoped List

open Cost (Counted)
open Directions (Rightward edgeSlope Grouped)
open Scan (Edge Safe Selected Path Walk)

variable {n : Nat}

private def isRightBlock (P : Input n) : List (Edge (Fin n)) → Bool
  | [] => false
  | e :: _ => decide ((P.pt e.1).1 < (P.pt e.2).1)

private def retainRight (P : Input n) : List (List (Edge (Fin n))) → Counted (List (List (Edge (Fin n))))
  | [] => ⟨[], 4⟩
  | b :: bs =>
    let rest := retainRight P bs
    let out := if isRightBlock P b then b :: rest.out else rest.out
    ⟨out, rest.steps + 32⟩

private theorem retainRight_out (P : Input n) (bs : List (List (Edge (Fin n)))) :
    (retainRight P bs).out = bs.filter (isRightBlock P) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [retainRight, List.filter_cons, ih]

private theorem retainRight_steps (P : Input n) (bs : List (List (Edge (Fin n)))) :
    (retainRight P bs).steps = 32 * bs.length + 4 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [retainRight, ih, List.length_cons, Nat.mul_succ]

private theorem filter_flatten_le {A : Type} (keep : List A → Bool) (bs : List (List A)) :
    (bs.filter keep).flatten.length ≤ bs.flatten.length := by
  induction bs with
  | nil => simp
  | cons b bs ih => cases h : keep b <;> simp [h] at ih ⊢ <;> omega

private theorem flatten_reverse_length {A : Type} (bs : List (List A)) :
    bs.reverse.flatten.length = bs.flatten.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [List.reverse_cons, List.flatten_append, ih, Nat.add_comm]

private def reverseBlocks {A : Type} (acc : List A) : List A → Counted (List A)
  | [] => ⟨acc, 4⟩
  | x :: xs =>
    let rest := reverseBlocks (x :: acc) xs
    ⟨rest.out, rest.steps + 12⟩

private theorem reverseBlocks_out {A : Type} (acc xs : List A) : (reverseBlocks acc xs).out = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => simp [reverseBlocks, ih, List.reverse_cons, List.append_assoc]

private theorem reverseBlocks_steps {A : Type} (acc xs : List A) :
    (reverseBlocks acc xs).steps = 12 * xs.length + 4 := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => simp only [reverseBlocks, ih, List.length_cons, Nat.mul_succ]

private def rights (P : Input n) : List (List (Edge (Fin n))) :=
  (Directions.schedule P).filter (isRightBlock P)

private theorem rights_grouped (P : Input n) : Grouped (Directions.direction P) (rights P) := by
  have h := Directions.schedule_grouped P
  have hsub : rights P <+ Directions.schedule P := List.filter_sublist
  exact ⟨fun he => h.nonempty (hsub.subset he), fun b hb => h.homogeneous b (hsub.subset hb), h.ordered.sublist hsub⟩

private theorem rights_reverse_grouped (P : Input n) :
    Grouped (fun e => OrderDual.toDual (Directions.direction P e)) (rights P).reverse := by
  have h := rights_grouped P
  refine ⟨fun hn => h.nonempty (List.mem_reverse.mp hn), ?_, ?_⟩
  · intro g hg e he f hf
    exact congrArg OrderDual.toDual (h.homogeneous _ (List.mem_reverse.mp hg) e he f hf)
  · exact List.pairwise_reverse.mpr (h.ordered.imp fun hh e he f hf => hh f hf e he)

private theorem block_side {P : Input n} {b : List (Edge (Fin n))} (hb : b ∈ Directions.schedule P)
    {e : Edge (Fin n)} (he : e ∈ b) : isRightBlock P b ↔ Rightward P e := by
  cases b with
  | nil => simp at he
  | cons f fs =>
    have hd := (Directions.schedule_grouped P).homogeneous _ hb f List.mem_cons_self e he
    have hHalf := (Directions.same_direction_iff.mp hd).1
    simp only [isRightBlock, decide_eq_true_eq]
    rw [← Directions.half_eq_zero (P := P) (e := f), hHalf]
    exact Directions.half_eq_zero

private theorem rights_flatten (P : Input n) (e : Edge (Fin n)) : e ∈ (rights P).flatten ↔ Rightward P e := by
  constructor
  · intro h
    obtain ⟨b, hb, he⟩ := List.mem_flatten.mp h
    have hm := List.mem_filter.mp hb
    exact (block_side hm.1 he).mp hm.2
  · intro h
    have hLoop : e.1 ≠ e.2 := fun he => h.ne (congrArg (fun v => (P.pt v).1) he)
    have hFull := (Directions.schedule_flatten_perm P).mem_iff.mpr (Directions.mem_allEdges.mpr hLoop)
    obtain ⟨b, hb, he⟩ := List.mem_flatten.mp hFull
    exact List.mem_flatten.mpr ⟨b, List.mem_filter.mpr ⟨hb, (block_side hb he).mpr h⟩, he⟩

private theorem rights_flatten_reverse (P : Input n) (e : Edge (Fin n)) :
    e ∈ (rights P).reverse.flatten ↔ Rightward P e := by
  simpa only [List.mem_flatten, List.mem_reverse] using rights_flatten P e

private theorem rights_safe (P : Input n) (hx : Function.Injective fun i => (P.pt i).1) :
    ∀ b ∈ rights P, Safe b := fun b hb => Directions.schedule_safe hx b (List.mem_filter.mp hb).1

def SlopeChain (P : Input n) (descending : Bool) (a b : Fin n) (es : List (Edge (Fin n))) : Prop :=
  Path a b es ∧ (∀ e ∈ es, Rightward P e) ∧
    es.Pairwise (fun e f => if descending then edgeSlope P f < edgeSlope P e else edgeSlope P e < edgeSlope P f)

private theorem rights_walk_iff (P : Input n) (descending : Bool) (a b : Fin n) (es : List (Edge (Fin n))) :
    Walk a (if descending then (rights P).reverse else rights P) b es ↔ SlopeChain P descending a b es := by
  cases descending with
  | false =>
    change (Selected (rights P) es ∧ Path a b es) ↔ _
    rw [Directions.selected_iff_ordered (rights_grouped P)]
    have hPair (e f : Edge (Fin n)) (he : Rightward P e) (hf : Rightward P f) :
        Directions.direction P e < Directions.direction P f ↔ edgeSlope P e < edgeSlope P f := by
      change Directions.directionLT P e f ↔ _
      rw [Directions.directionLT_iff, Directions.half_eq_zero.mpr he, Directions.half_eq_zero.mpr hf]
      simp [edgeSlope]
    constructor
    · rintro ⟨⟨hSorted, hMem⟩, hPath⟩
      have hm : ∀ e ∈ es, Rightward P e := fun e he => (rights_flatten P e).mp (hMem he)
      exact ⟨hPath, hm, List.Pairwise.imp_of_mem (fun {e f} he hf h => (hPair e f (hm e he) (hm f hf)).mp h) hSorted⟩
    · rintro ⟨hPath, hm, hSorted⟩
      exact ⟨⟨List.Pairwise.imp_of_mem (fun {e f} he hf h => (hPair e f (hm e he) (hm f hf)).mpr h) hSorted,
        fun e he => (rights_flatten P e).mpr (hm e he)⟩, hPath⟩
  | true =>
    change (Selected (rights P).reverse es ∧ Path a b es) ↔ _
    rw [Directions.selected_iff_ordered (rights_reverse_grouped P)]
    have hPair (e f : Edge (Fin n)) (he : Rightward P e) (hf : Rightward P f) :
        OrderDual.toDual (Directions.direction P e) < OrderDual.toDual (Directions.direction P f) ↔
          edgeSlope P f < edgeSlope P e := by
      change Directions.directionLT P f e ↔ _
      rw [Directions.directionLT_iff, Directions.half_eq_zero.mpr he, Directions.half_eq_zero.mpr hf]
      simp [edgeSlope]
    constructor
    · rintro ⟨⟨hSorted, hMem⟩, hPath⟩
      have hm : ∀ e ∈ es, Rightward P e := fun e he => (rights_flatten_reverse P e).mp (hMem he)
      exact ⟨hPath, hm, List.Pairwise.imp_of_mem (fun {e f} he hf h => (hPair e f (hm e he) (hm f hf)).mp h) hSorted⟩
    · rintro ⟨hPath, hm, hSorted⟩
      exact ⟨⟨List.Pairwise.imp_of_mem (fun {e f} he hf h => (hPair e f (hm e he) (hm f hf)).mpr h) hSorted,
        fun e he => (rights_flatten_reverse P e).mpr (hm e he)⟩, hPath⟩

def estimate (P : Input n) : Counted Nat :=
  let prepared := ScheduleCost.prepare P
  let right := retainRight P prepared.out.blocks
  let backward := reverseBlocks [] right.out
  let up := sweepSize right.out
  let down := sweepSize backward.out
  ⟨max up.out down.out, prepared.steps + right.steps + backward.steps + up.steps + down.steps + 16⟩

private def retainRightWith (rightward : Edge (Fin n) → Bool) :
    List (List (Edge (Fin n))) → Counted (List (List (Edge (Fin n))))
  | [] => ⟨[], 4⟩
  | b :: bs =>
    let rest := retainRightWith rightward bs
    let keep := match b with
      | [] => false
      | e :: _ => rightward e
    let out := if keep then b :: rest.out else rest.out
    ⟨out, rest.steps + 32⟩

private theorem retainRightWith_eq (P : Input n) (rightward : Edge (Fin n) → Bool)
    (h : ∀ e, rightward e = decide ((P.pt e.1).1 < (P.pt e.2).1)) (bs : List (List (Edge (Fin n)))) :
    retainRightWith rightward bs = retainRight P bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> (simp only [retainRightWith, retainRight, isRightBlock, ih, h]; rfl)

/-- Sweep both orders of the rightward blocks in a supplied direction schedule. -/
def estimateWith (prepared : Counted (ScheduleCost.Prepared n)) (rightward : Edge (Fin n) → Bool) : Counted Nat :=
  let right := retainRightWith rightward prepared.out.blocks
  let backward := reverseBlocks [] right.out
  let up := sweepSize right.out
  let down := sweepSize backward.out
  ⟨max up.out down.out, prepared.steps + right.steps + backward.steps + up.steps + down.steps + 16⟩

theorem estimateWith_ref (P : Input n) (prepared : Counted (ScheduleCost.Prepared n)) (rightward : Edge (Fin n) → Bool)
    (hPrep : prepared.out = (ScheduleCost.prepare P).out)
    (hRight : ∀ e, rightward e = decide ((P.pt e.1).1 < (P.pt e.2).1)) :
    (estimateWith prepared rightward).out = (estimate P).out ∧
      (estimateWith prepared rightward).steps + (ScheduleCost.prepare P).steps =
        (estimate P).steps + prepared.steps := by
  simp only [estimateWith, estimate, hPrep, retainRightWith_eq P rightward hRight, true_and]
  omega

theorem estimate_out (P : Input n) :
    (estimate P).out = max (sweepSize (rights P)).out (sweepSize (rights P).reverse).out := by
  simp [estimate, retainRight_out, reverseBlocks_out, ScheduleCost.prepare_out, rights]

theorem estimate_most (P : Input n) (hx : Function.Injective fun i => (P.pt i).1)
    {descending : Bool} {a b : Fin n} {es : List (Edge (Fin n))} (h : SlopeChain P descending a b es) :
    es.length + 1 ≤ (estimate P).out := by
  rw [estimate_out]
  have hw := (rights_walk_iff P descending a b es).mpr h
  cases descending with
  | false => exact (sweepSize_most (rights P) (rights_safe P hx) hw).trans (le_max_left ..)
  | true =>
    exact (sweepSize_most (rights P).reverse (fun b hb => rights_safe P hx b (List.mem_reverse.mp hb)) hw).trans
      (le_max_right ..)

theorem estimate_attained (P : Input n) (hx : Function.Injective fun i => (P.pt i).1) (hn : 0 < n) :
    ∃ descending a b es, SlopeChain P descending a b es ∧ (estimate P).out = es.length + 1 := by
  rw [estimate_out]
  by_cases hMax : (sweepSize (rights P).reverse).out ≤ (sweepSize (rights P)).out
  · rw [max_eq_left hMax]
    obtain ⟨a, b, es, h, he⟩ := sweepSize_attained (rights P) (rights_safe P hx) hn
    exact ⟨false, a, b, es, (rights_walk_iff P false a b es).mp h, he⟩
  · rw [max_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge hMax))]
    obtain ⟨a, b, es, h, he⟩ :=
      sweepSize_attained (rights P).reverse (fun b hb => rights_safe P hx b (List.mem_reverse.mp hb)) hn
    exact ⟨true, a, b, es, (rights_walk_iff P true a b es).mp h, he⟩

theorem estimate_steps (P : Input n) :
    (estimate P).steps ≤ (ScheduleCost.prepare P).steps + 116 * (n * n) + 64 * n + 64 := by
  let bs := Directions.schedule P
  let rt := rights P
  have hFlat : rt.flatten.length ≤ n * n := (filter_flatten_le (isRightBlock P) bs).trans
    (by rw [Directions.schedule_flatten_length]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hCount : bs.length ≤ n * n :=
    (SweepCost.length_le_edgeCount bs (Directions.schedule_grouped P).nonempty).trans
    (by rw [SweepCost.edgeCount_eq_flatten_length, Directions.schedule_flatten_length]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hRCount : rt.length ≤ n * n := (List.length_filter_le _ _).trans hCount
  simp only [estimate, ScheduleCost.prepare_out, retainRight_out, retainRight_steps, reverseBlocks_out,
    List.append_nil, reverseBlocks_steps, sweepSize_steps, List.length_reverse, flatten_reverse_length]
  change (ScheduleCost.prepare P).steps + (32 * bs.length + 4) + (12 * rt.length + 4) +
    (24 * rt.flatten.length + 12 * rt.length + 32 * n + 20) +
    (24 * rt.flatten.length + 12 * rt.length + 32 * n + 20) + 16 ≤ _
  omega

theorem estimate_steps_square_log (P : Input n) (b : Nat) (hb : 0 < b) (hlog : 2 * n ≤ 2 ^ b) :
    (estimate P).steps ≤ 1216 * ((n + 1) ^ 2 * b) := by
  have hPrepare := ScheduleCost.prepare_steps_square_log P b hb hlog
  have hScan : 116 * (n * n) + 64 * n + 64 ≤ 116 * ((n + 1) ^ 2 * b) := calc
    _ ≤ 116 * (n + 1) ^ 2 := by ring_nf; omega
    _ ≤ _ := by
      have hMul : (n + 1) ^ 2 * 1 ≤ (n + 1) ^ 2 * b := Nat.mul_le_mul_left _ hb
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left 116 hMul
  have hBoth := Nat.add_le_add hPrepare hScan
  exact (estimate_steps P).trans (by omega)

private theorem reflected_slope (P : Input n) (e : Edge (Fin n)) :
    edgeSlope (StartWindows.inRun P true) e = -edgeSlope P e := by
  change slope (reflect (P.pt e.1)) (reflect (P.pt e.2)) = _
  unfold edgeSlope slope reflect
  rw [show - (P.pt e.2).2 - - (P.pt e.1).2 = -((P.pt e.2).2 - (P.pt e.1).2) by ring, neg_div]

private theorem trail_of_cw {P : Input n} {p : Fin n} {vs : List (Fin n)} (hx : XSorted P (p :: vs))
    (h : CW P (p :: vs)) : (trail p vs).Pairwise (fun e f => edgeSlope P f < edgeSlope P e) := by
  have hx' : XSorted (StartWindows.inRun P true) (p :: vs) := hx
  have hTurns : CCW (StartWindows.inRun P true) (p :: vs) := by
    intro a b c hm
    change 0 < orient (reflect (P.pt a)) (reflect (P.pt b)) (reflect (P.pt c))
    rw [orient_reflect]
    exact neg_pos.mpr (h a b c hm)
  exact (trail_of_ccw hx' hTurns).imp (fun he => by simpa only [reflected_slope, neg_lt_neg_iff] using he)

theorem estimate_chainBound (P : Input n) (hx : Function.Injective fun i => (P.pt i).1) :
    ChainBound P (estimate P).out := by
  intro vs hSort hTurns
  cases vs with
  | nil => simp
  | cons a vs =>
    have hPath := trail_path a vs
    rcases hTurns with h | h
    · have hC : SlopeChain P false a (lastFrom a vs) (trail a vs) :=
        ⟨hPath, xSorted_trail hSort, trail_of_ccw hSort h⟩
      simpa using estimate_most P hx hC
    · have hC : SlopeChain P true a (lastFrom a vs) (trail a vs) :=
        ⟨hPath, xSorted_trail hSort, trail_of_cw hSort h⟩
      simpa using estimate_most P hx hC

private theorem short_ccw (P : Input n) (a b : Fin n) : CCW P [a, b] := by
  intro x y z h
  have hl := h.length_le
  simp at hl

private theorem short_cw (P : Input n) (a b : Fin n) : CW P [a, b] := by
  intro x y z h
  have hl := h.length_le
  simp at hl

theorem estimate_bounds (P : Input n) (hx : Function.Injective fun i => (P.pt i).1)
    {s : Finset (Fin n)} (hSize : 3 ≤ s.card) (hs : InConvexPosition (pts P s))
    (hBest : ∀ t : Finset (Fin n), InConvexPosition (pts P t) → t.card ≤ s.card) :
    let U := (estimate P).out
    3 ≤ U ∧ s.card ≤ 2 * U ∧ U ≤ s.card := by
  let U := (estimate P).out
  have hBound := estimate_chainBound P hx
  obtain ⟨a, b, lower, upper, hCh, hSet⟩ := position_split_chains P s hx hs (by omega)
  have hLower := hBound _ hCh.lowerSorted (Or.inl hCh.lowerTurns)
  have hUpper := hBound _ hCh.upperSorted (Or.inr hCh.upperTurns)
  have hTotal : s.card = lower.length + upper.length + 2 := by
    rw [← hSet, List.toFinset_card_of_nodup hCh.nodup_join]
    simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  simp only [List.length_cons, List.length_append, List.length_nil] at hLower hUpper
  have hU : 3 ≤ U := by omega
  refine ⟨hU, by omega, ?_⟩
  have hn : 0 < n := (by omega : 0 < s.card).trans_le (by simpa using Finset.card_le_univ s)
  obtain ⟨descending, p, q, es, ⟨hPath, hRight, hOrdered⟩, hLen⟩ := estimate_attained P hx hn
  have hNonempty : es ≠ [] := fun he => by simp [he] at hLen; omega
  obtain ⟨middle, hEdges⟩ := path_middle hPath hNonempty
  have hSorted := trail_xSorted (hEdges ▸ hRight)
  have hSub : [p, q] <+ p :: middle ++ [q] :=
    (List.Sublist.refl [p]).append ((List.nil_sublist middle).append (List.Sublist.refl [q]))
  have hEndpoints : XSorted P [p, q] := hSorted.sublist hSub
  have hCard : U = middle.length + 2 := by
    rw [hEdges, length_trail, List.length_append, List.length_singleton] at hLen
    exact hLen
  have hClose (lo up : List (Fin n)) (hArc : StrictChains P p q lo up)
      (hLength : (StartWindows.boundary p q lo up).length = U) : U ≤ s.card := by
    have hBig : 3 ≤ (StartWindows.boundary p q lo up).length := hLength.symm ▸ hU
    have hB := hBest _ (hArc.position_join hBig)
    rw [List.toFinset_card_of_nodup hArc.nodup_join] at hB
    exact hLength ▸ hB
  cases descending with
  | false =>
    have hCCW : CCW P (p :: middle ++ [q]) := ccw_of_trail hSorted (hEdges ▸ hOrdered)
    exact hClose middle [] ⟨hSorted, hEndpoints, hCCW, short_cw P p q⟩ (by simp [StartWindows.boundary, hCard])
  | true =>
    have hCW : CW P (p :: middle ++ [q]) := cw_of_decreasing_trail hSorted (hEdges ▸ hOrdered)
    exact hClose [] middle ⟨hEndpoints, hSorted, short_ccw P p q, hCW⟩ (by simp [StartWindows.boundary, hCard])

end ConvexLean.Estimate
