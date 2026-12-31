import ConvexLean.Solve
import ConvexLean.Coordinates
import ConvexLean.Chains
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.LinearCombination

/-! A linear-time check shared by the ordinary algorithms. Either a
triangle witnesses the nontrivial branch, or at most two vertices are optimal. -/

noncomputable section

namespace ConvexLean.OrdinaryPrecheck

open Cost (Counted)
open scoped List

variable {n : Nat}

def offLine (P : Input n) (a b : Fin n) : List (Fin n) → Counted (Option (Fin n × ℝ))
  | [] => ⟨none, 4⟩
  | c :: cs =>
    let turn := orient (P.pt a) (P.pt b) (P.pt c)
    if turn = 0 then
      let next := offLine P a b cs
      ⟨next.out, next.steps + 24⟩
    else ⟨some (c, turn), 24⟩

def OffLineSpec (P : Input n) (a b : Fin n) (xs : List (Fin n)) : Option (Fin n × ℝ) → Prop
  | none => ∀ c ∈ xs, orient (P.pt a) (P.pt b) (P.pt c) = 0
  | some (c, value) => c ∈ xs ∧ value = orient (P.pt a) (P.pt b) (P.pt c) ∧ value ≠ 0

theorem offLine_spec (P : Input n) (a b : Fin n) (xs : List (Fin n)) :
    OffLineSpec P a b xs (offLine P a b xs).out := by
  induction xs with
  | nil => simp [offLine, OffLineSpec]
  | cons c cs ih =>
    by_cases hc : orient (P.pt a) (P.pt b) (P.pt c) = 0
    · simp only [offLine, ite_eq_left hc]
      cases he : (offLine P a b cs).out with
      | none =>
        rw [he] at ih
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hc
        · exact ih z hz
      | some found =>
        obtain ⟨z, value⟩ := found
        rw [he] at ih
        obtain ⟨hz, heq, hne⟩ := ih
        exact ⟨List.mem_cons_of_mem _ hz, heq, hne⟩
    · simp [offLine, hc, OffLineSpec]

theorem offLine_steps (P : Input n) (a b : Fin n) (xs : List (Fin n)) :
    (offLine P a b xs).steps ≤ 24 * xs.length + 4 := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    by_cases hc : orient (P.pt a) (P.pt b) (P.pt c) = 0
    · simp only [offLine, ite_eq_left hc, List.length_cons]
      omega
    · simp only [offLine, ite_eq_right hc, List.length_cons]
      omega

private theorem under_two_of_no_turn (Q : Input n)
    (hZero : ∀ x y z : Fin n, orient (Q.pt x) (Q.pt y) (Q.pt z) = 0)
    (vertices : List (Fin n)) (h : CCW Q vertices ∨ CW Q vertices) : vertices.length ≤ 2 := by
  cases vertices with
  | nil => change 0 ≤ 2; decide
  | cons a rs =>
    cases rs with
    | nil => change 1 ≤ 2; decide
    | cons b tail =>
      cases tail with
      | nil => change 2 ≤ 2; decide
      | cons c rest =>
        have hSub : [a, b, c] <+ a :: b :: c :: rest :=
          ((List.nil_sublist rest).cons_cons c |>.cons_cons b |>.cons_cons a)
        rcases h with h | h
        · have ho := h a b c hSub
          rw [hZero] at ho
          exact (lt_irrefl 0 ho).elim
        · have ho := h a b c hSub
          rw [hZero] at ho
          exact (lt_irrefl 0 ho).elim

/-- Use a hypothetical shear only in the proof. The check itself uses the
original coordinates and never computes pair slopes. -/
theorem collinear_size_le (P : Input n) (a b : Fin n) (hab : a ≠ b)
    (hZero : ∀ c, orient (P.pt a) (P.pt b) (P.pt c) = 0)
    (s : Finset (Fin n)) (hs : InConvexPosition (pts P s)) : s.card ≤ 2 := by
  let Q := sheared P
  have hx : Function.Injective fun i => (Q.pt i).1 := sheared_x_injective P
  have hd : (Q.pt b).1 - (Q.pt a).1 ≠ 0 := sub_ne_zero.mpr (fun h => hab (hx h.symm))
  have hQZero (i : Fin n) : orient (Q.pt a) (Q.pt b) (Q.pt i) = 0 := by
    change orient (shear (shearCoefficient P) (P.pt a)) (shear (shearCoefficient P) (P.pt b))
      (shear (shearCoefficient P) (P.pt i)) = 0
    rw [orient_shear, hZero]
  have hAll (i j k : Fin n) : orient (Q.pt i) (Q.pt j) (Q.pt k) = 0 := by
    have hi := hQZero i
    have hj := hQZero j
    have hk := hQZero k
    have h : ((Q.pt b).1 - (Q.pt a).1) * orient (Q.pt i) (Q.pt j) (Q.pt k) = 0 := by
      unfold orient at hi hj hk ⊢
      linear_combination ((Q.pt j).1 - (Q.pt i).1) * (hk - hi) -
        ((Q.pt k).1 - (Q.pt i).1) * (hj - hi)
    exact (mul_eq_zero.mp h).resolve_left hd
  by_contra! hLarge
  obtain ⟨p, q, lo, up, hCh, hSet⟩ := position_split_chains Q s hx
    ((position_sheared_iff P s).mpr hs) (by omega)
  have hl := under_two_of_no_turn Q hAll _ (Or.inl hCh.lowerTurns)
  have hu := under_two_of_no_turn Q hAll _ (Or.inr hCh.upperTurns)
  have hcard := List.toFinset_card_of_nodup hCh.nodup_join
  rw [hSet] at hcard
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_reverse] at hl hu hcard
  omega

inductive Result (n : Nat)
  | solved (vertices : List (Fin n))
  | hasTriangle (vertices : List (Fin n))

private def orderTriangle (a b c : Fin n) (turn : ℝ) : List (Fin n) :=
  if 0 < turn then [a, b, c] else [b, a, c]

def run (P : Input n) : Counted (Result n) :=
  let points := List.finRange n
  match points with
  | a :: b :: rest =>
    let found := offLine P a b rest
    match found.out with
    | none => ⟨.solved [a, b], 8 * n + found.steps + 16⟩
    | some (c, turn) => ⟨.hasTriangle (orderTriangle a b c turn), 8 * n + found.steps + 24⟩
  | points => ⟨.solved points, 8 * n + 16⟩

def Spec (P : Input n) : Result n → Prop
  | .solved vertices => vertices.length ≤ 2 ∧ Optimal P vertices
  | .hasTriangle vertices =>
    vertices.length = 3 ∧ vertices.Nodup ∧ CCW P vertices ∧ InConvexPosition (pts P vertices.toFinset)

private theorem ccw_triple (P : Input n) (a b c : Fin n) (h : 0 < orient (P.pt a) (P.pt b) (P.pt c)) :
    CCW P [a, b, c] := by
  intro x y z hs
  have he : [x, y, z] = [a, b, c] := hs.eq_of_length_le (by simp)
  obtain ⟨rfl, rfl, rfl⟩ : x = a ∧ y = b ∧ z = c := by simpa using he
  exact h

private theorem solved_spec (P : Input n) (vs : List (Fin n)) (hn : vs.Nodup)
    (hSmall : vs.length ≤ 2) (hBest : ∀ s, InConvexPosition (pts P s) → s.card ≤ vs.length) :
    Spec P (.solved vs) :=
  ⟨hSmall, hn, Solve.short_order P vs hSmall, Solve.short_position P vs hn hSmall, hBest⟩

theorem run_verified (P : Input n) : Spec P (run P).out := by
  let points := List.finRange n
  have hN : points.Nodup := List.nodup_finRange n
  have hLen : points.length = n := List.length_finRange
  have hAll (c : Fin n) : c ∈ points := List.mem_finRange c
  change Spec P (match points with
    | a :: b :: rest =>
      let found := offLine P a b rest
      match found.out with
      | none => (⟨Result.solved [a, b], 8 * n + found.steps + 16⟩ : Counted (Result n))
      | some (c, turn) => ⟨Result.hasTriangle (orderTriangle a b c turn), 8 * n + found.steps + 24⟩
    | points => ⟨Result.solved points, 8 * n + 16⟩).out
  cases h : points with
  | nil =>
    have hs : ([] : List (Fin n)).length = n := h ▸ hLen
    apply solved_spec P [] List.nodup_nil (by simp)
    intro s _
    have hb : s.card ≤ n := by simpa using Finset.card_le_univ s
    exact hb.trans (Nat.le_of_eq hs.symm)
  | cons a rs =>
    cases rs with
    | nil =>
      have hs : ([a] : List (Fin n)).length = n := h ▸ hLen
      apply solved_spec P [a] (by simp) (by simp)
      intro s _
      have hb : s.card ≤ n := by simpa using Finset.card_le_univ s
      exact hb.trans (Nat.le_of_eq hs.symm)
    | cons b rest =>
      have hn : (a :: b :: rest).Nodup := h ▸ hN
      have hab : a ≠ b := fun he => (List.nodup_cons.mp hn).1 (by simp [he])
      have hSpec := offLine_spec P a b rest
      cases hFound : (offLine P a b rest).out with
      | none =>
        rw [hFound] at hSpec
        simp only [hFound]
        refine solved_spec P [a, b] (by simp [hab]) (by simp) ?_
        intro s hs
        apply collinear_size_le P a b hab _ s hs
        intro c
        have hm : c ∈ a :: b :: rest := h ▸ hAll c
        rcases List.mem_cons.mp hm with rfl | hm
        · simp [orient]
        · rcases List.mem_cons.mp hm with rfl | hm
          · simp [orient, mul_comm]
          · exact hSpec c hm
      | some result =>
        obtain ⟨c, turn⟩ := result
        rw [hFound] at hSpec
        obtain ⟨hc, he, hnz⟩ := hSpec
        have hac : a ≠ c := fun hex => (List.nodup_cons.mp hn).1 (by simp [hex, hc])
        have hbc : b ≠ c := fun hex => (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1 (by simpa [hex] using hc)
        by_cases hPos : 0 < turn
        · have hccw := ccw_triple P a b c (he ▸ hPos)
          simp only [hFound, orderTriangle, ite_eq_left hPos]
          exact ⟨rfl, by simp [hab, hac, hbc], hccw, position_of_ccw hccw (by simp)⟩
        · have hNeg : turn < 0 := lt_of_le_of_ne (le_of_not_gt hPos) hnz
          have hccw : CCW P [b, a, c] := by
            apply ccw_triple
            rw [orient_swap, ← he]
            exact neg_pos.mpr hNeg
          simp only [hFound, orderTriangle, ite_eq_right hPos]
          exact ⟨rfl, by simp [Ne.symm hab, hac, hbc], hccw, position_of_ccw hccw (by simp)⟩

theorem run_steps (P : Input n) : (run P).steps ≤ 32 * n + 32 := by
  unfold run
  dsimp only
  split
  · rename_i a b rest h
    have hLen : (List.finRange n).length = n := List.length_finRange
    rw [h] at hLen
    have hs := offLine_steps P a b rest
    split
    · change 8 * n + (offLine P a b rest).steps + 16 ≤ _
      simp only [List.length_cons] at hLen
      omega
    · change 8 * n + (offLine P a b rest).steps + 24 ≤ _
      simp only [List.length_cons] at hLen
      omega
  · change 8 * n + 16 ≤ _
    omega

/-- A nontrivial outcome supplies the finite maximal set needed by the
start-selection correctness theorem. -/
theorem triangle_outcome_maximum (P : Input n) {vertices : List (Fin n)}
    (h : (run P).out = .hasTriangle vertices) :
    ∃ s : Finset (Fin n), 3 ≤ s.card ∧ InConvexPosition (pts P s) ∧
      ∀ t, InConvexPosition (pts P t) → t.card ≤ s.card := by
  classical
  have ht := run_verified P
  rw [h] at ht
  obtain ⟨hlen, hn, _, hpos⟩ := ht
  let choices : Finset (Finset (Fin n)) := Finset.univ.filter fun s => InConvexPosition (pts P s)
  have hmem (t : Finset (Fin n)) :
      t ∈ choices ↔ InConvexPosition (pts P t) := by simp [choices]
  obtain ⟨s, hs, hmax⟩ :=
    choices.exists_max_image Finset.card ⟨vertices.toFinset, (hmem _).mpr hpos⟩
  have hsmall := hmax vertices.toFinset ((hmem _).mpr hpos)
  rw [List.toFinset_card_of_nodup hn, hlen] at hsmall
  exact ⟨s, hsmall, (hmem _).mp hs, fun t ht => hmax t ((hmem _).mpr ht)⟩

end ConvexLean.OrdinaryPrecheck
