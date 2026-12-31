import ConvexLean.Cost
import ConvexLean.Spec
import Mathlib.Tactic.Linarith

/-! A measured monotone sum for one row of the sparse empty-hole recurrence.
    Both lists are in the order in which the angular sweep visits them. -/
namespace ConvexLean.MonotoneHoleRow

open Cost (Counted)

variable {A B : Type}

private def consume (test : B → Bool) (weight : B → ℕ) : List B → ℕ → Counted (ℕ × List B)
  | [], acc => ⟨(acc, []), 4⟩
  | b :: bs, acc =>
    if test b then
      let later := consume test weight bs (acc + weight b)
      ⟨later.out, later.steps + 12⟩
    else ⟨(acc, b :: bs), 8⟩

private theorem consume_spec (test : B → Bool) (weight : B → ℕ) (rows : List B) (acc : ℕ)
    (hOrder : rows.Pairwise (fun a b => test b = true → test a = true)) :
    let result := consume test weight rows acc
    ∃ taken : List B, rows = taken ++ result.out.2 ∧ result.out.1 = acc+(taken.map weight).sum ∧
      (∀ b ∈ taken, test b = true) ∧ (∀ b ∈ result.out.2, test b ≠ true) ∧
      result.steps ≤ 12*taken.length+8 := by
  induction rows generalizing acc with
  | nil => exact ⟨[], rfl, by simp [consume], by simp, by simp [consume], by change 4 ≤ 8; decide⟩
  | cons b rows ih =>
    obtain ⟨hFirst, hRest⟩ := List.pairwise_cons.mp hOrder
    by_cases hTest : test b = true
    · let later := consume test weight rows (acc+weight b)
      obtain ⟨taken,hRows,hSum,hTaken,hRemain,hFee⟩ := ih (acc+weight b) hRest
      have hCost : later.steps ≤ 12*taken.length+8 := hFee
      simp only [consume, ite_eq_left hTest]
      refine ⟨b::taken, congrArg (b :: ·) hRows, ?_, ?_, hRemain, ?_⟩
      · change later.out.1 = acc+(weight b+(taken.map weight).sum)
        have h : later.out.1 = acc+weight b+(taken.map weight).sum := hSum
        rw [h, Nat.add_assoc]
      · intro c hc
        rcases List.mem_cons.mp hc with he | he
        · simpa only [he] using hTest
        · exact hTaken c he
      · change later.steps+12 ≤ 12*(taken.length+1)+8
        omega
    · simp only [consume, ite_eq_right hTest]
      refine ⟨[], rfl, by simp, by simp, ?_, by change 8 ≤ 8; decide⟩
      intro c hc ht
      rcases List.mem_cons.mp hc with he | he
      · exact hTest (he ▸ ht)
      · exact hTest (hFirst c he ht)

private theorem filter_true (test : B → Bool) (xs : List B) (h : ∀ b ∈ xs, test b = true) :
    xs.filter test = xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    have hb := h b List.mem_cons_self
    have ht := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    simp [List.filter_cons, hb, ht]

private theorem filter_false (test : B → Bool) (xs : List B) (h : ∀ b ∈ xs, test b ≠ true) :
    xs.filter test = [] := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    have hb := Bool.eq_false_of_not_eq_true (h b List.mem_cons_self)
    have ht := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    simp [List.filter_cons, hb, ht]

/-- Reuse the sum of already accepted outgoing edges for the next query. -/
private def sweep (accept : A → B → Bool) (weight : B → ℕ) (base : ℕ) :
    List A → List B → ℕ → Counted (List ℕ)
  | [], _, _ => ⟨[], 4⟩
  | a::as, bs, acc =>
    let next := consume (accept a) weight bs acc
    let rest := sweep accept weight base as next.out.2 next.out.1
    ⟨(base+next.out.1)::rest.out, next.steps+rest.steps+16⟩

private theorem sweep_spec (accept : A → B → Bool) (weight : B → ℕ) (base : ℕ)
    (as : List A) (all taken remain : List B) (hSplit : all = taken++remain)
    (hTaken : ∀ a ∈ as, ∀ b ∈ taken, accept a b = true)
    (hAcross : as.Pairwise (fun a a' => ∀ b, accept a b = true → accept a' b = true))
    (hWithin : ∀ a ∈ as, all.Pairwise (fun b b' => accept a b' = true → accept a b = true)) :
    let result := sweep accept weight base as remain (taken.map weight).sum
    result.out = as.map (fun a => base+((all.filter (accept a)).map weight).sum) ∧
      result.steps ≤ 24*as.length+12*remain.length+4 := by
  induction as generalizing taken remain with
  | nil => exact ⟨rfl, by change 4 ≤ 24*0+12*remain.length+4; omega⟩
  | cons a as ih =>
    let advance := consume (accept a) weight remain (taken.map weight).sum
    have hRemaining : remain.Sublist all := by rw [hSplit]; exact List.sublist_append_right taken remain
    have hRemainingOrder := (hWithin a List.mem_cons_self).sublist hRemaining
    obtain ⟨added,hSplit',hSum,hAdded,hNo,hCost⟩ :=
      consume_spec (accept a) weight remain (taken.map weight).sum hRemainingOrder
    have hRest : remain = added++advance.out.2 := hSplit'
    have hAccepted : (all.filter (accept a)) = taken++added := by
      rw [hSplit, hRest, List.filter_append, List.filter_append, filter_true _ _ (hTaken a List.mem_cons_self),
        filter_true _ _ hAdded, filter_false _ _ hNo, List.append_nil]
    have hAccumulator : advance.out.1 = ((taken++added).map weight).sum := by
      rw [List.map_append, List.sum_append]
      exact hSum
    have hAll : all = (taken++added)++advance.out.2 := by rw [hSplit,hRest,List.append_assoc]
    obtain ⟨hPropagate, hTail⟩ := List.pairwise_cons.mp hAcross
    have hPrev (a' : A) (ha' : a' ∈ as) (b : B) (hb : b ∈ taken++added) : accept a' b = true := by
      rcases List.mem_append.mp hb with h | h
      · exact hTaken a' (List.mem_cons_of_mem _ ha') b h
      · exact hPropagate a' ha' b (hAdded b h)
    obtain ⟨hOutput,hSteps⟩ := ih (taken++added) advance.out.2 hAll hPrev hTail
      (fun a' ha' => hWithin a' (List.mem_cons_of_mem _ ha'))
    let later := sweep accept weight base as advance.out.2 advance.out.1
    have hBudget : advance.steps ≤ 12*added.length+8 := hCost
    have hLater : later.steps ≤ 24*as.length+12*advance.out.2.length+4 := by
      simpa only [later,hAccumulator] using hSteps
    have hList : later.out = as.map (fun a' => base+((all.filter (accept a')).map weight).sum) := by
      simpa only [later,hAccumulator] using hOutput
    have hLen := congrArg List.length hRest
    simp only [List.length_append] at hLen
    change (base+advance.out.1)::later.out = _ ∧
      advance.steps+later.steps+16 ≤ 24*(as.length+1)+12*remain.length+4
    exact ⟨by rw [hList,hAccumulator,List.map_cons,hAccepted], by omega⟩

def run (accept : A → B → Bool) (weight : B → ℕ) (base : ℕ) (incoming : List A) (outgoing : List B) :
    Counted (List ℕ) := sweep accept weight base incoming outgoing 0

theorem run_ref (accept : A → B → Bool) (weight : B → ℕ) (base : ℕ) (incoming : List A) (outgoing : List B)
    (hAcross : incoming.Pairwise (fun a a' => ∀ b, accept a b = true → accept a' b = true))
    (hWithin : ∀ a ∈ incoming, outgoing.Pairwise (fun b b' => accept a b' = true → accept a b = true)) :
    (run accept weight base incoming outgoing).out = incoming.map (fun a => base+((outgoing.filter (accept a)).map weight).sum) ∧
      (run accept weight base incoming outgoing).steps ≤ 24*incoming.length+12*outgoing.length+4 :=
  sweep_spec accept weight base incoming outgoing [] outgoing rfl (by simp) hAcross hWithin

/-- Descending thresholds and keys give the two monotonicity conditions. -/
theorem run_threshold {K : Type} [LinearOrder K] (cut : A → K) (key : B → K)
    (weight : B → ℕ) (base : ℕ) (incoming : List A) (outgoing : List B)
    (hCut : incoming.Pairwise fun a a' => cut a' ≤ cut a)
    (hKey : outgoing.Pairwise fun b b' => key b' ≤ key b) :
    (run (fun a b => decide (cut a < key b)) weight base incoming outgoing).out =
      incoming.map (fun a => base+((outgoing.filter fun b => decide (cut a < key b)).map weight).sum) ∧
      (run (fun a b => decide (cut a < key b)) weight base incoming outgoing).steps ≤
        24*incoming.length+12*outgoing.length+4 := by
  refine run_ref _ weight base incoming outgoing ?_ ?_
  · apply hCut.imp
    intro a a' h b hB
    exact decide_eq_true_eq.mpr (h.trans_lt (decide_eq_true_eq.mp hB))
  · intro a _
    apply hKey.imp
    intro b b' h hB
    exact decide_eq_true_eq.mpr ((decide_eq_true_eq.mp hB).trans_le h)

/-- In coordinates centered at the middle vertex, the incoming and outgoing
    rays lie on different sides of the horizontal line. -/
theorem leftTurn_iff_threshold (ix iy ox oy : ℝ) (hIn : iy < 0) (hOut : 0 < oy) :
    0 < orient (ix,iy) (0,0) (ox,oy) ↔ -(ix/iy) < -(ox/oy) := by
  rw [show -(ix/iy) = ix/(-iy) by rw [div_neg],
    show -(ox/oy) = (-ox)/oy by rw [neg_div], div_lt_div_iff₀ (neg_pos.mpr hIn) hOut]
  simp only [orient, Prod.fst, Prod.snd, zero_sub]
  constructor <;> intro h <;> nlinarith only [h]

end ConvexLean.MonotoneHoleRow
