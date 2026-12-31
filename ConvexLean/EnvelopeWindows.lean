import ConvexLean.EnvelopeSubsets

/-! Intersect the strict linear inequalities defining an envelope interval. -/
namespace ConvexLean.ExposedSubsets

open Cost (Counted)

noncomputable section

variable {n : ℕ}

structure Window where
  lower : Option ℝ
  upper : Option ℝ
  possible : Bool

def Window.contains (W : Window) (t : ℝ) : Prop :=
  W.possible = true ∧ (∀ x ∈ W.lower, x < t) ∧ (∀ x ∈ W.upper, t < x)

def Window.full : Window := ⟨none, none, true⟩

def Window.raiseLower (W : Window) (x : ℝ) : Window :=
  { W with lower := some (W.lower.elim x (max x)) }

def Window.lowerUpper (W : Window) (x : ℝ) : Window :=
  { W with upper := some (W.upper.elim x (min x)) }

theorem Window.raiseLower_correct (W : Window) (x t : ℝ) :
    (W.raiseLower x).contains t ↔ W.contains t ∧ x < t := by
  cases W with
  | mk lo hi ok => cases lo <;> simp [Window.raiseLower, Window.contains, Option.mem_some_iff, max_lt_iff] <;> tauto

theorem Window.lowerUpper_correct (W : Window) (x t : ℝ) :
    (W.lowerUpper x).contains t ↔ W.contains t ∧ t < x := by
  cases W with
  | mk lo hi ok => cases hi <;> simp [Window.lowerUpper, Window.contains, Option.mem_some_iff, lt_min_iff] <;> tauto

def Window.intersect (W : Window) (a b : ℝ) : Window :=
  if 0 < a then W.raiseLower (-b / a)
  else if a < 0 then W.lowerUpper (-b / a)
  else { W with possible := W.possible && decide (0 < b) }

theorem Window.intersect_correct (W : Window) (a b t : ℝ) :
    (W.intersect a b).contains t ↔ W.contains t ∧ 0 < a * t + b := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · rw [Window.intersect, if_neg h.not_gt, if_pos h, Window.lowerUpper_correct]
    apply and_congr_right'
    rw [lt_div_iff_of_neg h, mul_comm t a]
    constructor <;> intro he <;> linarith
  · simp [Window.intersect, Window.contains, and_assoc, and_left_comm, and_comm]
  · rw [Window.intersect, if_pos h, Window.raiseLower_correct]
    apply and_congr_right'
    rw [div_lt_iff₀ h, mul_comm t a]
    constructor <;> intro he <;> linarith

def Window.update (P : Input n) (p : Fin n) (upper : Bool) (W : Window) (q : Fin n) : Window :=
  if q = p then W else
    let c := if upper then P.pt p - P.pt q else P.pt q - P.pt p
    W.intersect c.1 c.2

private theorem Window.update_correct (P : Input n) (p q : Fin n) (upper : Bool) (W : Window) (t : ℝ) :
    (W.update P p upper q).contains t ↔ W.contains t ∧
      (q ≠ p → if upper then lineValue P q t < lineValue P p t else lineValue P p t < lineValue P q t) := by
  by_cases h : q = p
  · simp [h, Window.update]
  · rw [Window.update, if_neg h, Window.intersect_correct]
    apply and_congr_right'
    have direct (u v : Fin n) : 0 < (P.pt u - P.pt v).1 * t + (P.pt u - P.pt v).2 ↔
        lineValue P v t < lineValue P u t := by
      unfold lineValue
      change 0 < ((P.pt u).1 - (P.pt v).1) * t + ((P.pt u).2 - (P.pt v).2) ↔ _
      rw [sub_mul]
      constructor <;> intro he <;> linarith
    cases upper
    · exact ⟨fun hv _ => (direct q p).mp hv, fun hv => (direct q p).mpr (hv h)⟩
    · exact ⟨fun hv _ => (direct p q).mp hv, fun hv => (direct p q).mpr (hv h)⟩

def scanWindow (P : Input n) (p : Fin n) (upper : Bool) (vertices : List (Fin n)) : Counted Window :=
  ⟨vertices.foldl (Window.update P p upper) Window.full, 18 * vertices.length + 2⟩

theorem scanWindow_correct (P : Input n) (p : Fin n) (upper : Bool) (vertices : List (Fin n)) (t : ℝ) :
    (scanWindow P p upper vertices).out.contains t ↔ EnvelopeAt P vertices.toFinset p upper t := by
  have fold (W : Window) (xs : List (Fin n)) : (xs.foldl (Window.update P p upper) W).contains t ↔
      W.contains t ∧ ∀ q ∈ xs, q ≠ p → if upper then lineValue P q t < lineValue P p t else lineValue P p t < lineValue P q t := by
    induction xs generalizing W with
    | nil => simp
    | cons q tail ih =>
      rw [List.foldl_cons, ih, Window.update_correct]
      simp only [List.forall_mem_cons]
      tauto
  simpa [scanWindow, Window.full, Window.contains, EnvelopeAt] using fold Window.full vertices

def selectedWindows (P : Input n) (method : StartWindows.TestMethod) : Counted (List (Fin n × Window × Window)) :=
  let optimum := FastOrdinary.run P method
  let vertices := optimum.out
  let values := vertices.map fun p => (p, (scanWindow P p true vertices).out, (scanWindow P p false vertices).out)
  ⟨values, optimum.steps + vertices.length * (36 * vertices.length + 12) + 4⟩

theorem selectedWindows_correct (P : Input n) (method : StartWindows.TestMethod) :
    let vertices := (FastOrdinary.run P method).out
    ∀ p upper lower, (p, upper, lower) ∈ (selectedWindows P method).out → p ∈ vertices ∧
      (∀ t, upper.contains t ↔ EnvelopeAt P vertices.toFinset p true t) ∧
      (∀ t, lower.contains t ↔ EnvelopeAt P vertices.toFinset p false t) := by
  intro vertices p upper lower h
  obtain ⟨v, hv, he⟩ := List.mem_map.mp h
  have hP := (Prod.mk.inj he).1
  have hPair := Prod.mk.inj (Prod.mk.inj he).2
  subst p
  obtain ⟨rfl, rfl⟩ := hPair
  exact ⟨hv, scanWindow_correct P v true vertices, scanWindow_correct P v false vertices⟩

theorem selectedWindows_steps (P : Input n) (method : StartWindows.TestMethod) :
    (selectedWindows P method).steps ≤ (FastOrdinary.run P method).steps + n * (36 * n + 12) + 4 := by
  let result := FastOrdinary.run P method
  have hN := (FastOrdinary.run_optimal P method).nodup
  have hCard := result.out.toFinset.card_le_univ
  rw [List.toFinset_card_of_nodup hN, Fintype.card_fin] at hCard
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul hCard
    (Nat.add_le_add_right (Nat.mul_le_mul_left 36 hCard) _)) _) _

end
end ConvexLean.ExposedSubsets
