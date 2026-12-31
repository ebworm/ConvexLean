import ConvexLean.AreaDirectUpperEdge
import ConvexLean.AreaUpperHullBase

/-! Test strict support by comparing every west bound with every east bound. -/
namespace ConvexLean.AreaEnvelope

open AreaBuckets (StrictSupport)
open Cost (Counted)

noncomputable section

private def westLimits (sites : List Lift) (a : Lift) : List AffineLine :=
  (sites.filter fun w => decide (w.1.1 < a.1.1)).map (bridgeLine a)

private def eastLimits (sites : List Lift) (a : Lift) : List AffineLine :=
  (sites.filter fun w => decide (a.1.1 < w.1.1)).map (bridgeLine a)

private def compareLimits (west east : AffineLine) : AffineLine :=
  ⟨west.slope - east.slope, west.intercept - east.intercept⟩

private theorem compareLimits_eval (west east : AffineLine) (y : ℝ) :
    (compareLimits west east).eval y = west.eval y - east.eval y := by
  simp only [compareLimits, AffineLine.eval]
  ring

private theorem westLess {a w : Lift} (h : w.1.1 < a.1.1) (x y : ℝ) :
    value (x, y) w < value (x, y) a ↔ (bridgeLine a w).eval y < x := by
  have hSwap := bridgeLine_unique w a h.ne (bridgeLine_tie a w h.ne' y).symm
  rw [hSwap, lt_iff_not_ge, (pairBridge_order w a h x y).1, not_le]

private theorem eastLess {a w : Lift} (h : a.1.1 < w.1.1) (x y : ℝ) :
    value (x, y) w < value (x, y) a ↔ x < (bridgeLine a w).eval y := by
  rw [lt_iff_not_ge, (pairBridge_order a w h x y).2, not_le]

private theorem support_iff_limits (sites : List Lift) (a : Lift) (ha : a ∈ sites)
    (hX : Set.InjOn (fun z : Lift => z.1.1) {w | w ∈ sites}) (x y : ℝ) :
    StrictSupport {w | w ∈ sites} a (x, y) ↔
      (∀ w ∈ westLimits sites a, w.eval y < x) ∧ (∀ e ∈ eastLimits sites a, x < e.eval y) := by
  constructor
  · intro h
    constructor
    · intro line hLine
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hLine
      obtain ⟨hw, lt⟩ := List.mem_filter.mp hw
      exact (westLess (of_decide_eq_true lt) x y).mp (h w hw (fun he => by simp [he] at lt))
    · intro line hLine
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hLine
      obtain ⟨hw, lt⟩ := List.mem_filter.mp hw
      exact (eastLess (of_decide_eq_true lt) x y).mp (h w hw (fun he => by simp [he] at lt))
  · intro h w hw hn
    rcases lt_or_gt_of_ne (fun he => hn (hX hw ha he)) with hWest | hEast
    · exact (westLess hWest x y).mpr (h.1 _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hw, decide_eq_true hWest⟩)))
    · exact (eastLess hEast x y).mpr (h.2 _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hw, decide_eq_true hEast⟩)))

private theorem after_max_iff (xs : List ℝ) (x : ℝ) :
    afterOrdinate xs.max? x ↔ ∀ w ∈ xs, w < x := by
  cases h : xs.max? with
  | none => simp [List.max?_eq_none_iff.mp h, afterOrdinate]
  | some m =>
    obtain ⟨hm, hMax⟩ := List.max?_eq_some_iff.mp h
    simp only [afterOrdinate, Option.some.injEq, forall_eq']
    exact ⟨fun hx w hw => (hMax w hw).trans_lt hx, fun hx => hx m hm⟩

private theorem before_min_iff (xs : List ℝ) (x : ℝ) :
    beforeOrdinate xs.min? x ↔ ∀ w ∈ xs, x < w := by
  cases h : xs.min? with
  | none => simp [List.min?_eq_none_iff.mp h, beforeOrdinate]
  | some m =>
    obtain ⟨hm, hMin⟩ := List.min?_eq_some_iff.mp h
    simp only [beforeOrdinate, Option.some.injEq, forall_eq']
    exact ⟨fun hx w hw => hx.trans_le (hMin w hw), fun hx => hx m hm⟩

private def chooseStrictAbscissa (west east : List AffineLine) (y : ℝ) : Option ℝ :=
  strictGapOrdinate (west.map (fun w => w.eval y)).max? (east.map (fun e => e.eval y)).min? 0 1

private theorem chooseStrictAbscissa_sound (west east : List AffineLine) (y x : ℝ)
    (h : chooseStrictAbscissa west east y = some x) :
    (∀ w ∈ west, w.eval y < x) ∧ (∀ e ∈ east, x < e.eval y) := by
  obtain ⟨hLow, hHigh, _⟩ := strictGapOrdinate_sound h
  exact ⟨fun w hw => (after_max_iff _ _).mp hLow _ (List.mem_map_of_mem hw),
    fun e he => (before_min_iff _ _).mp hHigh _ (List.mem_map_of_mem he)⟩

private theorem chooseStrictAbscissa_exists (west east : List AffineLine) (y : ℝ)
    (h : ∀ w ∈ west, ∀ e ∈ east, w.eval y < e.eval y) : (chooseStrictAbscissa west east y).isSome = true := by
  let low := (west.map fun w => w.eval y).max?
  let high := (east.map fun e => e.eval y).min?
  have hPair : ∀ l u, low = some l → high = some u → l < u := by
    intro l u hl hu
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.max?_eq_some_iff.mp hl).1
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.min?_eq_some_iff.mp hu).1
    exact h w hw e he
  have hBetween : ∃ x, atOrAfterOrdinate low x ∧ beforeOrdinate high x := by
    cases hl : low with
    | none =>
      cases hu : high with
      | none => exact ⟨0, by simp [atOrAfterOrdinate, beforeOrdinate]⟩
      | some u => exact ⟨u - 1, by simp [atOrAfterOrdinate, beforeOrdinate]⟩
    | some l =>
      cases hu : high with
      | none => exact ⟨l, by simp [atOrAfterOrdinate, beforeOrdinate]⟩
      | some u => exact ⟨l, by simp [atOrAfterOrdinate, beforeOrdinate, hPair l u hl hu]⟩
  obtain ⟨x, hx, hx'⟩ := hBetween
  exact strictGapOrdinate_complete (y := x) hx hx' (by simp)

def findStrictUpperSite (sites : List Lift) (a : Lift) : Counted (Option Point) :=
  let west := westLimits sites a
  let east := eastLimits sites a
  let constraints := west.flatMap fun w => east.map (compareLimits w)
  let ordinate := findStrictLineOrdinate constraints
  ⟨ordinate.out.bind (fun y => (chooseStrictAbscissa west east y).map (fun x => (x, y))),
    ordinate.steps + 14 * (west.length * east.length) + 80 * sites.length + 44⟩

theorem findStrictUpperSite_verified (sites : List Lift) (a : Lift) (ha : a ∈ sites)
    (hX : Set.InjOn (fun z : Lift => z.1.1) {w | w ∈ sites}) :
    let result := findStrictUpperSite sites a
    result.steps ≤ 44 * (sites.length ^ 2) + 80 * sites.length + 80 ∧
    (∀ q, result.out = some q → StrictSupport {w | w ∈ sites} a q) ∧
    (result.out.isSome = true ↔ ∃ q, StrictSupport {w | w ∈ sites} a q) := by
  intro result
  let west := westLimits sites a
  let east := eastLimits sites a
  let constraints := west.flatMap fun w => east.map (compareLimits w)
  let ordinate := findStrictLineOrdinate constraints
  obtain ⟨hCharge, hSound, hComplete⟩ := findStrictLineOrdinate_verified constraints
  have hLen : constraints.length = west.length * east.length := by
    change (west.flatMap (fun w => east.map (compareLimits w))).length = _
    induction west with
    | nil => simp
    | cons w ws ih => simp [List.flatMap_cons, ih, Nat.succ_mul, Nat.add_comm]
  have hPair : west.length * east.length ≤ sites.length ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by simp [west, westLimits, List.length_filter_le]) (by simp [east, eastLimits, List.length_filter_le])
  have hValue (y : ℝ) : (∀ line ∈ constraints, line.eval y < 0) ↔ (∀ w ∈ west, ∀ e ∈ east, w.eval y < e.eval y) := by
    constructor
    · intro h w hw e he
      have hLess := h (compareLimits w e) (List.mem_flatMap.mpr ⟨w, hw, List.mem_map_of_mem he⟩)
      rwa [compareLimits_eval, sub_neg] at hLess
    · intro h line hl
      obtain ⟨w, hw, hwLine⟩ := List.mem_flatMap.mp hl
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hwLine
      rw [compareLimits_eval, sub_neg]
      exact h w hw e he
  have hFit (q : Point) (hq : result.out = some q) : StrictSupport {w | w ∈ sites} a q := by
    obtain ⟨y, _, h⟩ := Option.bind_eq_some_iff.mp hq
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    exact (support_iff_limits sites a ha hX x y).mpr (chooseStrictAbscissa_sound west east y x hx)
  refine ⟨?_, hFit, ?_⟩
  · change ordinate.steps ≤ 30 * constraints.length + 36 at hCharge
    change ordinate.steps + 14 * (west.length * east.length) + 80 * sites.length + 44 ≤ _
    rw [hLen] at hCharge
    omega
  · constructor
    · intro h
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp h
      exact ⟨q, hFit q hq⟩
    · rintro ⟨⟨x, y⟩, h⟩
      obtain ⟨hWest, hEast⟩ := (support_iff_limits sites a ha hX x y).mp h
      have hSome := hComplete.mpr ⟨y, (hValue y).mpr (fun w hw e he => (hWest w hw).trans (hEast e he))⟩
      obtain ⟨probe, hProbe⟩ := Option.isSome_iff_exists.mp hSome
      have hPair := (hValue probe).mp (hSound probe hProbe)
      obtain ⟨abscissa, hAbscissa⟩ := Option.isSome_iff_exists.mp (chooseStrictAbscissa_exists west east probe hPair)
      refine Option.isSome_iff_exists.mpr ⟨(abscissa, probe), ?_⟩
      change (ordinate.out.bind (fun u => (chooseStrictAbscissa west east u).map (fun v => (v, u)))) = _
      change ordinate.out = some probe at hProbe
      simp [hProbe, hAbscissa]

end
end ConvexLean.AreaEnvelope
