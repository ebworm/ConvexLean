import ConvexLean.EstimateSize
import ConvexLean.StopScale

/-! The start-selection driver uses the measured estimate and the chosen
    test method to select all initial vertices or the two finite mark lists. -/
noncomputable section
namespace ConvexLean.StartWindows

open Cost (Counted)

variable {n : Nat}

inductive StartTargets (n : Nat)
  | initial (points : List (Fin n))
  | finite (marks : List (RunMark n))

def StartTargets.Hits (P : Input n) (s : Finset (Fin n)) : StartTargets n → Prop
  | .initial points => ∃ p ∈ points, p ∈ s ∧ ∀ q ∈ s, q ≠ p → (P.pt p).1 < (P.pt q).1
  | .finite marks => ∃ picked ∈ marks, ∃ (a b : Fin n) (lower upper : List (Fin n)),
      HitsInternal (inRun P picked.tag) picked.mark (trail a (lower ++ [b])) ∧
      StrictChains (inRun P picked.tag) a b lower upper ∧
      Optimal (inRun P picked.tag) (boundary a b lower upper)

def chooseTargets (P : Input n) (method : TestMethod) (select : Bool → WindowSelector n)
    (sorted : Bool → Array ℝ) (U : Nat) : Counted (StartTargets n) :=
  if directCase method n (wordBits n) U then ⟨.initial (List.finRange n), 16 * n + 48⟩
  else
    let d := PaperRates.loadParameter n U
    if hd : 0 < d then
      let rounds := stoppingScale method d U
      match rounds.out with
      | none => ⟨.initial (List.finRange n), rounds.steps + 16 * n + 64⟩
      | some last =>
        let result := selectBothRuns P select sorted d last hd
        ⟨.finite result.out, rounds.steps + result.steps + 64⟩
    else ⟨.initial (List.finRange n), 16 * n + 64⟩

def startDriver (P : Input n) (method : TestMethod) (select : Bool → WindowSelector n)
    (sorted : Bool → Array ℝ) : Counted (Nat × StartTargets n) :=
  let size := Estimate.estimate P
  let targets := chooseTargets P method select sorted size.out
  ⟨(size.out, targets.out), size.steps + targets.steps + 12⟩

theorem chooseTargets_direct_steps (P : Input n) (method : TestMethod) (select : Bool → WindowSelector n)
    (sorted : Bool → Array ℝ) (U : Nat) (h : directCase method n (wordBits n) U) :
    (chooseTargets P method select sorted U).steps = 16 * n + 48 := by simp [chooseTargets, h]

theorem chooseTargets_indirect_steps (P : Input n) (method : TestMethod) (select : Bool → WindowSelector n)
    (sorted : Bool → Array ℝ) (U : Nat) (h : ¬ directCase method n (wordBits n) U)
    (hd : 0 < PaperRates.loadParameter n U) {last : Nat}
    (hLast : (stoppingScale method (PaperRates.loadParameter n U) U).out = some last) :
    (chooseTargets P method select sorted U).steps ≤
      (selectBothRuns P select sorted (PaperRates.loadParameter n U) last hd).steps + 24 * (U.log2 + 1) + 96 := by
  have hStop := stoppingScale_steps method (PaperRates.loadParameter n U) U
  simp only [chooseTargets, ite_eq_right h, dite_eq_left hd, hLast]
  omega

theorem startDriver_verified (P : Input n) (method : TestMethod) (select : Bool → WindowSelector n)
    (S : Bool → Finset ℝ) (cover : ∀ tag, SelectorCovers (inRun P tag) (select tag))
    {s : Finset (Fin n)} (hSize : 3 ≤ s.card)
    (hx : Function.Injective fun i => (P.pt i).1)
    (hRank : ∀ u v, (P.pt u).1 < (P.pt v).1 → u.val < v.val)
    (hSlopes : ∀ tag e, Directions.Rightward (inRun P tag) e → Directions.edgeSlope (inRun P tag) e ∈ S tag)
    (hs : InConvexPosition (pts P s)) (hBest : ∀ t, InConvexPosition (pts P t) → t.card ≤ s.card) :
    let res := (startDriver P method select (fun tag => RayRank.sortedMarks (S tag))).out
    3 ≤ res.1 ∧ s.card ≤ 2 * res.1 ∧ res.1 ≤ s.card ∧ res.2.Hits P s := by
  let U := (Estimate.estimate P).out
  let d := PaperRates.loadParameter n U
  obtain ⟨hSmall, hDouble, hLarge⟩ := Estimate.estimate_bounds P hx hSize hs hBest
  have hUn : U ≤ n := hLarge.trans (by simpa using Finset.card_le_univ s)
  have hPosU : 0 < U := by change 3 ≤ U at hSmall; omega
  have hPosN := hPosU.trans_le hUn
  have hdBudget : n ≤ d * U := (PaperRates.loadParameter_bounds hPosU hUn).1
  have hd : 0 < d := by
    by_contra! hZero
    simp [Nat.eq_zero_of_le_zero hZero] at hdBudget
    omega
  refine ⟨hSmall, hDouble, hLarge, ?_⟩
  change (chooseTargets P method select (fun tag => RayRank.sortedMarks (S tag)) U).out.Hits P s
  by_cases hDirect : directCase method n (wordBits n) U
  · obtain ⟨p, _, _, _, _, hp, hLeft⟩ := sweep_complete_with_start P hx s hs hSize
    simp only [chooseTargets, ite_eq_left hDirect, StartTargets.Hits]
    exact ⟨p, List.mem_finRange p, hp, hLeft⟩
  · obtain ⟨h32, last, hLast, _, hLimit, _⟩ :=
      stoppingScale_verified (wordBits_pos n) hd hUn (loadParameter_le hPosU hPosN) hDirect
    have hd' : 0 < PaperRates.loadParameter n U := hd
    have hLast' : (stoppingScale method (PaperRates.loadParameter n U) U).out = some last := hLast
    simp only [chooseTargets, ite_eq_right hDirect, dite_eq_left hd', hLast', StartTargets.Hits]
    exact selectBothRuns_hits_chain P select S cover hd h32.le hLarge hdBudget hLimit hx hRank hSlopes hs hBest

end ConvexLean.StartWindows
