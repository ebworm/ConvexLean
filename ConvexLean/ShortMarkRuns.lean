import ConvexLean.ShortMark
import ConvexLean.RunAcceptance

noncomputable section

namespace ConvexLean.ShortMark

open Cost (Counted)

variable {n : Nat}

def runTagged (P : Input n) (mark : StartWindows.RunMark n) (U : Nat) :
    Counted (Option (List (Fin n))) :=
  let checked := run (StartWindows.inRun P mark.tag) (finite mark.mark) U
  ⟨checked.out.map (restore mark.tag), checked.steps + 8 * ((checked.out.map List.length).getD 0) + 8⟩

theorem runTagged_steps (P : Input n) (mark : StartWindows.RunMark n) (U b : Nat)
    (hx : Function.Injective fun i => (P.pt i).1) (hChain : ChainBound P U)
    (hvalid : (finite mark.mark).Valid (StartWindows.inRun P mark.tag))
    (hU : 0 < U) (hb : 0 < b) (hlog : 2 * n ≤ 2 ^ b) :
    (runTagged P mark U).steps ≤ 80016 * (n * U * b) := by
  let Q := StartWindows.inRun P mark.tag
  let tested := run Q (finite mark.mark) U
  have hQ : Function.Injective fun i => (Q.pt i).1 := by
    simpa only [Q, StartWindows.inRun_x] using hx
  have ht : tested.steps ≤ 80000 * (n * U * b) := run_steps_paper Q (finite mark.mark) U b hQ hvalid hU hb hlog
  have hn := mark.mark.point.isLt
  have hnBudget : n ≤ n * U * b :=
    (Nat.le_mul_of_pos_right n hU).trans (Nat.le_mul_of_pos_right (n * U) hb)
  have hLength : (tested.out.map List.length).getD 0 ≤ n := by
    have hSpec : Optimal Q (finite mark.mark) tested.out :=
      run_optimal Q (finite mark.mark) U hQ hvalid (inRun_chainBound P mark.tag hChain)
    cases h : tested.out with
    | none => exact Nat.zero_le _
    | some vertices =>
      rw [h] at hSpec
      have hc := Finset.card_le_univ vertices.toFinset
      simpa only [Option.map_some, Option.getD_some, List.toFinset_card_of_nodup hSpec.2.1,
        Fintype.card_fin] using hc
  change tested.steps + 8 * (tested.out.map List.length).getD 0 + 8 ≤ _
  omega

theorem run_initial_optimal_of_leftmost (P : Input n) (p : Fin n) (U : Nat)
    (hx : Function.Injective fun i => (P.pt i).1) (hU : ChainBound P U)
    (s : Finset (Fin n)) (hp : p ∈ s) (hl : ∀ q ∈ s, q ≠ p → (P.pt p).1 < (P.pt q).1)
    (hPos : InConvexPosition (pts P s)) (hSize : 3 ≤ s.card)
    (hBest : ∀ t, InConvexPosition (pts P t) → t.card ≤ s.card) :
    ∃ vertices, (run P ⟨p, none⟩ U).out = some vertices ∧ ConvexLean.Optimal P vertices := by
  let initial : PackedCounts.Mark n := ⟨p, none⟩
  have hvalid : initial.Valid P := by simp [initial, PackedCounts.Mark.Valid]
  have ha : initial.Accepts P s := ⟨hPos, hp, hl⟩
  have hspec := run_optimal P initial U hx hvalid hU
  cases h : (run P initial U).out with
  | none =>
    rw [h] at hspec
    exact ((hspec s ha).not_ge hSize).elim
  | some vertices =>
    rw [h] at hspec
    exact ⟨vertices, rfl, ⟨hspec.2.1, hspec.2.2.1, hspec.2.2.2.1.1,
      fun t ht => (hBest t ht).trans (hspec.2.2.2.2 s ha)⟩⟩

/-- A picked mark hitting a strict chain of a tagged optimum suffices to
recover a global optimum, in original counterclockwise order. -/
theorem runTagged_optimal_of_hit (P : Input n) (mark : StartWindows.RunMark n) (U : Nat)
    (hx : Function.Injective fun i => (P.pt i).1) (hU : ChainBound P U)
    (hvalid : (finite mark.mark).Valid (StartWindows.inRun P mark.tag))
    {a b : Fin n} {lower upper : List (Fin n)}
    (hStrict : StrictChains (StartWindows.inRun P mark.tag) a b lower upper)
    (hHit : StartWindows.HitsInternal (StartWindows.inRun P mark.tag) mark.mark (trail a (lower ++ [b])))
    (hOpt : ConvexLean.Optimal (StartWindows.inRun P mark.tag) (StartWindows.boundary a b lower upper))
    (hSize : 3 ≤ (StartWindows.boundary a b lower upper).length) :
    ∃ vertices, (runTagged P mark U).out = some vertices ∧ ConvexLean.Optimal P vertices := by
  let Q := StartWindows.inRun P mark.tag
  let opt := StartWindows.boundary a b lower upper
  let found := run Q (finite mark.mark) U
  have hQ : Function.Injective fun i => (Q.pt i).1 := by
    simpa only [Q, StartWindows.inRun_x] using hx
  have hSpec : Optimal Q (finite mark.mark) found.out :=
    run_optimal Q (finite mark.mark) U hQ hvalid (inRun_chainBound P mark.tag hU)
  have hAccept : (finite mark.mark).Accepts Q opt.toFinset := finite_accepts_hit Q hStrict mark.mark hHit hOpt.valid
  have hCard : opt.toFinset.card = opt.length := List.toFinset_card_of_nodup hOpt.nodup
  cases he : found.out with
  | none =>
    rw [he] at hSpec
    have hBad := hSpec opt.toFinset hAccept
    change 3 ≤ opt.length at hSize
    omega
  | some vs =>
    rw [he] at hSpec
    obtain ⟨_, hn, hc, ha, hBest⟩ := hSpec
    have he' : (run (StartWindows.inRun P mark.tag) (finite mark.mark) U).out = some vs := he
    refine ⟨restore mark.tag vs, ?_, ⟨restore_nodup mark.tag hn, restore_ccw P mark.tag hc, ?_, ?_⟩⟩
    · simp [runTagged, he']
    · rw [restore_toFinset]
      exact (StartWindows.inRun_position_iff P mark.tag vs.toFinset).mp ha.1
    · intro s hs
      rw [restore_length]
      exact (hOpt.best s ((StartWindows.inRun_position_iff P mark.tag s).mpr hs)).trans
        (hCard ▸ hBest opt.toFinset hAccept)

/-- The selection theorem supplies a tagged mark whose single-mark test
recovers a global optimum. The selector's finite gap guarantee is the
remaining input needed by the tester. -/
theorem selected_test_finds_optimum (P : Input n) (select : Bool → StartWindows.WindowSelector n)
    (S : Bool → Finset ℝ) (cover : ∀ tag, StartWindows.SelectorCovers (StartWindows.inRun P tag) (select tag))
    {s : Finset (Fin n)} {d U last : Nat} (hd : 0 < d) (hU : 32 ≤ U) (hSize : U ≤ s.card)
    (hBudget : n ≤ d * U) (hLast : StartWindows.scale last ≤ U / 8)
    (hx : Function.Injective fun i => (P.pt i).1) (hChain : ChainBound P U)
    (hRank : ∀ u v, (P.pt u).1 < (P.pt v).1 → u.val < v.val)
    (hSlopes : ∀ tag e, Directions.Rightward (StartWindows.inRun P tag) e →
      Directions.edgeSlope (StartWindows.inRun P tag) e ∈ S tag)
    (hs : InConvexPosition (pts P s)) (hBest : ∀ t, InConvexPosition (pts P t) → t.card ≤ s.card)
    (hGap : ∀ mark ∈ (StartWindows.selectBothRuns P select (fun z => RayRank.sortedMarks (S z)) d last hd).out,
      mark.mark ∈ StartWindows.globalMarks (StartWindows.inRun P mark.tag)) :
    ∃ mark ∈ (StartWindows.selectBothRuns P select (fun z => RayRank.sortedMarks (S z)) d last hd).out,
      ∃ vs, (runTagged P mark U).out = some vs ∧ ConvexLean.Optimal P vs := by
  obtain ⟨mark, hm, a, b, lo, up, hHit, hStrict, hOpt⟩ :=
    StartWindows.selectBothRuns_hits_chain P select S cover hd hU hSize hBudget hLast hx hRank hSlopes hs hBest
  have hlen := hOpt.best s ((StartWindows.inRun_position_iff P mark.tag s).mpr hs)
  have h₃ : 3 ≤ (StartWindows.boundary a b lo up).length := by omega
  exact ⟨mark, hm, runTagged_optimal_of_hit P mark U hx hChain
    (finite_global_valid _ _ (hGap mark hm)) hStrict hHit hOpt h₃⟩

end ConvexLean.ShortMark

