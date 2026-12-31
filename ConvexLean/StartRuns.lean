import ConvexLean.StartSelection

/-! One of the two vertical orientations has a long increasing arc. The
    run identity is carried along with every returned mark. -/
noncomputable section
namespace ConvexLean.StartWindows

open Cost (Counted)

variable {n : Nat}

def inRun (P : Input n) (tag : Bool) : Input n :=
  if tag then ⟨fun v => reflect (P.pt v), reflect_injective.comp P.distinct⟩ else P

theorem inRun_x (P : Input n) (tag : Bool) (v : Fin n) : ((inRun P tag).pt v).1 = (P.pt v).1 := by
  cases tag <;> rfl

theorem inRun_position_iff (P : Input n) (tag : Bool) (s : Finset (Fin n)) :
    InConvexPosition (pts (inRun P tag) s) ↔ InConvexPosition (pts P s) := by
  cases tag with
  | false => rfl
  | true =>
    have he : pts (inRun P true) s = reflectMap '' pts P s := by
      rw [pts, pts, Set.image_image]
      rfl
    rw [he]
    exact position_linear_image_iff reflectMap reflect_injective _

private theorem reflected_chains {P : Input n} {a b : Fin n} {lower upper : List (Fin n)}
    (h : StrictChains P a b lower upper) : StrictChains (inRun P true) a b upper lower := by
  refine ⟨h.upperSorted, h.lowerSorted, ?_, ?_⟩
  · intro u v w hs
    change 0 < orient (reflect (P.pt u)) (reflect (P.pt v)) (reflect (P.pt w))
    rw [orient_reflect]
    exact neg_pos.mpr (h.upperTurns u v w hs)
  · intro u v w hs
    change orient (reflect (P.pt u)) (reflect (P.pt v)) (reflect (P.pt w)) < 0
    rw [orient_reflect]
    exact neg_lt_zero.mpr (h.lowerTurns u v w hs)

private theorem boundary_swap {a b : Fin n} {lower upper : List (Fin n)} :
    (boundary a b upper lower).toFinset = (boundary a b lower upper).toFinset := by
  classical
  ext v
  simp [boundary, or_comm]

theorem optimal_long_run (P : Input n) {s : Finset (Fin n)} {U : Nat}
    (hx : Function.Injective fun i => (P.pt i).1) (hU : 32 ≤ U) (hSize : U ≤ s.card)
    (hs : InConvexPosition (pts P s)) (hBest : ∀ t, InConvexPosition (pts P t) → t.card ≤ s.card) :
    ∃ tag a b lower upper, StrictChains (inRun P tag) a b lower upper ∧
      Optimal (inRun P tag) (boundary a b lower upper) ∧ U / 2 ≤ lower.length + 1 := by
  obtain ⟨a, b, lower, upper, hCh, hSet⟩ := position_split_chains P s hx hs (by omega)
  have hSet' : (boundary a b lower upper).toFinset = s := hSet
  have hLen : (boundary a b lower upper).length = s.card := by
    rw [← hSet']
    exact (List.toFinset_card_of_nodup hCh.nodup_join).symm
  have hArc : lower.length + 1 + (upper.length + 1) = s.card := by
    simp [boundary] at hLen
    omega
  by_cases hLong : U / 2 ≤ lower.length + 1
  · exact ⟨false, a, b, lower, upper, hCh,
      ⟨hCh.nodup_join, hCh.ccw_join, hSet'.symm ▸ hs, fun t ht => hLen.symm ▸ hBest t ht⟩, hLong⟩
  · have hRef := reflected_chains hCh
    have hNewSet : (boundary a b upper lower).toFinset = s := boundary_swap.trans hSet'
    have hNewLen : (boundary a b upper lower).length = s.card := by
      rw [← hNewSet]
      exact (List.toFinset_card_of_nodup hRef.nodup_join).symm
    refine ⟨true, a, b, upper, lower, hRef, ⟨hRef.nodup_join, hRef.ccw_join, ?_, ?_⟩, by omega⟩
    · rw [hNewSet, inRun_position_iff]
      exact hs
    · intro t ht
      rw [hNewLen]
      exact hBest t ((inRun_position_iff P true t).mp ht)

structure RunMark (n : Nat) where
  tag : Bool
  mark : Mark n

private def tagMarks (tag : Bool) (tail : List (RunMark n)) : List (Mark n) → Counted (List (RunMark n))
  | [] => ⟨tail, 4⟩
  | m :: ms =>
    let rest := tagMarks tag tail ms
    ⟨⟨tag, m⟩ :: rest.out, rest.steps + 12⟩

private theorem tagMarks_out (tag : Bool) (tail : List (RunMark n)) (marks : List (Mark n)) :
    (tagMarks tag tail marks).out = marks.map (RunMark.mk tag) ++ tail := by
  induction marks with
  | nil => rfl
  | cons m ms ih => simp [tagMarks, ih]

private theorem tagMarks_steps (tag : Bool) (tail : List (RunMark n)) (marks : List (Mark n)) :
    (tagMarks tag tail marks).steps = 12 * marks.length + 4 := by
  induction marks with
  | nil => rfl
  | cons m ms ih => simp only [tagMarks, ih, List.length_cons, Nat.mul_succ]

def selectBothRuns (P : Input n) (select : Bool → WindowSelector n) (sorted : Bool → Array ℝ)
    (d last : Nat) (hd : 0 < d) : Counted (List (RunMark n)) :=
  let up := selectStarts (inRun P false) (select false) (sorted false) d last hd
  let down := selectStarts (inRun P true) (select true) (sorted true) d last hd
  let downTagged := tagMarks true [] down.out
  let both := tagMarks false downTagged.out up.out
  ⟨both.out, up.steps + down.steps + both.steps + downTagged.steps + 8⟩

theorem selectBothRuns_out (P : Input n) (select : Bool → WindowSelector n) (sorted : Bool → Array ℝ)
    (d last : Nat) (hd : 0 < d) :
    (selectBothRuns P select sorted d last hd).out =
      (selectStarts (inRun P false) (select false) (sorted false) d last hd).out.map (RunMark.mk false) ++
      (selectStarts (inRun P true) (select true) (sorted true) d last hd).out.map (RunMark.mk true) := by
  simp only [selectBothRuns, tagMarks_out, List.append_nil]

theorem selectBothRuns_mem (P : Input n) (select : Bool → WindowSelector n) (sorted : Bool → Array ℝ)
    (d last : Nat) (hd : 0 < d) (picked : RunMark n) :
    picked ∈ (selectBothRuns P select sorted d last hd).out ↔
      picked.mark ∈ (selectStarts (inRun P picked.tag) (select picked.tag) (sorted picked.tag) d last hd).out := by
  obtain ⟨tag, mark⟩ := picked
  cases tag <;> simp [selectBothRuns, tagMarks_out]

private theorem unpack_filter (marks : List (Mark n)) (tag want : Bool) :
    (((marks.map (RunMark.mk tag)).filter (fun m => m.tag == want)).map RunMark.mark) =
      if tag = want then marks else [] := by
  induction marks with
  | nil => simp
  | cons m ms ih => cases tag <;> cases want <;> simp_all

theorem selectBothRuns_tagged (P : Input n) (select : Bool → WindowSelector n) (sorted : Bool → Array ℝ)
    (d last : Nat) (hd : 0 < d) (tag : Bool) :
    (((selectBothRuns P select sorted d last hd).out.filter (fun m => m.tag == tag)).map RunMark.mark) =
      (selectStarts (inRun P tag) (select tag) (sorted tag) d last hd).out := by
  simp only [selectBothRuns, tagMarks_out, List.append_nil, List.filter_append, List.map_append, unpack_filter]
  cases tag <;> simp

theorem selectBothRuns_steps (P : Input n) (select : Bool → WindowSelector n) (sorted : Bool → Array ℝ)
    (d last : Nat) (hd : 0 < d) :
    let up := selectStarts (inRun P false) (select false) (sorted false) d last hd
    let down := selectStarts (inRun P true) (select true) (sorted true) d last hd
    (selectBothRuns P select sorted d last hd).steps =
      up.steps + down.steps + 12 * (up.out.length + down.out.length) + 16 := by
  simp only [selectBothRuns, tagMarks_steps, Nat.mul_add]
  omega

theorem selectBothRuns_length (P : Input n) (select : Bool → WindowSelector n) (sorted : Bool → Array ℝ)
    (d last : Nat) (hd : 0 < d) :
    let up := selectStarts (inRun P false) (select false) (sorted false) d last hd
    let down := selectStarts (inRun P true) (select true) (sorted true) d last hd
    (selectBothRuns P select sorted d last hd).out.length = up.out.length + down.out.length := by
  simp [selectBothRuns, tagMarks_out]

theorem selectBothRuns_hits_chain (P : Input n) (select : Bool → WindowSelector n) (S : Bool → Finset ℝ)
    (cover : ∀ tag, SelectorCovers (inRun P tag) (select tag))
    {s : Finset (Fin n)} {d U last : Nat} (hd : 0 < d) (hU : 32 ≤ U) (hSize : U ≤ s.card)
    (hBudget : n ≤ d * U) (hLast : scale last ≤ U / 8)
    (hx : Function.Injective fun i => (P.pt i).1)
    (hRank : ∀ u v, (P.pt u).1 < (P.pt v).1 → u.val < v.val)
    (hSlopes : ∀ tag e, Directions.Rightward (inRun P tag) e → Directions.edgeSlope (inRun P tag) e ∈ S tag)
    (hs : InConvexPosition (pts P s)) (hBest : ∀ t, InConvexPosition (pts P t) → t.card ≤ s.card) :
    ∃ picked ∈ (selectBothRuns P select (fun z => RayRank.sortedMarks (S z)) d last hd).out,
      ∃ (a b : Fin n) (lower upper : List (Fin n)),
        HitsInternal (inRun P picked.tag) picked.mark (trail a (lower ++ [b])) ∧
        StrictChains (inRun P picked.tag) a b lower upper ∧
        Optimal (inRun P picked.tag) (boundary a b lower upper) := by
  obtain ⟨tag, a, b, lower, upper, hChains, hOptimal, hLong⟩ := optimal_long_run P hx hU hSize hs hBest
  have hx' : Function.Injective fun i => ((inRun P tag).pt i).1 := by
    simpa only [inRun_x] using hx
  have hr' : ∀ u v, ((inRun P tag).pt u).1 < ((inRun P tag).pt v).1 → u.val < v.val := by
    simpa only [inRun_x] using hRank
  obtain ⟨lower', mark, hm, hh, _, hStrict, ho⟩ :=
    selectStarts_hits (cover tag) (S tag) hd hU hBudget hLast hx' hr' (hSlopes tag) hChains hOptimal hLong
  have hMarked : RunMark.mk tag mark ∈ (selectBothRuns P select (fun z => RayRank.sortedMarks (S z)) d last hd).out := by
    simp only [selectBothRuns, tagMarks_out, List.append_nil]
    cases tag with
    | false => exact List.mem_append_left _ (List.mem_map.mpr ⟨mark, hm, rfl⟩)
    | true => exact List.mem_append_right _ (List.mem_map.mpr ⟨mark, hm, rfl⟩)
  exact ⟨⟨tag, mark⟩, hMarked, a, b, lower', upper, hh, hStrict, ho⟩

theorem selectBothRuns_hits (P : Input n) (select : Bool → WindowSelector n) (S : Bool → Finset ℝ)
    (cover : ∀ tag, SelectorCovers (inRun P tag) (select tag))
    {s : Finset (Fin n)} {d U last : Nat} (hd : 0 < d) (hU : 32 ≤ U) (hSize : U ≤ s.card)
    (hBudget : n ≤ d * U) (hLast : scale last ≤ U / 8)
    (hx : Function.Injective fun i => (P.pt i).1)
    (hRank : ∀ u v, (P.pt u).1 < (P.pt v).1 → u.val < v.val)
    (hSlopes : ∀ tag e, Directions.Rightward (inRun P tag) e → Directions.edgeSlope (inRun P tag) e ∈ S tag)
    (hs : InConvexPosition (pts P s)) (hBest : ∀ t, InConvexPosition (pts P t) → t.card ≤ s.card) :
    ∃ picked ∈ (selectBothRuns P select (fun z => RayRank.sortedMarks (S z)) d last hd).out,
      ∃ (a b : Fin n) (lower upper : List (Fin n)),
        HitsInternal (inRun P picked.tag) picked.mark (trail a (lower ++ [b])) ∧
        Optimal (inRun P picked.tag) (boundary a b lower upper) := by
  obtain ⟨picked, hp, a, b, lower, upper, hh, _, ho⟩ :=
    selectBothRuns_hits_chain P select S cover hd hU hSize hBudget hLast hx hRank hSlopes hs hBest
  exact ⟨picked, hp, a, b, lower, upper, hh, ho⟩

end ConvexLean.StartWindows
