import ConvexLean.PackedStarts
import ConvexLean.FiniteMarkCount
import ConvexLean.StartTargetValidity
import ConvexLean.OrdinaryPrecheck

/-! The complete packed dispatch, including the degenerate input case
    and the per-run cardinality limit demanded by the packed radix. -/

noncomputable section

namespace ConvexLean.PackedCounts.PackedStarts

open Cost (Counted)
open StartWindows (StartTargets inRun)

variable {n : ℕ}

theorem targets_valid_of_global (P : Input n) (targets : StartTargets n) (h : targets.Global P) :
    ∀ tag m, m ∈ targetMarks targets tag → m.Valid (inRun P tag) := by
  intro tag m hm
  cases targets with
  | initial ps =>
    cases tag
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hm
      simp [Mark.Valid]
    · exfalso
      simpa [targetMarks] using hm
  | finite marks =>
    obtain ⟨r, hr, hPick⟩ := List.mem_filterMap.mp hm
    by_cases hTag : r.tag = tag
    · simp [hTag] at hPick
      rw [← hPick, ← hTag]
      exact ShortMark.finite_global_valid _ _ (h r hr)
    · simp [hTag] at hPick

private theorem targetMarks_finite (marks : List (StartWindows.RunMark n)) (tag : Bool) :
    targetMarks (.finite marks) tag =
      (((marks.filter fun r => r.tag == tag).map StartWindows.RunMark.mark).map ShortMark.finite) := by
  induction marks with
  | nil => rfl
  | cons r rs ih =>
    cases r with
    | mk rt rm =>
      cases rt <;> cases tag <;> simp_all [targetMarks]

private theorem n_le_cube (n : ℕ) : n ≤ n ^ 3 := by
  by_cases h : n = 0
  · simp [h]
  · simpa using (Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 1 ≤ 3))

theorem prepared_targets_length (P : Input n) (select : Bool → StartWindows.WindowSelector n)
    (sorted : Bool → Array ℝ)
    (hGlobal : ∀ tag, StartWindows.SelectsGlobal (inRun P tag) (select tag)) :
    ∀ tag, (targetMarks (StartWindows.startDriver P .packed select sorted).out.2 tag).length ≤ n ^ 3 := by
  intro tag
  let U := (Estimate.estimate P).out
  change (targetMarks (StartWindows.chooseTargets P .packed select sorted U).out tag).length ≤ _
  have hInitial : (targetMarks (.initial (List.finRange n)) tag).length ≤ n ^ 3 := by
    cases tag <;> simp [targetMarks, n_le_cube]
  unfold StartWindows.chooseTargets
  split
  · exact hInitial
  · dsimp only
    split
    · rename_i hd
      split
      · exact hInitial
      · rename_i last _
        let Q := inRun P tag
        let d := PaperRates.loadParameter n U
        let marks := (StartWindows.selectStarts Q (select tag) (sorted tag) d last hd).out
        change (targetMarks (.finite (StartWindows.selectBothRuns P select sorted d last hd).out) tag).length ≤ _
        rw [targetMarks_finite, StartWindows.selectBothRuns_tagged, List.length_map]
        apply StartWindows.mark_list_length_le Q marks (StartWindows.selectStarts_nodup Q _ _ _ _ _)
        intro mark hm
        exact StartWindows.selectStarts_global (hGlobal tag) _ _ _ _ hm
    · exact hInitial

def complete (P : Input n) (select : Bool → StartWindows.WindowSelector n) (sorted : Bool → Array ℝ) :
    Counted (List (Fin n)) :=
  let pre := OrdinaryPrecheck.run P
  match pre.out with
  | .solved vertices => ⟨vertices, pre.steps + 4⟩
  | .hasTriangle _ =>
    let result := solve P select sorted
    ⟨result.out.getD [], pre.steps + result.steps + 4⟩

theorem complete_optimal (P : Input n) (select : Bool → StartWindows.WindowSelector n)
    (S : Bool → Finset ℝ) (cover : ∀ tag, StartWindows.SelectorCovers (inRun P tag) (select tag))
    (hGlobal : ∀ tag, StartWindows.SelectsGlobal (inRun P tag) (select tag))
    (hx : Function.Injective fun i => (P.pt i).1)
    (hRank : ∀ u v, (P.pt u).1 < (P.pt v).1 → u.val < v.val)
    (hSlopes : ∀ tag e, Directions.Rightward (inRun P tag) e → Directions.edgeSlope (inRun P tag) e ∈ S tag) :
    Optimal P (complete P select (fun tag => RayRank.sortedMarks (S tag))).out := by
  let sorted := fun tag => RayRank.sortedMarks (S tag)
  cases hPre : (OrdinaryPrecheck.run P).out with
  | solved vertices =>
    have h := OrdinaryPrecheck.run_verified P
    rw [hPre] at h
    simpa [complete, hPre] using h.2
  | hasTriangle triangle =>
    obtain ⟨s, hSize, hs, hBest⟩ := OrdinaryPrecheck.triangle_outcome_maximum P hPre
    have hGap := StartWindows.startDriver_global P .packed select sorted hGlobal
    have hValid := targets_valid_of_global P _ hGap
    have hCard := prepared_targets_length P select sorted hGlobal
    obtain ⟨vertices, he, hOpt⟩ := solve_verified P select S cover hx hRank hSlopes hCard hValid hSize hs hBest
    simpa [complete, hPre, he] using hOpt

theorem complete_steps (P : Input n) (select : Bool → StartWindows.WindowSelector n)
    (sorted : Bool → Array ℝ) :
    (complete P select sorted).steps ≤ 32 * n + 36 + (solve P select sorted).steps := by
  have h := OrdinaryPrecheck.run_steps P
  dsimp only [complete]
  split
  · change (OrdinaryPrecheck.run P).steps + 4 ≤ _
    omega
  · change (OrdinaryPrecheck.run P).steps + (solve P select sorted).steps + 4 ≤ _
    omega

end ConvexLean.PackedCounts.PackedStarts
