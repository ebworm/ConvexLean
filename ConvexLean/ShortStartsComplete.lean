import ConvexLean.ShortStarts
import ConvexLean.StartTargetValidity
import ConvexLean.OrdinaryPrecheck

/-! Add the ordinary trivial-case path and derive per-target gap validity
from the supplied local selector guarantee. -/

noncomputable section

namespace ConvexLean.ShortStarts

open Cost (Counted)
open StartWindows (StartTargets inRun)

variable {n : Nat}

theorem trials_valid_of_global (P : Input n) (targets : StartTargets n) (h : targets.Global P) :
    ∀ t ∈ trials targets, t.Valid P := by
  intro t ht
  cases targets with
  | initial ps =>
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp ht
    trivial
  | finite marks =>
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ht
    exact ShortMark.finite_global_valid _ _ (h m hm)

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
    (hSlopes : ∀ tag e, Directions.Rightward (inRun P tag) e →
      Directions.edgeSlope (inRun P tag) e ∈ S tag) :
    Optimal P (complete P select (fun tag => RayRank.sortedMarks (S tag))).out := by
  let sorted := fun tag => RayRank.sortedMarks (S tag)
  cases hPre : (OrdinaryPrecheck.run P).out with
  | solved vertices =>
    have h := OrdinaryPrecheck.run_verified P
    rw [hPre] at h
    simpa [complete, hPre] using h.2
  | hasTriangle triangle =>
    obtain ⟨s, hSize, hs, hBest⟩ := OrdinaryPrecheck.triangle_outcome_maximum P hPre
    have hGap := StartWindows.startDriver_global P .shortWords select sorted hGlobal
    have hValid := trials_valid_of_global P _ hGap
    obtain ⟨vertices, he, hOpt⟩ := solve_verified P select S cover hSize hx hRank hSlopes hs hBest hValid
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

end ConvexLean.ShortStarts
