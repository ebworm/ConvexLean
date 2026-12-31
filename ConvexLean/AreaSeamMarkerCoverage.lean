import ConvexLean.AreaUpperMergeReplay
import ConvexLean.AreaBridgeLookup

/-! Every change of a site's seam role is announced by a marker that
addresses that site. Unchanged contacts need no write. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped Classical

def seamRole {n : Nat} (left right site : Fin n) : Option (Bool × Fin n) :=
  if site = left then some (true, right) else if site = right then some (false, left) else none

theorem seamRole_difference_mentions {n : Nat} (a b c d i : Fin n)
    (h : seamRole a b i ≠ seamRole c d i) : (UpperMergeJob.seamChange a b c d).mentions i := by
  by_contra hNone
  change ¬ (i = a ∨ i = b ∨ i = c ∨ i = d) at hNone
  obtain ⟨ha, hb, hc, hd⟩ := by simpa only [not_or] using hNone
  simp [seamRole, ha, hb, hc, hd] at h

private theorem seamSwitchMarkers_tail {n : Nat} (left right : Fin n) (head : BridgeSegment n)
    (tail : List (BridgeSegment n)) (m : UpperMergeMarker n) :
    m ∈ (seamSwitchMarkers head.left head.right tail).out →
      m ∈ (seamSwitchMarkers left right (head :: tail)).out := by
  intro h
  by_cases hSame : left = head.left ∧ right = head.right
  · simpa only [seamSwitchMarkers, ite_eq_left hSame] using h
  · simp only [seamSwitchMarkers, ite_eq_right hSame]
    exact List.mem_cons_of_mem _ h

theorem seamSwitchMarkers_adjacent {n : Nat} (left right : Fin n)
    (earlier tail : List (BridgeSegment n)) (before after : BridgeSegment n) (site : Fin n)
    (hRole : seamRole before.left before.right site ≠ seamRole after.left after.right site) :
    let marker : UpperMergeMarker n :=
      ⟨after.bottom, .seamChange before.left before.right after.left after.right⟩
    marker ∈ (seamSwitchMarkers left right (earlier ++ before :: after :: tail)).out ∧ marker.job.mentions site := by
  let marker : UpperMergeMarker n :=
    ⟨after.bottom, .seamChange before.left before.right after.left after.right⟩
  have hMention : marker.job.mentions site := seamRole_difference_mentions _ _ _ _ _ hRole
  have hPair : ¬ (before.left = after.left ∧ before.right = after.right) := by
    rintro ⟨hL, hR⟩
    exact hRole (by rw [hL, hR])
  refine ⟨?_, hMention⟩
  induction earlier generalizing left right with
  | nil =>
    change marker ∈ (seamSwitchMarkers left right (before :: after :: tail)).out
    apply seamSwitchMarkers_tail
    simp only [seamSwitchMarkers, ite_eq_right hPair]
    exact List.mem_cons_self
  | cons head rest ih =>
    change marker ∈ (seamSwitchMarkers left right (head :: (rest ++ before :: after :: tail))).out
    exact seamSwitchMarkers_tail left right head _ marker (ih head.left head.right)

set_option maxHeartbeats 650000 in
theorem seamSwitchMarkers_role_const {n : Nat} (segments : List (BridgeSegment n)) (lower : ℝ)
    (hChain : BridgeChain segments lower) (oldLeft oldRight site : Fin n) (a b : ℝ) (hA : lower ≤ a) (hab : a ≤ b)
    (first last : BridgeSegment n) (hFirst : witnessSegmentAt a segments = some first)
    (hLast : witnessSegmentAt b segments = some last)
    (hGap : ∀ m ∈ (seamSwitchMarkers oldLeft oldRight segments).out, m.ordinate ∈ Set.Icc a b → ¬ m.job.mentions site) :
    seamRole first.left first.right site = seamRole last.left last.right site := by
  induction segments generalizing lower oldLeft oldRight a b first last with
  | nil => simp [witnessSegmentAt] at hFirst
  | cons head tail ih =>
    have hBottom := hChain.1
    have hNext := hChain.2
    cases he : head.top with
    | none =>
      simp only [witnessSegmentAt, he, Option.map_none, Option.getD_none, Bool.false_eq_true, ite_false,
        Option.some.injEq] at hFirst hLast
      rw [← hFirst, ← hLast]
    | some cap =>
      rw [he] at hNext
      have hStep (q : ℝ) : witnessSegmentAt q (head :: tail) =
          if cap < q then witnessSegmentAt q tail else some head := by simp [witnessSegmentAt, he]
      have hTailGap (m : UpperMergeMarker n) (hm : m ∈ (seamSwitchMarkers head.left head.right tail).out)
          (hWindow : m.ordinate ∈ Set.Icc a b) : ¬m.job.mentions site :=
        hGap m (seamSwitchMarkers_tail oldLeft oldRight head tail m hm) hWindow
      by_cases hb : cap < b
      · rw [hStep, ite_eq_left hb] at hLast
        by_cases ha : cap < a
        · rw [hStep, ite_eq_left ha] at hFirst
          exact ih cap hNext.2 head.left head.right a b ha.le hab first last hFirst hLast hTailGap
        · rw [hStep, ite_eq_right ha] at hFirst
          have hStart : first = head := (Option.some.inj hFirst).symm
          cases tail with
          | nil => simp [witnessSegmentAt] at hLast
          | cons second rest =>
            have hSecond := hNext.2.1
            have hBorn : witnessSegmentAt cap (second :: rest) = some second := by
              cases ht : second.top with
              | none => simp [witnessSegmentAt, ht]
              | some top =>
                have hTailNext := hNext.2.2
                rw [ht] at hTailNext
                have hKeep : ¬ top < cap := not_lt_of_ge hTailNext.1.le
                simp [witnessSegmentAt, ht, hKeep]
            have hKeepRole : seamRole head.left head.right site = seamRole second.left second.right site := by
              by_contra hDiff
              obtain ⟨hMark, hMentions⟩ := seamSwitchMarkers_adjacent oldLeft oldRight [] rest head second site hDiff
              have hMark' : (⟨cap, .seamChange head.left head.right second.left second.right⟩ : UpperMergeMarker n) ∈
                  (seamSwitchMarkers oldLeft oldRight (head :: second :: rest)).out := by simpa [hSecond] using hMark
              exact hGap _ hMark' ⟨le_of_not_gt ha, hb.le⟩ hMentions
            have hTailSame := ih cap hNext.2 head.left head.right cap b le_rfl hb.le second last hBorn hLast
              (fun m hm hr => hTailGap m hm ⟨(le_of_not_gt ha).trans hr.1, hr.2⟩)
            exact (by rw [hStart]; exact hKeepRole.trans hTailSame)
      · have ha : ¬ cap < a := fun h => hb (h.trans_le hab)
        rw [hStep, ite_eq_right ha] at hFirst
        rw [hStep, ite_eq_right hb] at hLast
        rw [← Option.some.inj hFirst, ← Option.some.inj hLast]

set_option maxHeartbeats 550000 in
theorem fullUpperBridgeAt_role_const {n : Nat} (lift : Fin n → Lift) (run : FullUpperSweep n)
    (hChain : BridgeChain run.sweep.segments run.seed.ordinate) (last : BridgeSegment n)
    (hLast : run.sweep.segments.getLast? = some last) (hEnd : last.top = none)
    (site : Fin n) (a b : ℝ) (hab : a ≤ b)
    (hGap : ∀ m ∈ (seamSwitchMarkers run.seed.left run.seed.right run.sweep.segments).out,
      m.ordinate ∈ Set.Icc a b → ¬m.job.mentions site) :
    seamRole (fullUpperBridgeAt lift run a).left (fullUpperBridgeAt lift run a).right site =
      seamRole (fullUpperBridgeAt lift run b).left (fullUpperBridgeAt lift run b).right site := by
  by_cases hb : b ≤ run.seed.ordinate
  · simp only [fullUpperBridgeAt, ite_eq_left hb, ite_eq_left (hab.trans hb)]
  · obtain ⟨lastAt, _, hAtB, _⟩ := witnessSegmentAt_complete run.sweep.segments run.seed.ordinate hChain last hLast hEnd b (le_of_not_ge hb)
    by_cases ha : a ≤ run.seed.ordinate
    · have hNe : run.sweep.segments ≠ [] := fun he => by simp [he] at hLast
      obtain ⟨first, rest, hFront⟩ := List.exists_cons_of_ne_nil hNe
      have hChain' : BridgeChain (first :: rest) run.seed.ordinate := by rwa [hFront] at hChain
      have hFirst : witnessSegmentAt run.seed.ordinate (first :: rest) = some first := by
        have hNext := hChain'.2
        cases he : first.top with
        | none => simp [witnessSegmentAt, he]
        | some t =>
          rw [he] at hNext
          simp [witnessSegmentAt, he, hNext.1.not_gt]
      have hRole : seamRole run.seed.left run.seed.right site = seamRole first.left first.right site := by
        by_contra hDiff
        have hPair : ¬ (run.seed.left = first.left ∧ run.seed.right = first.right) := by
          rintro ⟨hL, hR⟩
          exact hDiff (by rw [hL, hR])
        let marker : UpperMergeMarker n := ⟨first.bottom, .seamChange run.seed.left run.seed.right first.left first.right⟩
        have hMark : marker ∈ (seamSwitchMarkers run.seed.left run.seed.right run.sweep.segments).out := by
          rw [hFront]
          simp only [seamSwitchMarkers, ite_eq_right hPair]
          exact List.mem_cons_self
        have hTime : marker.ordinate = run.seed.ordinate := hChain'.1
        exact hGap marker hMark (by rw [hTime]; exact ⟨ha, le_of_not_ge hb⟩)
          (seamRole_difference_mentions _ _ _ _ _ hDiff)
      have hTail := seamSwitchMarkers_role_const run.sweep.segments run.seed.ordinate hChain run.seed.left run.seed.right site
        run.seed.ordinate b le_rfl (le_of_not_ge hb) first lastAt (by rwa [hFront]) hAtB
        (fun m hm h => hGap m hm ⟨ha.trans h.1, h.2⟩)
      simpa only [fullUpperBridgeAt, ite_eq_left ha, ite_eq_right hb, hAtB, Option.map_some, Option.getD_some] using hRole.trans hTail
    · obtain ⟨firstAt, _, hAtA, _⟩ := witnessSegmentAt_complete run.sweep.segments run.seed.ordinate hChain last hLast hEnd a (le_of_not_ge ha)
      have hRole := seamSwitchMarkers_role_const run.sweep.segments run.seed.ordinate hChain run.seed.left run.seed.right site
        a b (le_of_not_ge ha) hab firstAt lastAt hAtA hAtB hGap
      simpa only [fullUpperBridgeAt, ite_eq_right ha, ite_eq_right hb, hAtA, hAtB, Option.map_some, Option.getD_some] using hRole

end ConvexLean.AreaEnvelope
