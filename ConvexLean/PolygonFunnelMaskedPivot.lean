import ConvexLean.PolygonFunnelTangentPivotCorrect

/-! Masking edges whose first vertex projects past the query removes the
assumption that the query lies beyond the whole arm. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence

open scoped List
open BalancedStatus (Balanced size)
open MeetingTree (Tree neighbors)

noncomputable section

variable {n : ℕ}

private def rayGap (t a b : Point) : ℝ := t.2-height a b t.1

private theorem rayGap_difference {t a b c : Point} (hAB : a.1 < b.1) :
    rayGap t b c - rayGap t a b = (slope a b-slope b c)*(t.1-b.1) := by
  have hBase := height_right (a := a) (b := b) hAB.ne'
  unfold rayGap height at *
  nlinarith only [hBase]

/-- Passing edges have negative orientation and start at or before the
query in the ordered chart. -/
def maskedOrientationPivotTest (Q : Input n) (target : Point) (e : Fin n × Fin n) : Bool :=
  decide ((Q.pt e.1).1 ≤ target.1) && orientationPivotTest Q target e

private theorem masked_test_before {Q : Input n} {t : Point} {a v b : Fin n}
    (hAV : (Q.pt a).1 < (Q.pt v).1) (hVB : (Q.pt v).1 < (Q.pt b).1)
    (hSlope : slope (Q.pt v) (Q.pt b) ≤ slope (Q.pt a) (Q.pt v))
    (hNext : maskedOrientationPivotTest Q t (v,b) = true) :
    maskedOrientationPivotTest Q t (a,v) = true := by
  simp only [maskedOrientationPivotTest,Bool.and_eq_true,decide_eq_true_eq,orientationPivotTest] at hNext ⊢
  have hRight : rayGap t (Q.pt v) (Q.pt b) < 0 := sub_neg.mpr ((orient_neg_iff_below hVB).mp hNext.2)
  have hRise := mul_nonneg (sub_nonneg.mpr hSlope) (sub_nonneg.mpr hNext.1)
  have hGap := rayGap_difference (t := t) (c := Q.pt b) hAV
  have hNeg : rayGap t (Q.pt a) (Q.pt v) < 0 := by linarith only [hRight,hRise,hGap]
  exact ⟨hAV.le.trans hNext.1,(orient_neg_iff_below hAV).mpr (sub_neg.mp hNeg)⟩

/-- The masked orientation tests are prefix-closed on a sorted convex
chain, for any query location. -/
theorem masked_orientation_test_prefix (Q : Input n) (target : Point) {vertices : List (Fin n)}
    (hOrdered : vertices.Pairwise fun a b => (Q.pt a).1 < (Q.pt b).1)
    (hTurns : (neighbors vertices).IsChain fun a b =>
      slope (Q.pt b.1) (Q.pt b.2) ≤ slope (Q.pt a.1) (Q.pt a.2)) :
    (neighbors vertices).Pairwise fun a b =>
      maskedOrientationPivotTest Q target b = true → maskedOrientationPivotTest Q target a = true := by
  let test := maskedOrientationPivotTest Q target
  let rel : (Fin n × Fin n) → (Fin n × Fin n) → Prop := fun a b => test b = true → test a = true
  letI : IsTrans (Fin n × Fin n) rel := ⟨fun _ _ _ hab hbc hc => hab (hbc hc)⟩
  apply List.isChain_iff_pairwise.mp
  change (neighbors vertices).IsChain rel
  induction vertices with
  | nil => simp [neighbors]
  | cons a rest ih =>
    cases rest with
    | nil => simp [neighbors]
    | cons v rest =>
      cases rest with
      | nil => simp [neighbors]
      | cons b tail =>
        have hV := (List.pairwise_cons.mp hOrdered).2
        have hAV := (List.pairwise_cons.mp hOrdered).1 v List.mem_cons_self
        have hVB := (List.pairwise_cons.mp hV).1 b List.mem_cons_self
        change ((a,v) :: (v,b) :: neighbors (b :: tail)).IsChain _ at hTurns ⊢
        obtain ⟨hSlope,hTail⟩ := List.isChain_cons_cons.mp hTurns
        exact List.isChain_cons_cons.mpr ⟨masked_test_before hAV hVB hSlope,ih hV hTail⟩

/-- A negative-to-positive transition can only occur at a vertex whose
projection is before the query, so the mask preserves that transition. -/
theorem transition_projects_before_query {t a b c : Point}
    (hAB : a.1 < b.1) (hBC : b.1 < c.1) (hSlope : slope b c ≤ slope a b)
    (hIncoming : orient a b t < 0) (hOutgoing : 0 < orient b c t) : b.1 < t.1 := by
  have hLow : rayGap t a b < 0 := sub_neg.mpr ((orient_neg_iff_below hAB).mp hIncoming)
  have hHigh : 0 < rayGap t b c := sub_pos.mpr ((orient_pos_iff_above hBC).mp hOutgoing)
  have hRise := rayGap_difference (t := t) (c := c) hAB
  by_contra! hBad
  have hDown := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hSlope) (sub_nonpos.mpr hBad)
  linarith only [hRise,hDown,hLow,hHigh]

/-- The same logarithmic search finds a genuine transition in an ordered
projection even if the query lies before some later arm vertices. -/
theorem masked_tangent_pivot_verified (P : Input n) {cacheInput : Input n}
    {chain : Tree n} (hChain : Balanced cacheInput chain)
    (dir target : Point) (hDir : dir ≠ (0,0)) (charge : ℕ)
    (hOrder : chain.lines.Pairwise fun a b =>
      (directionChart dir (P.pt a)).1 < (directionChart dir (P.pt b)).1)
    (hTurns : ∀ a v b, [a,v,b] <:+: chain.lines → orient (P.pt a) (P.pt v) (P.pt b) ≤ 0)
    {pre post : List (Fin n)} {a v b : Fin n} (hList : chain.lines = pre ++ a :: v :: b :: post)
    (hIncoming : orient (P.pt a) (P.pt v) target < 0)
    (hOutgoing : 0 < orient (P.pt v) (P.pt b) target) :
    let query := pivotRank (maskedOrientationPivotTest (projectInput P dir hDir) (directionChart dir target)) charge chain
    query.out = pre.length+1 ∧ (chain.lines.drop query.out).head? = some v ∧
      query.steps ≤ (charge+48) * (2 * (size chain).log2+1)+8 := by
  let Q := projectInput P dir hDir
  let t := directionChart dir target
  let test := maskedOrientationPivotTest Q t
  have hScale : 0 < dir.1^2+dir.2^2 := by
    rcases eq_or_ne dir.1 0 with h | h
    · have hY : dir.2 ≠ 0 := fun hz => hDir (Prod.ext h hz)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hY)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  have hOrient (u w : Fin n) (x : Point) :
      orient (Q.pt u) (Q.pt w) (directionChart dir x) =
        (dir.1^2+dir.2^2)*orient (P.pt u) (P.pt w) x :=
    orient_directionChart dir (P.pt u) (P.pt w) x
  have hTurnQ (u w x : Fin n) (hTrip : [u,w,x] <:+: chain.lines) :
      orient (Q.pt u) (Q.pt w) (Q.pt x) ≤ 0 := by
    change orient (Q.pt u) (Q.pt w) (directionChart dir (P.pt x)) ≤ 0
    rw [hOrient]
    exact mul_nonpos_of_nonneg_of_nonpos hScale.le (hTurns u w x hTrip)
  have hSlope := adjacent_slopes_of_nonpositive_turns Q hOrder hTurnQ
  have hPrefix := masked_orientation_test_prefix Q t hOrder hSlope
  have hSearch := pivotRank_correct hChain test charge hPrefix
  have hLocalOrder : (a :: v :: b :: post).Pairwise fun a b => (Q.pt a).1 < (Q.pt b).1 := by
    change chain.lines.Pairwise (fun a b => (Q.pt a).1 < (Q.pt b).1) at hOrder
    rw [hList] at hOrder
    exact (List.pairwise_append.mp hOrder).2.1
  have hAV := (List.pairwise_cons.mp hLocalOrder).1 v List.mem_cons_self
  have hVB := (List.pairwise_cons.mp (List.pairwise_cons.mp hLocalOrder).2).1 b List.mem_cons_self
  have hTrip : [a,v,b] <:+: chain.lines := ⟨pre,post,by simpa using hList.symm⟩
  have hLocalSlope := slope_le_of_nonpositive_turn hAV hVB (hTurnQ a v b hTrip)
  have hIn : orient (Q.pt a) (Q.pt v) t < 0 := by
    change orient (Q.pt a) (Q.pt v) (directionChart dir target) < 0
    rw [hOrient]
    exact mul_neg_of_pos_of_neg hScale hIncoming
  have hOut : 0 < orient (Q.pt v) (Q.pt b) t := by
    change 0 < orient (Q.pt v) (Q.pt b) (directionChart dir target)
    rw [hOrient]
    exact mul_pos hScale hOutgoing
  have hAhead := transition_projects_before_query hAV hVB hLocalSlope hIn hOut
  have hA : (Q.pt a).1 ≤ t.1 := hAV.le.trans hAhead.le
  have hPass : test (a,v) = true := by simp [test,maskedOrientationPivotTest,orientationPivotTest,hA,hIn]
  have hFail : test (v,b) = false := by simp [test,maskedOrientationPivotTest,orientationPivotTest,not_lt_of_ge hOut.le]
  rw [hList] at hPrefix hSearch
  have hRank := hSearch.trans (transition_rank hPrefix hPass hFail)
  refine ⟨hRank,?_,pivotRank_steps_log hChain test charge⟩
  rw [hRank,hList]
  simp [List.drop_append]

end

end ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence
