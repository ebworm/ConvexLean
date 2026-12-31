import ConvexLean.PolygonFunnelOrientationPivot
import ConvexLean.PolygonFunnelActualTurns

/-! Turn signs certify the slope order used by the binary tangent search
in any orientation-preserving projection chart. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence

open scoped List
open MeetingTree (neighbors)

noncomputable section

variable {n : ℕ}

/-- An orthogonal chart whose first coordinate is projection along the
chosen direction, with an irrelevant common positive scale. -/
def directionChart (dir p : Point) : Point :=
  (dir.1*p.1+dir.2*p.2,dir.1*p.2-dir.2*p.1)

theorem orient_directionChart (dir a b c : Point) :
    orient (directionChart dir a) (directionChart dir b) (directionChart dir c) =
      (dir.1^2+dir.2^2)*orient a b c := by
  unfold directionChart orient
  dsimp
  ring

private theorem direction_chart_scale_pos (dir : Point) (hDir : dir ≠ (0,0)) :
    0 < dir.1^2+dir.2^2 := by
  have hCoord : dir.1 ≠ 0 ∨ dir.2 ≠ 0 := by
    contrapose! hDir
    exact Prod.ext hDir.1 hDir.2
  rcases hCoord with h | h
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)

theorem directionChart_injective (dir : Point) (hDir : dir ≠ (0,0)) :
    Function.Injective (directionChart dir) := by
  intro a b h
  have hFirst := congrArg Prod.fst h
  have hSecond := congrArg Prod.snd h
  change dir.1*a.1+dir.2*a.2 = dir.1*b.1+dir.2*b.2 at hFirst
  change dir.1*a.2-dir.2*a.1 = dir.1*b.2-dir.2*b.1 at hSecond
  have hScale : dir.1^2+dir.2^2 ≠ 0 := (direction_chart_scale_pos dir hDir).ne'
  apply Prod.ext
  · apply mul_left_cancel₀ hScale
    linear_combination dir.1*hFirst-dir.2*hSecond
  · apply mul_left_cancel₀ hScale
    linear_combination dir.2*hFirst+dir.1*hSecond

def projectInput (P : Input n) (dir : Point) (hDir : dir ≠ (0,0)) : Input n where
  pt := directionChart dir ∘ P.pt
  distinct := (directionChart_injective dir hDir).comp P.distinct

/-- The executable sign test is invariant under such a chart. -/
theorem orientationPivotTest_projectInput (P : Input n) (dir : Point)
    (hDir : dir ≠ (0,0)) (t : Point) (e : Fin n × Fin n) :
    orientationPivotTest (projectInput P dir hDir) (directionChart dir t) e =
      orientationPivotTest P t e := by
  unfold orientationPivotTest
  change decide (orient (directionChart dir (P.pt e.1))
    (directionChart dir (P.pt e.2)) (directionChart dir t) < 0) = _
  rw [orient_directionChart]
  have hScale := direction_chart_scale_pos dir hDir
  have hSign : (dir.1^2+dir.2^2)*orient (P.pt e.1) (P.pt e.2) t < 0 ↔
      orient (P.pt e.1) (P.pt e.2) t < 0 := by
    constructor
    · intro hn
      by_contra! h
      exact hn.not_ge (mul_nonneg hScale.le h)
    · exact mul_neg_of_pos_of_neg hScale
  simp only [hSign]

/-- In increasing abscissa order, a nonpositive turn is precisely a
nonincreasing adjacent slope. -/
theorem slope_le_of_nonpositive_turn {a b c : Point} (hAB : a.1 < b.1) (hBC : b.1 < c.1)
    (hTurn : orient a b c ≤ 0) : slope b c ≤ slope a b := by
  have hIdentity : orient a b c = ((b.1-a.1)*(c.1-b.1))*(slope b c-slope a b) := by
    have hA := slope_mul_dx hAB.ne'
    have hB := slope_mul_dx hBC.ne'
    unfold orient
    linear_combination (c.1-b.1)*hA-(b.1-a.1)*hB
  rw [hIdentity] at hTurn
  by_contra! hBad
  exact (not_lt_of_ge hTurn) (mul_pos (mul_pos (sub_pos.mpr hAB) (sub_pos.mpr hBC)) (sub_pos.mpr hBad))

theorem adjacent_slopes_of_nonpositive_turns (P : Input n) {vertices : List (Fin n)}
    (hOrdered : vertices.Pairwise fun a b => (P.pt a).1 < (P.pt b).1)
    (hTurns : ∀ a v b, [a,v,b] <:+: vertices → orient (P.pt a) (P.pt v) (P.pt b) ≤ 0) :
    (neighbors vertices).IsChain fun a b => slope (P.pt b.1) (P.pt b.2) ≤ slope (P.pt a.1) (P.pt a.2) := by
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
        have hHead : [a,v,b] <:+: a :: v :: b :: tail := List.infix_append_left
        have hTail : v :: b :: tail <:+: a :: v :: b :: tail := by
          have h : v :: b :: tail <:+: [a] ++ (v :: b :: tail) := List.infix_append_right
          exact h
        change ((a,v) :: (v,b) :: neighbors (b :: tail)).IsChain _
        exact List.isChain_cons_cons.mpr
          ⟨slope_le_of_nonpositive_turn hAV hVB (hTurns a v b hHead),
           ih hV (fun u x w h => hTurns u x w (h.trans hTail))⟩

/-- Within a chart in which an arm points toward the query, the signed
orientation tests are prefix-closed whenever the actual arm turns are
nonpositive. The tests themselves use the original coordinates. -/
theorem orientation_test_prefix_of_projected_turns (P : Input n) {vertices : List (Fin n)}
    (dir target : Point) (hDir : dir ≠ (0,0))
    (hOrder : vertices.Pairwise fun a b =>
      (directionChart dir (P.pt a)).1 < (directionChart dir (P.pt b)).1)
    (hAhead : ∀ u ∈ vertices, (directionChart dir (P.pt u)).1 ≤ (directionChart dir target).1)
    (hTurns : ∀ a v b, [a,v,b] <:+: vertices → orient (P.pt a) (P.pt v) (P.pt b) ≤ 0) :
    (neighbors vertices).Pairwise fun a b =>
      orientationPivotTest P target b = true → orientationPivotTest P target a = true := by
  let Q := projectInput P dir hDir
  have hTurnQ (a v b : Fin n) (hTrip : [a,v,b] <:+: vertices) :
      orient (Q.pt a) (Q.pt v) (Q.pt b) ≤ 0 := by
    change orient (directionChart dir (P.pt a)) (directionChart dir (P.pt v)) (directionChart dir (P.pt b)) ≤ 0
    rw [orient_directionChart]
    exact mul_nonpos_of_nonneg_of_nonpos (direction_chart_scale_pos dir hDir).le (hTurns a v b hTrip)
  have hArm : ProjectedArm Q (directionChart dir target) vertices :=
    ⟨hOrder,hAhead,adjacent_slopes_of_nonpositive_turns Q hOrder hTurnQ⟩
  simpa only [Q,orientationPivotTest_projectInput] using hArm.orientation_test_prefix

end

end ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence
