import ConvexLean.EmptyTriangleClockwiseFrontier
import ConvexLean.EmptyTriangleDualCut

namespace ConvexLean.EmptyTriangleClockwiseIndex

open EmptyTriangleDualBayGeometry (Frontier crossing ordinate ordinate_le_after ordinate_at_crossing)

variable {n : Nat} {P : Input n}

private theorem crossing_swap (P : Input n) (a b : Fin n) : crossing P a b = crossing P b a := slope_symm _ _

theorem turn_left_stop {a d p : Fin n} (ha : (P.pt a).1 < (P.pt p).1) (hd : (P.pt d).1 < (P.pt p).1) :
    0 < orient (P.pt a) (P.pt p) (P.pt d) ↔ crossing P d p < crossing P a p := by
  have haSlope := slope_mul_dx (a := P.pt a) (b := P.pt p) ha.ne.symm
  have hdSlope := slope_mul_dx (a := P.pt d) (b := P.pt p) hd.ne.symm
  have he : orient (P.pt a) (P.pt p) (P.pt d) =
      ((P.pt p).1-(P.pt a).1)*((P.pt p).1-(P.pt d).1)*(crossing P a p-crossing P d p) := by
    unfold orient crossing
    linear_combination -((P.pt p).1-(P.pt d).1)*haSlope+((P.pt p).1-(P.pt a).1)*hdSlope
  rw [he,mul_pos_iff_of_pos_left (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hd)),sub_pos]

private theorem ordinate_lt_after {a p : Fin n} (h : (P.pt a).1 < (P.pt p).1) {r : ℝ}
    (hr : crossing P a p < r) : ordinate P a r < ordinate P p r := by
  have hLe := (ordinate_le_after P h r).mpr hr.le
  apply lt_of_le_of_ne hLe
  intro he
  have hRev := (EmptyTriangleDualBayGeometry.ordinate_le_before P h r).mp he.ge
  exact hr.not_ge hRev

theorem initial_below_of_ready {F : Frontier P} {a b p : Fin n} (hReady : F.Ready a b)
    (hStop : F.UpperStop b p) : ordinate P a (crossing P b p) < ordinate P p (crossing P b p) := by
  have hNe : p ≠ a := fun he => hReady.steeper.not_gt (he ▸ hStop.steeper)
  have hTime := hReady.firstB p hNe (Or.inl ⟨hStop.ahead,hStop.steeper⟩)
  rw [crossing_swap P b a] at hTime
  rw [← ordinate_at_crossing P hStop.steeper]
  exact ordinate_lt_after hReady.steeper hTime

theorem before_right_from_below {F : Frontier P} {a p q : Fin n}
    (hChron : F.chronological) (hAhead : F.ahead a p) (hFuture : F.future p q)
    (hBelow : ordinate P a (crossing P p q) < ordinate P p (crossing P p q)) :
    (P.pt a).1 < (P.pt p).1 ∧ crossing P a p < crossing P p q := by
  have hNe : a ≠ p := fun he => (Nat.lt_irrefl _) (he ▸ hAhead)
  have hSlope : (P.pt a).1 < (P.pt p).1 := by
    rcases lt_or_gt_of_ne (fun he => hNe (F.distinctSlopes he)) with h | h
    · exact h
    · have hTime := hChron p a q (Or.inr ⟨hAhead,h⟩) hFuture
      exact (hBelow.not_gt (ordinate_lt_after h hTime)).elim
  have hLe := (ordinate_le_after P hSlope _).mp hBelow.le
  refine ⟨hSlope,lt_of_le_of_ne hLe ?_⟩
  intro he
  rw [← he,ordinate_at_crossing P hSlope] at hBelow
  exact (lt_irrefl _) hBelow

theorem below_next_of_miss {a d p : Fin n} (hGP : Projection.GeneralPosition P)
    (ha : (P.pt a).1 < (P.pt p).1) (hd : (P.pt d).1 < (P.pt p).1)
    (hne : a ≠ d) (hMiss : ¬ 0 < orient (P.pt a) (P.pt p) (P.pt d)) :
    ordinate P a (crossing P d p) < ordinate P d (crossing P d p) := by
  have hTime := le_of_not_gt (fun h => hMiss ((turn_left_stop ha hd).mpr h))
  have hStrict : crossing P a p < crossing P d p := by
    apply lt_of_le_of_ne hTime
    intro he
    have hAP : Projection.dx (P.pt p) (P.pt a) ≠ 0 := sub_ne_zero.mpr ha.ne
    have hDP : Projection.dx (P.pt p) (P.pt d) ≠ 0 := sub_ne_zero.mpr hd.ne
    have hpA : p ≠ a := fun h => ha.ne (congrArg (fun i => (P.pt i).1) h.symm)
    have hpD : p ≠ d := fun h => hd.ne (congrArg (fun i => (P.pt i).1) h.symm)
    apply hGP p a d hpA hpD hne
    rw [Projection.orient_anchor_eq hAP hDP]
    change Projection.dx (P.pt p) (P.pt a)*Projection.dx (P.pt p) (P.pt d)*
      (crossing P p d-crossing P p a) = 0
    rw [crossing_swap P p a,crossing_swap P p d,he,sub_self,mul_zero]
  rw [ordinate_at_crossing P hd]
  exact ordinate_lt_after ha hStrict

def Earlier (left right : Option ℝ) : Prop :=
  right.elim True (fun r => left.elim False (fun l => l < r))

def Shape.Timed (P : Input n) : Shape n → Option (Fin n) → Option ℝ → Prop
  | .dummy,_,_ | .leaf _,_,_ => True
  | .fork j upper lower,line,right =>
    let time := line.map (crossing P j)
    Earlier time right ∧ upper.Timed P (some j) time ∧ lower.Timed P line time

/-- The two lines at a ready crossing have no earlier attachment on
    either incoming edge of its horizon junction. -/
theorem At.ready_children {t : Index n} {edge : Edge n} {right : Option ℝ}
    {a b : Fin n} {upper lower : Shape n} {F : Frontier P}
    (hShape : At t edge (some b) (.fork a upper lower))
    (hTimed : (Shape.fork a upper lower).Timed P (some b) right)
    (hReady : F.Ready a b)
    (hStops : ∀ i j, (t.joints.get i).stop = some j → F.UpperStop i j) :
    upper = .leaf a ∧ lower = .leaf b := by
  cases hShape with
  | fork hChild hStop hUpper hLower =>
    have hTimeUpper : upper.Timed P (some a) (some (crossing P a b)) := hTimed.2.1
    have hTimeLower : lower.Timed P (some b) (some (crossing P a b)) := hTimed.2.2
    constructor
    · cases hUpper with
      | leaf => rfl
      | fork hChild hStop hU hL =>
        rename_i i u l
        have hp := hStops i a hStop
        have hNe : i ≠ b := by
          intro he
          subst i
          exact hReady.steeper.not_gt hp.steeper
        have hBefore : crossing P i a < crossing P a b := hTimeUpper.1
        rw [crossing_swap P i a] at hBefore
        exact (hBefore.not_gt (hReady.firstA i hNe (Or.inr ⟨hp.ahead,hp.steeper⟩))).elim
    · cases hLower with
      | leaf => rfl
      | fork hChild hStop hU hL =>
        rename_i i u l
        have hBefore : crossing P i b < crossing P a b := hTimeLower.1
        have hNe : i ≠ a := fun he => by subst i; exact (lt_irrefl _) hBefore
        have hp := hStops i b hStop
        rw [crossing_swap P i b,crossing_swap P a b] at hBefore
        exact (hBefore.not_gt (hReady.firstB i hNe (Or.inr ⟨hp.ahead,hp.steeper⟩))).elim

end ConvexLean.EmptyTriangleClockwiseIndex
