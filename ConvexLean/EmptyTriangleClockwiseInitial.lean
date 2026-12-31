import ConvexLean.EmptyTriangleClockwiseBacklinks
import ConvexLean.EmptyTriangleClockwiseBay

namespace ConvexLean.EmptyTriangleClockwiseIndex

open EmptyTriangleDualSweep (Lines Parents bayStop)

variable {n : Nat}

theorem Boundary.first_member {parents : Parents n} {line first : Option (Fin n)} {chain : List (Fin n)}
    (h : Boundary parents line first chain) {p : Fin n} (hp : first = some p) : p ∈ chain ∨ line = some p := by
  induction h with
  | «end» => exact Or.inr hp
  | step hStop hNext ih =>
    rcases ih hp with hm | he
    · exact Or.inl (List.mem_cons_of_mem _ hm)
    · exact Or.inl (List.mem_cons.mpr (Or.inl (Option.some.inj he).symm))

theorem Boundary.next_member {parents : Parents n} {line first : Option (Fin n)} {chain : List (Fin n)}
    (h : Boundary parents line first chain) {p q : Fin n} (hp : p ∈ chain) (hq : parents.get p = some q) :
    q ∈ chain ∨ line = some q := by
  induction h with
  | «end» => exact (List.not_mem_nil hp).elim
  | step hStop hNext ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Or.inr (hStop.symm.trans hq)
    · rcases ih hp with hm | he
      · exact Or.inl (List.mem_cons_of_mem _ hm)
      · exact Or.inl (List.mem_cons.mpr (Or.inl (Option.some.inj he).symm))

private theorem bayStop_closed (L : Lines n) (parents : Parents n) (a : Fin n) (set : Fin n → Prop)
    (hClosed : ∀ i j, set i → parents.get i = some j → set j)
    {first : Option (Fin n)} {best : Fin n} (fuel : Nat)
    (hFirst : ∀ i, first = some i → set i) (hBest : (bayStop L true parents a fuel first).out = some best) :
    set best := by
  induction fuel generalizing first with
  | zero => simp [bayStop] at hBest
  | succ fuel ih =>
    cases first with
    | none => simp [bayStop] at hBest
    | some i =>
      by_cases hHit : ((decide (L.slope a < L.slope i)) && (parents.get i).elim true (L.leftTurn a i)) = true
      · have he : i = best := by simpa [bayStop,hHit] using hBest
        subst best
        exact hFirst i rfl
      · exact ih (fun j hj => hClosed i j (hFirst i rfl) hj) (by simpa [bayStop,hHit] using hBest)

theorem At.bayStop_mem_upperLines {t : Index n} {edge : Edge n} {shape : Shape n}
    (hAt : At t edge none shape) (L : Lines n) (parents : Parents n) (a : Fin n) (fuel : Nat)
    (hStops : ∀ i ∈ shape.joints, parents.get i = (t.joints.get i).stop)
    {p : Fin n} (hp : (bayStop L true parents a fuel shape.first).out = some p) : p ∈ shape.upperLines := by
  have hChain := hAt.upper_boundary parents hStops
  refine bayStop_closed L parents a (fun j => j ∈ shape.upperLines) ?_ fuel ?_ hp
  · intro i j hi hj
    exact (hChain.next_member hi hj).resolve_right (by simp)
  · intro i hi
    exact (hChain.first_member hi).resolve_right (by simp)

open EmptyTriangleDualBayGeometry (Frontier crossing ordinate_le_before ordinate_at_crossing)

variable {P : Input n}

private theorem crossing_swap (P : Input n) (a b : Fin n) : crossing P a b = crossing P b a := slope_symm _ _

private theorem crossing_distinct {F : Frontier P} (hGP : Projection.GeneralPosition P) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : crossing P a b ≠ crossing P a c := by
  intro he
  have hAB : Projection.dx (P.pt a) (P.pt b) ≠ 0 := sub_ne_zero.mpr (fun he => hab (F.distinctSlopes he.symm))
  have hAC : Projection.dx (P.pt a) (P.pt c) ≠ 0 := sub_ne_zero.mpr (fun he => hac (F.distinctSlopes he.symm))
  apply hGP a b c hab hac hbc
  rw [Projection.orient_anchor_eq hAB hAC]
  change Projection.dx (P.pt a) (P.pt b)*Projection.dx (P.pt a) (P.pt c)*
    (crossing P a c-crossing P a b) = 0
  rw [he,sub_self,mul_zero]

theorem initial_contact_after_previous {F : Frontier P} (hChron : F.chronological)
    (hGP : Projection.GeneralPosition P) {a i p : Fin n}
    (hi : F.ahead a i) (ha : F.UpperStop a p) (hPrev : F.UpperStop i p) :
    crossing P i p < crossing P a p := by
  have hBelow := Frontier.upperStop_dominates hChron ha hi
  rw [ordinate_at_crossing P ha.steeper] at hBelow
  have hLe := (EmptyTriangleDualBayGeometry.ordinate_le_after P hPrev.steeper _).mp hBelow
  apply lt_of_le_of_ne hLe
  rw [crossing_swap P i p,crossing_swap P a p]
  exact crossing_distinct (F := F) hGP (fun he => hPrev.steeper.ne (congrArg (fun j => (P.pt j).1) he.symm))
    (fun he => (lt_irrefl _) (he ▸ ha.steeper)) (fun he => (Nat.lt_irrefl _) (he ▸ hi))

theorem initial_contact_before_parent {F : Frontier P} (hChron : F.chronological)
    (hGP : Projection.GeneralPosition P) {a p q : Fin n}
    (ha : F.UpperStop a p) (hp : F.UpperStop p q) : crossing P a p < crossing P p q := by
  have hBelow := Frontier.upperStop_dominates hChron ha (ha.ahead.trans hp.ahead)
  rw [ordinate_at_crossing P ha.steeper] at hBelow
  have hLe := (ordinate_le_before P hp.steeper _).mp hBelow
  apply lt_of_le_of_ne hLe
  rw [crossing_swap P a p]
  exact crossing_distinct (F := F) hGP
    (fun h => ha.steeper.ne (congrArg (fun j => (P.pt j).1) h.symm))
    (fun h => hp.steeper.ne (congrArg (fun j => (P.pt j).1) h))
    (fun h => (ha.steeper.trans hp.steeper).ne (congrArg (fun j => (P.pt j).1) h))

theorem At.initial_window {F : Frontier P} (hChron : F.chronological) (hGP : Projection.GeneralPosition P)
    {t : Index n} {edge : Edge n} {line : Option (Fin n)} {shape : Shape n} {right : Option ℝ} {a p : Fin n}
    (hAt : At t edge line shape) (hTimed : shape.Timed P line right)
    (hP : p ∈ shape.upperLines) (hStop : F.UpperStop a p)
    (hAhead : ∀ i, some i ∈ shape.leaves → F.ahead a i)
    (hStops : ∀ i j, (t.joints.get i).stop = some j → F.UpperStop i j) :
    HitWindow P a ⟨.upper p,some p⟩ shape edge line right := by
  induction hAt generalizing right with
  | dummy | leaf => simp [Shape.upperLines] at hP
  | fork hChild hCarrier hUpper hLower ihUpper ihLower =>
    rename_i edge i line upper lower
    rcases List.mem_cons.mp hP with rfl | hP
    · apply HitWindow.down
      refine .here rfl rfl ?_ ?_
      · cases line with
        | none => exact True.intro
        | some q => exact initial_contact_before_parent hChron hGP hStop (hStops p q hCarrier)
      · cases hUpper with
        | leaf => exact True.intro
        | fork hChild hParent hUU hUL =>
          rename_i j u l
          have hLast := u.last_mem
          rw [hUU.last_eq_line] at hLast
          have hAheadJ : F.ahead a j := hAhead j (List.mem_append_left _ (List.mem_append_left _ hLast))
          exact ⟨initial_contact_after_previous hChron hGP hAheadJ hStop (hStops j p hParent),hTimed.2.1.2⟩
    · exact .down (ihUpper hTimed.2.1 hP (fun j hj => hAhead j (List.mem_append_left _ hj)))

end ConvexLean.EmptyTriangleClockwiseIndex
