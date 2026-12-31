import ConvexLean.PolygonMonotoneBoundaryWeight

/-! The maintained chain is reflex toward the unprocessed region.
At a switch of chain, a facing first edge forces every stack edge to face
the new vertex. -/

namespace ConvexLean.PolygonVisibility.MonotoneTriangulation

noncomputable section

variable {n : ℕ}

def reflexChain (P : Input n) (upper : Bool) : Fin n → List (Fin n) → Prop
  | c, b :: a :: below => ¬ earTurn P upper a b c ∧ reflexChain P upper b (a :: below)
  | _, _ => True

theorem pushSame_reflex (P : Input n) (upper : Bool) (v top : Fin n)
    (below : List (Fin n)) (h : reflexChain P upper top below) :
    reflexChain P upper (pushSame P upper v top below).out.stack.top
      (pushSame P upper v top below).out.stack.below := by
  induction below generalizing top with
  | nil => trivial
  | cons a tail ih =>
    by_cases hPop : earTurn P upper a top v
    · simp only [pushSame,ite_eq_left hPop]
      apply ih a
      cases tail with
      | nil => trivial
      | cons b tail => exact h.2
    · simp only [pushSame,ite_eq_right hPop]
      exact ⟨hPop,h⟩

theorem insertEvent_upper (P : Input n) (S : Stack n) (e : Event n) :
    (insertEvent P S e).out.stack.upper = e.upper := by
  have hPush (top : Fin n) (below : List (Fin n)) :
      (pushSame P e.upper e.vertex top below).out.stack.upper = e.upper := by
    induction below generalizing top with
    | nil => rfl
    | cons a xs ih =>
      by_cases h : earTurn P e.upper a top e.vertex
      · simpa [pushSame,h] using ih a
      · simp [pushSame,h]
  by_cases h : e.upper = S.upper
  · simpa [insertEvent,h] using hPush S.top S.below
  · simp [insertEvent,h]

theorem insertEvent_reflex (P : Input n) (S : Stack n) (e : Event n)
    (h : reflexChain P S.upper S.top S.below) :
    let t := (insertEvent P S e).out.stack
    reflexChain P t.upper t.top t.below := by
  change reflexChain P (insertEvent P S e).out.stack.upper
    (insertEvent P S e).out.stack.top (insertEvent P S e).out.stack.below
  rw [insertEvent_upper]
  by_cases hSame : e.upper = S.upper
  · simp only [insertEvent,ite_eq_left hSame]
    exact pushSame_reflex P e.upper e.vertex S.top S.below (hSame.symm ▸ h)
  · simp [insertEvent,hSame,reflexChain]

/-- The turn of the oldest segment toward the vertex on the opposite chain. -/
def baseTurn (P : Input n) (upper : Bool) (v : Fin n) : Fin n → List (Fin n) → Prop
  | _, [] => True
  | top, [a] => earTurn P upper a top v
  | _, a :: b :: below => baseTurn P upper v a (b :: below)

private theorem orient_four_abscissa (a b c v : Point) :
    (b.1-a.1)*orient b c v = (c.1-b.1)*orient a b v-(v.1-b.1)*orient a b c := by
  unfold orient
  ring

theorem facing_propagates (P : Input n) (upper : Bool) {a b c v : Fin n}
    (hab : abscissa P a < abscissa P b) (hbc : abscissa P b < abscissa P c)
    (hcv : abscissa P c < abscissa P v)
    (hReflex : ¬ earTurn P upper a b c) (hFaces : earTurn P upper a b v) :
    earTurn P upper b c v := by
  have hAB : 0 < (P.pt b).1-(P.pt a).1 := sub_pos.mpr hab
  have hBC : 0 < (P.pt c).1-(P.pt b).1 := sub_pos.mpr hbc
  have hBV : 0 < (P.pt v).1-(P.pt b).1 := sub_pos.mpr (hbc.trans hcv)
  have h := orient_four_abscissa (P.pt a) (P.pt b) (P.pt c) (P.pt v)
  cases upper with
  | false =>
    simp only [earTurn,Bool.false_eq_true,ite_false] at hReflex hFaces ⊢
    have hProd : 0 < ((P.pt b).1-(P.pt a).1)*orient (P.pt b) (P.pt c) (P.pt v) := by
      rw [h]
      linarith only [mul_pos hBC hFaces,mul_nonpos_of_nonneg_of_nonpos hBV.le (le_of_not_gt hReflex)]
    exact pos_of_mul_pos_right hProd hAB.le
  | true =>
    simp only [earTurn,ite_true] at hReflex hFaces ⊢
    have hProd : ((P.pt b).1-(P.pt a).1)*orient (P.pt b) (P.pt c) (P.pt v) < 0 := by
      rw [h]
      linarith only [mul_neg_of_pos_of_neg hBC hFaces,mul_nonneg hBV.le (le_of_not_gt hReflex)]
    exact neg_of_mul_neg_right hProd hAB.le

theorem flushTurns_of_baseTurn (P : Input n) (upper : Bool) (v top : Fin n) (below : List (Fin n))
    (hDown : (Stack.mk top below upper).decreasing P) (hNew : abscissa P top < abscissa P v)
    (hReflex : reflexChain P upper top below) (hBase : baseTurn P upper v top below) :
    flushTurns P upper v top below := by
  induction below generalizing top with
  | nil => trivial
  | cons a below ih =>
    cases below with
    | nil => exact ⟨hBase,trivial⟩
    | cons b below =>
      obtain ⟨hAfter,hTail⟩ := List.pairwise_cons.mp hDown
      have hAT := hAfter a List.mem_cons_self
      have hBA := (List.pairwise_cons.mp hTail).1 b List.mem_cons_self
      have hNext := ih a hTail (hAT.trans hNew) hReflex.2 hBase
      exact ⟨facing_propagates P upper hBA hAT hNew hReflex.1 hNext.1,hNext⟩

end

end ConvexLean.PolygonVisibility.MonotoneTriangulation
