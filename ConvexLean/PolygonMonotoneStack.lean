import ConvexLean.PolygonTriangulationRun

/-! The stack pass for triangulating two increasing boundary chains.
The stack is kept in decreasing abscissa order. -/

namespace ConvexLean.PolygonVisibility.MonotoneTriangulation

open Cost (Counted)

noncomputable section

variable {n : ℕ}

structure Event (n : ℕ) where
  vertex : Fin n
  upper : Bool

structure Stack (n : ℕ) where
  top : Fin n
  below : List (Fin n)
  upper : Bool

structure Output (n : ℕ) where
  stack : Stack n
  triangles : List (BoundaryTriangle n)

def abscissa (P : Input n) (v : Fin n) : ℝ := (P.pt v).1

def clockwiseTriangle (P : Input n) (a b c : Fin n) : BoundaryTriangle n :=
  if orient (P.pt a) (P.pt b) (P.pt c) < 0 then #v[a,b,c] else #v[b,a,c]

theorem clockwiseTriangle_clockwise (P : Input n) (hGP : Projection.GeneralPosition P)
    {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (clockwiseTriangle P a b c).clockwise P := by
  by_cases h : orient (P.pt a) (P.pt b) (P.pt c) < 0
  · rw [clockwiseTriangle,ite_eq_left h]
    exact h
  · rw [clockwiseTriangle,ite_eq_right h]
    change orient (P.pt b) (P.pt a) (P.pt c) < 0
    rw [orient_swap]
    exact neg_neg_of_pos (lt_of_le_of_ne (le_of_not_gt h) (hGP a b c hab hac hbc).symm)

def earTurn (P : Input n) (upper : Bool) (a b c : Fin n) : Prop :=
  if upper then orient (P.pt a) (P.pt b) (P.pt c) < 0
  else 0 < orient (P.pt a) (P.pt b) (P.pt c)

instance (P : Input n) (upper : Bool) (a b c : Fin n) : Decidable (earTurn P upper a b c) :=
  Classical.propDecidable _

/-- Pop the visible suffix of the active chain, then push the new vertex. -/
def pushSame (P : Input n) (upper : Bool) (v : Fin n) :
    Fin n → List (Fin n) → Counted (Output n)
  | top, [] => ⟨⟨⟨v,[top],upper⟩,[]⟩,12⟩
  | top, a :: tail =>
    if earTurn P upper a top v then
      let rest := pushSame P upper v a tail
      ⟨⟨rest.out.stack,clockwiseTriangle P a top v :: rest.out.triangles⟩,rest.steps+40⟩
    else ⟨⟨⟨v,top :: a :: tail,upper⟩,[]⟩,28⟩

/-- At a change of chain, the old stack is a fan toward the new vertex. -/
def flushStack (P : Input n) (v : Fin n) : Fin n → List (Fin n) → Counted (List (BoundaryTriangle n))
  | _, [] => ⟨[],4⟩
  | top, a :: tail =>
    let rest := flushStack P v a tail
    ⟨clockwiseTriangle P a top v :: rest.out,rest.steps+32⟩

def insertEvent (P : Input n) (S : Stack n) (e : Event n) : Counted (Output n) :=
  if e.upper = S.upper then pushSame P e.upper e.vertex S.top S.below else
    let faces := flushStack P e.vertex S.top S.below
    ⟨⟨⟨e.vertex,[S.top],e.upper⟩,faces.out⟩,faces.steps+20⟩

def walk (P : Input n) : List (Event n) → Stack n → Counted (Output n)
  | [], S => ⟨⟨S,[]⟩,4⟩
  | e :: events, S =>
    let hit := insertEvent P S e
    let rest := walk P events hit.out.stack
    ⟨⟨rest.out.stack,hit.out.triangles ++ rest.out.triangles⟩,
      hit.steps+rest.steps+8*hit.out.triangles.length+8⟩

theorem pushSame_accounting (P : Input n) (upper : Bool) (v top : Fin n) (below : List (Fin n)) :
    let r := pushSame P upper v top below
    r.out.stack.below.length + r.out.triangles.length = below.length+1 ∧
      r.steps ≤ 40*r.out.triangles.length+28 := by
  induction below generalizing top with
  | nil => simp [pushSame]
  | cons a tail ih =>
    by_cases h : earTurn P upper a top v
    · have ⟨hCount,hSteps⟩ := ih a
      simp only [pushSame,ite_eq_left h,List.length_cons]
      exact ⟨by omega,by omega⟩
    · simp [pushSame,h]

theorem flushStack_accounting (P : Input n) (v top : Fin n) (below : List (Fin n)) :
    (flushStack P v top below).out.length = below.length ∧
      (flushStack P v top below).steps = 32*below.length+4 := by
  induction below generalizing top with
  | nil => exact ⟨rfl,rfl⟩
  | cons a tail ih =>
    obtain ⟨hLength,hSteps⟩ := ih a
    change (clockwiseTriangle P a top v :: (flushStack P v a tail).out).length = tail.length+1 ∧
      (flushStack P v a tail).steps+32 = 32*(tail.length+1)+4
    rw [List.length_cons,hLength,hSteps,Nat.mul_succ]
    exact ⟨rfl,by omega⟩

theorem insertEvent_accounting (P : Input n) (S : Stack n) (e : Event n) :
    let r := insertEvent P S e
    r.out.stack.below.length+r.out.triangles.length = S.below.length+1 ∧
      r.steps ≤ 40*r.out.triangles.length+28 := by
  by_cases h : e.upper = S.upper
  · simpa [insertEvent,h] using pushSame_accounting P e.upper e.vertex S.top S.below
  · have ⟨hLength,hSteps⟩ := flushStack_accounting P e.vertex S.top S.below
    simp only [insertEvent,ite_eq_right h,List.length_singleton,hLength,hSteps]
    omega

theorem walk_accounting (P : Input n) (events : List (Event n)) (S : Stack n) :
    let r := walk P events S
    r.out.stack.below.length+r.out.triangles.length = S.below.length+events.length ∧
      r.steps ≤ 48*r.out.triangles.length+36*events.length+4 := by
  induction events generalizing S with
  | nil => simp [walk]
  | cons e events ih =>
    obtain ⟨hCount,hSteps⟩ := insertEvent_accounting P S e
    obtain ⟨hMore,hCost⟩ := ih (insertEvent P S e).out.stack
    simp only [walk,List.length_append,List.length_cons,Nat.mul_succ,Nat.mul_add]
    exact ⟨by omega,by omega⟩

theorem walk_steps (P : Input n) (events : List (Event n)) (left : Fin n) (upper : Bool) :
    (walk P events ⟨left,[],upper⟩).steps ≤ 84*events.length+4 := by
  obtain ⟨hCount,hSteps⟩ := walk_accounting P events ⟨left,[],upper⟩
  simp only [List.length_nil,zero_add] at hCount
  omega

def Stack.decreasing (P : Input n) (S : Stack n) : Prop :=
  (S.top :: S.below).Pairwise fun a b => abscissa P b < abscissa P a

private theorem Stack.push_decreasing (P : Input n) (S : Stack n)
    (h : S.decreasing P) (v : Fin n) (hv : abscissa P S.top < abscissa P v) (upper : Bool) :
    (Stack.mk v (S.top :: S.below) upper).decreasing P := by
  change (v :: S.top :: S.below).Pairwise _
  refine List.pairwise_cons.mpr ⟨?_,h⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hw
  · exact hv
  · exact ((List.pairwise_cons.mp h).1 w hw).trans hv

theorem pushSame_clockwise (P : Input n) (hGP : Projection.GeneralPosition P)
    (upper : Bool) (v top : Fin n) (below : List (Fin n))
    (hOld : (Stack.mk top below upper).decreasing P) (hNew : abscissa P top < abscissa P v) :
    (pushSame P upper v top below).out.stack.decreasing P ∧
      ∀ f ∈ (pushSame P upper v top below).out.triangles, f.clockwise P := by
  induction below generalizing top with
  | nil => exact ⟨(Stack.mk top [] upper).push_decreasing P hOld v hNew upper,by simp [pushSame]⟩
  | cons a tail ih =>
    by_cases h : earTurn P upper a top v
    · obtain ⟨hA,hTail⟩ := List.pairwise_cons.mp hOld
      have hBefore : abscissa P a < abscissa P top := hA a List.mem_cons_self
      have ⟨hStack,hFaces⟩ := ih a hTail (hBefore.trans hNew)
      simp only [pushSame,ite_eq_left h]
      refine ⟨hStack,fun f hf => ?_⟩
      rcases List.mem_cons.mp hf with rfl | hf
      · exact clockwiseTriangle_clockwise P hGP
          (fun he => hBefore.ne (congrArg (abscissa P) he))
          (fun he => (hBefore.trans hNew).ne (congrArg (abscissa P) he))
          (fun he => hNew.ne (congrArg (abscissa P) he))
      · exact hFaces f hf
    · simp only [pushSame,ite_eq_right h]
      exact ⟨(Stack.mk top (a :: tail) upper).push_decreasing P hOld v hNew upper,by simp⟩

theorem flushStack_clockwise (P : Input n) (hGP : Projection.GeneralPosition P)
    (v top : Fin n) (below : List (Fin n))
    (hOld : (Stack.mk top below false).decreasing P) (hNew : abscissa P top < abscissa P v) :
    ∀ f ∈ (flushStack P v top below).out, f.clockwise P := by
  induction below generalizing top with
  | nil => simp [flushStack]
  | cons a tail ih =>
    obtain ⟨hA,hTail⟩ := List.pairwise_cons.mp hOld
    have hBefore : abscissa P a < abscissa P top := hA a List.mem_cons_self
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact clockwiseTriangle_clockwise P hGP
        (fun he => hBefore.ne (congrArg (abscissa P) he))
        (fun he => (hBefore.trans hNew).ne (congrArg (abscissa P) he))
        (fun he => hNew.ne (congrArg (abscissa P) he))
    · exact ih a hTail (hBefore.trans hNew) f hf

theorem insertEvent_top (P : Input n) (S : Stack n) (e : Event n) :
    (insertEvent P S e).out.stack.top = e.vertex := by
  have hSame (top : Fin n) (below : List (Fin n)) :
      (pushSame P e.upper e.vertex top below).out.stack.top = e.vertex := by
    induction below generalizing top with
    | nil => rfl
    | cons a tail ih =>
      by_cases h : earTurn P e.upper a top e.vertex
      · simpa [pushSame,h] using ih a
      · simp [pushSame,h]
  by_cases h : e.upper = S.upper
  · simpa [insertEvent,h] using hSame S.top S.below
  · simp [insertEvent,h]

theorem insertEvent_clockwise (P : Input n) (hGP : Projection.GeneralPosition P) (S : Stack n)
    (e : Event n) (hOld : S.decreasing P) (hNew : abscissa P S.top < abscissa P e.vertex) :
    (insertEvent P S e).out.stack.decreasing P ∧
      ∀ f ∈ (insertEvent P S e).out.triangles, f.clockwise P := by
  by_cases h : e.upper = S.upper
  · simpa [insertEvent,h] using pushSame_clockwise P hGP e.upper e.vertex S.top S.below hOld hNew
  · simp only [insertEvent,ite_eq_right h]
    exact ⟨by simp [Stack.decreasing,hNew],flushStack_clockwise P hGP e.vertex S.top S.below hOld hNew⟩

theorem walk_clockwise (P : Input n) (hGP : Projection.GeneralPosition P)
    (events : List (Event n)) (S : Stack n) (hStack : S.decreasing P)
    (hOrder : events.Pairwise (fun a b => abscissa P a.vertex < abscissa P b.vertex))
    (hStart : ∀ e ∈ events, abscissa P S.top < abscissa P e.vertex) :
    (walk P events S).out.stack.decreasing P ∧
      ∀ f ∈ (walk P events S).out.triangles, f.clockwise P := by
  induction events generalizing S with
  | nil => exact ⟨hStack,by simp [walk]⟩
  | cons e events ih =>
    let hit := insertEvent P S e
    have ⟨hKeep,hFaces⟩ := insertEvent_clockwise P hGP S e hStack (hStart e List.mem_cons_self)
    obtain ⟨hLeft,hTail⟩ := List.pairwise_cons.mp hOrder
    have hLater (f : Event n) (hf : f ∈ events) : abscissa P hit.out.stack.top < abscissa P f.vertex := by
      rw [insertEvent_top]
      exact hLeft f hf
    obtain ⟨hEnd,hOutput⟩ := ih hit.out.stack hKeep hTail hLater
    exact ⟨hEnd,fun f hf => (List.mem_append.mp hf).elim (hFaces f) (hOutput f)⟩

end

end ConvexLean.PolygonVisibility.MonotoneTriangulation
