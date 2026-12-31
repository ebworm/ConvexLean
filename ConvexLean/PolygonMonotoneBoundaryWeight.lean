import ConvexLean.PolygonMonotoneStack

/-! Every stack update preserves the directed boundary weight, accounting
for the triangles emitted at that update. This applies to vertical winding
weights by reversal of an edge. -/

namespace ConvexLean.PolygonVisibility.MonotoneTriangulation

noncomputable section

variable {n : ℕ}

abbrev EdgeWeight (n : ℕ) := Fin n → Fin n → ℤ

def EdgeWeight.reverses (w : EdgeWeight n) : Prop := ∀ a b, w b a = -w a b

def triangleWeight (w : EdgeWeight n) (t : BoundaryTriangle n) : ℤ :=
  w (t.get 0) (t.get 1)+w (t.get 1) (t.get 2)+w (t.get 2) (t.get 0)

def trianglesWeight (w : EdgeWeight n) (ts : List (BoundaryTriangle n)) : ℤ :=
  (ts.map (triangleWeight w)).sum

theorem trianglesWeight_append (w : EdgeWeight n) (a b : List (BoundaryTriangle n)) :
    trianglesWeight w (a ++ b) = trianglesWeight w a+trianglesWeight w b := by
  simp [trianglesWeight]

def directedWeight (upper : Bool) (value : ℤ) : ℤ := if upper then value else -value

theorem directedWeight_add (upper : Bool) (a b : ℤ) :
    directedWeight upper (a+b) = directedWeight upper a+directedWeight upper b := by
  cases upper <;> simp [directedWeight,add_comm]

def chainWeight (w : EdgeWeight n) : Fin n → List (Fin n) → ℤ
  | _, [] => 0
  | top, a :: rest => chainWeight w a rest+w a top

def bottom : Fin n → List (Fin n) → Fin n
  | top, [] => top
  | _, a :: rest => bottom a rest

def Stack.boundaryWeight (w : EdgeWeight n) (S : Stack n) : ℤ :=
  directedWeight S.upper (chainWeight w S.top S.below+w S.top (bottom S.top S.below))

theorem clockwiseTriangle_weight_of_turn (P : Input n) (w : EdgeWeight n) (hw : w.reverses)
    {upper : Bool} {a b c : Fin n} (h : earTurn P upper a b c) :
    triangleWeight w (clockwiseTriangle P a b c) = directedWeight upper (w a b+w b c+w c a) := by
  cases upper
  · have hPos : 0 < orient (P.pt a) (P.pt b) (P.pt c) := by simpa [earTurn] using h
    rw [clockwiseTriangle,ite_eq_right hPos.not_gt]
    change w b a+w a c+w c b = -(w a b+w b c+w c a)
    rw [hw a b,hw c a,hw b c]
    omega
  · have hNeg : orient (P.pt a) (P.pt b) (P.pt c) < 0 := by simpa [earTurn] using h
    rw [clockwiseTriangle,ite_eq_left hNeg]
    rfl

theorem pushSame_boundaryWeight (P : Input n) (w : EdgeWeight n) (hw : w.reverses)
    (upper : Bool) (v top : Fin n) (below : List (Fin n)) :
    let r := (pushSame P upper v top below).out
    bottom r.stack.top r.stack.below = bottom top below ∧
      r.stack.boundaryWeight w+trianglesWeight w r.triangles =
        directedWeight upper (chainWeight w top below+w top v+w v (bottom top below)) := by
  induction below generalizing top with
  | nil => simp [pushSame,Stack.boundaryWeight,trianglesWeight,chainWeight,bottom]
  | cons a tail ih =>
    by_cases h : earTurn P upper a top v
    · let r := (pushSame P upper v a tail).out
      obtain ⟨hBottom,hBalance⟩ := ih a
      have hFace := clockwiseTriangle_weight_of_turn P w hw h
      simp only [pushSame,ite_eq_left h]
      refine ⟨hBottom,?_⟩
      change r.stack.boundaryWeight w + (triangleWeight w (clockwiseTriangle P a top v) +
        trianglesWeight w r.triangles) =
        directedWeight upper (chainWeight w a tail+w a top+w top v+w v (bottom a tail))
      calc
        _ = (r.stack.boundaryWeight w+trianglesWeight w r.triangles) +
            triangleWeight w (clockwiseTriangle P a top v) := by omega
        _ = directedWeight upper (chainWeight w a tail+w a v+w v (bottom a tail)) +
            directedWeight upper (w a top+w top v+w v a) := by rw [hBalance,hFace]
        _ = _ := by
          rw [← directedWeight_add]
          congr 1
          rw [hw a v]
          omega
    · simp [pushSame,h,Stack.boundaryWeight,trianglesWeight,chainWeight,bottom]

/-- A flush has the right winding sign when all stack edges face the new
vertex toward the interior of the active chain. -/
def flushTurns (P : Input n) (upper : Bool) (v : Fin n) : Fin n → List (Fin n) → Prop
  | _, [] => True
  | top, a :: below => earTurn P upper a top v ∧ flushTurns P upper v a below

theorem flushStack_boundaryWeight (P : Input n) (w : EdgeWeight n) (hw : w.reverses)
    (upper : Bool) (v top : Fin n) (below : List (Fin n)) (h : flushTurns P upper v top below) :
    trianglesWeight w (flushStack P v top below).out =
      directedWeight upper (chainWeight w top below+w top v+w v (bottom top below)) := by
  induction below generalizing top with
  | nil =>
    change 0 = directedWeight upper (0+w top v+w v top)
    rw [hw top v]
    simp [directedWeight]
  | cons a tail ih =>
    obtain ⟨hTurn,hTail⟩ := h
    have hFace := clockwiseTriangle_weight_of_turn P w hw hTurn
    have hRest := ih a hTail
    change triangleWeight w (clockwiseTriangle P a top v)+trianglesWeight w (flushStack P v a tail).out =
      directedWeight upper (chainWeight w a tail+w a top+w top v+w v (bottom a tail))
    rw [hFace,hRest,← directedWeight_add]
    congr 1
    rw [hw a v]
    omega

def Stack.eventDelta (w : EdgeWeight n) (S : Stack n) (v : Fin n) : ℤ :=
  directedWeight S.upper (w S.top v+w v (bottom S.top S.below)-w S.top (bottom S.top S.below))

theorem insertEvent_boundaryWeight (P : Input n) (w : EdgeWeight n) (hw : w.reverses)
    (S : Stack n) (e : Event n)
    (hFlush : e.upper ≠ S.upper → flushTurns P S.upper e.vertex S.top S.below) :
    let r := (insertEvent P S e).out
    r.stack.boundaryWeight w+trianglesWeight w r.triangles =
      S.boundaryWeight w+S.eventDelta w e.vertex := by
  by_cases h : e.upper = S.upper
  · rw [insertEvent,ite_eq_left h,h]
    dsimp only
    rw [(pushSame_boundaryWeight P w hw S.upper e.vertex S.top S.below).2]
    unfold Stack.boundaryWeight Stack.eventDelta
    rw [← directedWeight_add]
    congr 1
    omega
  · simp only [insertEvent,ite_eq_right h]
    change directedWeight e.upper (0+w S.top e.vertex+w e.vertex S.top) +
      trianglesWeight w (flushStack P e.vertex S.top S.below).out =
      S.boundaryWeight w+S.eventDelta w e.vertex
    rw [hw S.top e.vertex,zero_add,add_neg_cancel]
    have hZero : directedWeight e.upper 0 = 0 := by simp [directedWeight]
    rw [hZero,zero_add,flushStack_boundaryWeight P w hw S.upper e.vertex S.top S.below (hFlush h)]
    unfold Stack.boundaryWeight Stack.eventDelta
    rw [← directedWeight_add]
    congr 1
    omega

end

end ConvexLean.PolygonVisibility.MonotoneTriangulation
