import ConvexLean.PolygonMonotoneReflex

/-! The stack endpoints are the latest processed vertices on the two
chains. All stack vertices above its base come from the active chain. -/

namespace ConvexLean.PolygonVisibility.MonotoneTriangulation

noncomputable section

variable {n : ℕ}

def sideVertices (upper : Bool) (events : List (Event n)) : List (Fin n) :=
  (events.filter fun e => decide (e.upper = upper)).map Event.vertex

theorem sideVertices_append (upper : Bool) (xs ys : List (Event n)) :
    sideVertices upper (xs ++ ys) = sideVertices upper xs ++ sideVertices upper ys := by
  simp [sideVertices,List.filter_append,List.map_append]

theorem sideVertices_cons (upper : Bool) (e : Event n) (xs : List (Event n)) :
    sideVertices upper (e :: xs) =
      if e.upper = upper then e.vertex :: sideVertices upper xs else sideVertices upper xs := by
  by_cases h : e.upper = upper <;> simp [sideVertices,h]

def endPoint : Fin n → List (Fin n) → Fin n
  | start, [] => start
  | _, v :: rest => endPoint v rest

theorem endPoint_append (start : Fin n) (xs ys : List (Fin n)) :
    endPoint start (xs ++ ys) = endPoint (endPoint start xs) ys := by
  induction xs generalizing start with
  | nil => rfl
  | cons v xs ih => exact ih v

theorem endPoint_split (start : Fin n) (xs : List (Fin n)) :
    ∃ pre : List (Fin n), start :: xs = pre ++ [endPoint start xs] := by
  induction xs generalizing start with
  | nil => exact ⟨[],rfl⟩
  | cons v xs ih =>
    obtain ⟨prior,h⟩ := ih v
    exact ⟨start :: prior,congrArg (List.cons start) h⟩

def activeVertices : Fin n → List (Fin n) → List (Fin n)
  | _, [] => []
  | top, a :: rest => top :: activeVertices a rest

theorem activeVertices_pushSame_subset (P : Input n) (upper : Bool) (v top : Fin n) (below : List (Fin n)) :
    let r := (pushSame P upper v top below).out.stack
    ∀ x ∈ activeVertices r.top r.below, x ∈ v :: activeVertices top below := by
  induction below generalizing top with
  | nil => exact fun _ h => h
  | cons a xs ih =>
    by_cases h : earTurn P upper a top v
    · simp only [pushSame,ite_eq_left h,activeVertices]
      intro x hx
      have hOld := ih a x hx
      exact (List.mem_cons.mp hOld).elim (fun h => List.mem_cons.mpr (Or.inl h))
        (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    · simp [pushSame,h,activeVertices]

def latest (left : Fin n) (past : List (Event n)) (upper : Bool) : Fin n :=
  endPoint left (sideVertices upper past)

theorem latest_snoc (left : Fin n) (past : List (Event n)) (e : Event n) (upper : Bool) :
    latest left (past ++ [e]) upper =
      if e.upper = upper then e.vertex else latest left past upper := by
  unfold latest
  rw [sideVertices_append,sideVertices_cons,endPoint_append]
  by_cases h : e.upper = upper <;> simp [h,endPoint,sideVertices]

def Stack.matches (S : Stack n) (left : Fin n) (past : List (Event n)) : Prop :=
  S.top = latest left past S.upper ∧
    bottom S.top S.below = latest left past (!S.upper) ∧
    ∀ v ∈ activeVertices S.top S.below, v ∈ sideVertices S.upper past

theorem initial_matches (left : Fin n) (upper : Bool) :
    (Stack.mk left [] upper).matches left [] := by
  simp [Stack.matches,latest,sideVertices,endPoint,bottom,activeVertices]

theorem insertEvent_matches (P : Input n) (S : Stack n) (left : Fin n)
    (past : List (Event n)) (e : Event n) (hPast : S.matches left past) :
    (insertEvent P S e).out.stack.matches left (past ++ [e]) := by
  obtain ⟨hTop,hBase,hActive⟩ := hPast
  unfold Stack.matches
  rw [insertEvent_top,insertEvent_upper,latest_snoc]
  refine ⟨by simp,?_,?_⟩
  · rw [latest_snoc]
    have hNe : e.upper ≠ !e.upper := by cases e.upper <;> decide
    rw [ite_eq_right hNe]
    by_cases hSame : e.upper = S.upper
    · simp only [insertEvent,ite_eq_left hSame]
      have hPushTop := insertEvent_top P S e
      rw [insertEvent,ite_eq_left hSame] at hPushTop
      have hb := (pushSame_boundaryWeight P (fun _ _ => 0) (by simp [EdgeWeight.reverses])
        e.upper e.vertex S.top S.below).1
      rw [hPushTop] at hb
      exact hb.trans (hSame.symm ▸ hBase)
    · simp only [insertEvent,ite_eq_right hSame,bottom]
      have hSwap : Bool.not e.upper = S.upper := by
        cases he : e.upper <;> cases hS : S.upper <;> simp_all
      exact hTop.trans (congrArg (latest left past) hSwap.symm)
  · intro v hv
    rw [sideVertices_append,sideVertices_cons]
    simp only [sideVertices,List.filter_nil,List.map_nil]
    by_cases hSame : e.upper = S.upper
    · simp only [insertEvent,ite_eq_left hSame] at hv
      have hPushTop := insertEvent_top P S e
      rw [insertEvent,ite_eq_left hSame] at hPushTop
      rcases List.mem_cons.mp (activeVertices_pushSame_subset P e.upper e.vertex S.top S.below v
        (hPushTop.symm ▸ hv)) with rfl | hOld
      · exact List.mem_append.mpr (Or.inr List.mem_cons_self)
      · have hOld' := hActive v hOld
        exact List.mem_append.mpr (Or.inl (hSame.symm ▸ hOld'))
    · simp only [insertEvent,ite_eq_right hSame,activeVertices,List.mem_singleton] at hv
      subst v
      exact List.mem_append.mpr (Or.inr List.mem_cons_self)

theorem baseTurn_of_active (P : Input n) (upper : Bool) (v top : Fin n) (below : List (Fin n))
    (hOld : (Stack.mk top below upper).decreasing P)
    (h : ∀ b ∈ activeVertices top below, abscissa P (bottom top below) < abscissa P b →
      earTurn P upper (bottom top below) b v) : baseTurn P upper v top below := by
  induction below generalizing top with
  | nil => trivial
  | cons a below ih =>
    cases below with
    | nil =>
      exact h top List.mem_cons_self ((List.pairwise_cons.mp hOld).1 a List.mem_cons_self)
    | cons b below =>
      exact ih a (List.pairwise_cons.mp hOld).2 (fun z hz => h z (List.mem_cons_of_mem _ hz))

end

end ConvexLean.PolygonVisibility.MonotoneTriangulation
