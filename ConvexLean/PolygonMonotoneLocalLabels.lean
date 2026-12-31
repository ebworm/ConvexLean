import ConvexLean.PolygonLocalMeshIndices
import ConvexLean.PolygonMonotoneMerge

/-! The monotone stack triangulator works directly with original vertex
indices, even when its geometric certificate uses local indices. -/

namespace ConvexLean.PolygonVisibility.MonotoneTriangulation

open Cost (Counted)

noncomputable section

variable {k n : ℕ}

private def labelResult {α β : Type*} (f : α → β) (result : Counted α) : Counted β :=
  ⟨f result.out,result.steps⟩

private def Event.liftLabels (f : Fin k ↪ Fin n) (event : Event k) : Event n :=
  ⟨f event.vertex,event.upper⟩

private def Stack.liftLabels (f : Fin k ↪ Fin n) (stack : Stack k) : Stack n :=
  ⟨f stack.top,stack.below.map f,stack.upper⟩

private def Output.liftLabels (f : Fin k ↪ Fin n) (output : Output k) : Output n :=
  ⟨output.stack.liftLabels f,output.triangles.map (BoundaryTriangle.liftIndices f)⟩

private theorem liftTriangleLiteral (f : Fin k ↪ Fin n) (a b c : Fin k) :
    BoundaryTriangle.liftIndices f #v[a,b,c] = #v[f a,f b,f c] := by
  apply Vector.ext
  intro i hi
  change (BoundaryTriangle.liftIndices f #v[a,b,c]).get ⟨i,hi⟩ = (#v[f a,f b,f c] : BoundaryTriangle n).get ⟨i,hi⟩
  rw [BoundaryTriangle.liftIndices_get]
  interval_cases i <;> rfl

private theorem clockwiseTriangle_liftLabels (P : Input n) (f : Fin k ↪ Fin n) (a b c : Fin k) :
    (clockwiseTriangle (P.onEmbedding f) a b c).liftIndices f = clockwiseTriangle P (f a) (f b) (f c) := by
  by_cases h : orient (P.pt (f a)) (P.pt (f b)) (P.pt (f c)) < 0
  · have hLocal : orient ((P.onEmbedding f).pt a) ((P.onEmbedding f).pt b) ((P.onEmbedding f).pt c) < 0 := h
    simp only [clockwiseTriangle,ite_eq_left hLocal,ite_eq_left h]
    exact liftTriangleLiteral f a b c
  · have hLocal : ¬ orient ((P.onEmbedding f).pt a) ((P.onEmbedding f).pt b) ((P.onEmbedding f).pt c) < 0 := h
    simp only [clockwiseTriangle,ite_eq_right hLocal,ite_eq_right h]
    exact liftTriangleLiteral f b a c

private theorem pushSame_liftLabels (P : Input n) (f : Fin k ↪ Fin n) (upper : Bool) (v top : Fin k) (below : List (Fin k)) :
    labelResult (Output.liftLabels f) (pushSame (P.onEmbedding f) upper v top below) =
      pushSame P upper (f v) (f top) (below.map f) := by
  induction below generalizing top with
  | nil => rfl
  | cons a tail ih =>
    by_cases h : earTurn (P.onEmbedding f) upper a top v
    · have hLift : earTurn P upper (f a) (f top) (f v) := h
      simp only [pushSame,List.map_cons,ite_eq_left h,ite_eq_left hLift]
      rw [← ih a]
      simp only [labelResult,Output.liftLabels,List.map_cons,clockwiseTriangle_liftLabels]
    · have hLift : ¬ earTurn P upper (f a) (f top) (f v) := h
      simp only [pushSame,List.map_cons,ite_eq_right h,ite_eq_right hLift]
      rfl

private theorem flushStack_liftLabels (P : Input n) (f : Fin k ↪ Fin n) (v top : Fin k) (below : List (Fin k)) :
    labelResult (List.map (BoundaryTriangle.liftIndices f)) (flushStack (P.onEmbedding f) v top below) =
      flushStack P (f v) (f top) (below.map f) := by
  induction below generalizing top with
  | nil => rfl
  | cons a tail ih =>
    simp only [flushStack,List.map_cons]
    rw [← ih a]
    simp only [labelResult,List.map_cons,clockwiseTriangle_liftLabels]

private theorem insertEvent_liftLabels (P : Input n) (f : Fin k ↪ Fin n) (S : Stack k) (e : Event k) :
    labelResult (Output.liftLabels f) (insertEvent (P.onEmbedding f) S e) =
      insertEvent P (S.liftLabels f) (e.liftLabels f) := by
  by_cases h : e.upper = S.upper
  · have hLift : (e.liftLabels f).upper = (S.liftLabels f).upper := h
    simp only [insertEvent,ite_eq_left h,ite_eq_left hLift]
    exact pushSame_liftLabels P f e.upper e.vertex S.top S.below
  · have hLift : (e.liftLabels f).upper ≠ (S.liftLabels f).upper := h
    unfold insertEvent
    rw [ite_eq_right h,ite_eq_right hLift]
    simp only [Event.liftLabels,Stack.liftLabels]
    rw [← flushStack_liftLabels P f e.vertex S.top S.below]
    rfl

private theorem walk_liftLabels (P : Input n) (f : Fin k ↪ Fin n) (events : List (Event k)) (S : Stack k) :
    labelResult (Output.liftLabels f) (walk (P.onEmbedding f) events S) =
      walk P (events.map (Event.liftLabels f)) (S.liftLabels f) := by
  induction events generalizing S with
  | nil => rfl
  | cons e events ih =>
    let oldHead := insertEvent (P.onEmbedding f) S e
    let newHead := insertEvent P (S.liftLabels f) (e.liftLabels f)
    let oldTail := walk (P.onEmbedding f) events oldHead.out.stack
    let newTail := walk P (events.map (Event.liftLabels f)) newHead.out.stack
    have hHead : newHead = labelResult (Output.liftLabels f) oldHead := (insertEvent_liftLabels P f S e).symm
    have hTail : newTail = labelResult (Output.liftLabels f) oldTail := by
      unfold newTail
      rw [hHead]
      exact (ih oldHead.out.stack).symm
    change labelResult (Output.liftLabels f) ⟨⟨oldTail.out.stack,oldHead.out.triangles ++ oldTail.out.triangles⟩,
      oldHead.steps+oldTail.steps+8*oldHead.out.triangles.length+8⟩ =
      ⟨⟨newTail.out.stack,newHead.out.triangles ++ newTail.out.triangles⟩,
        newHead.steps+newTail.steps+8*newHead.out.triangles.length+8⟩
    rw [hTail,hHead]
    simp [labelResult,Output.liftLabels,List.map_append]

private theorem mergeEvents_liftLabels (P : Input n) (f : Fin k ↪ Fin n) (xs ys : List (Event k)) :
    labelResult (List.map (Event.liftLabels f)) (mergeEvents (P.onEmbedding f) xs ys) =
      mergeEvents P (xs.map (Event.liftLabels f)) (ys.map (Event.liftLabels f)) := by
  cases xs with
  | nil => simp [mergeEvents,labelResult]
  | cons x xs =>
    cases ys with
    | nil => simp [mergeEvents,labelResult]
    | cons y ys =>
      have hTest : eventLE (P.onEmbedding f) x y = eventLE P (x.liftLabels f) (y.liftLabels f) := rfl
      by_cases h : eventLE (P.onEmbedding f) x y = true
      · have h' : eventLE P (x.liftLabels f) (y.liftLabels f) = true := hTest.symm.trans h
        simp only [List.map_cons,mergeEvents,ite_eq_left h,ite_eq_left h']
        have hTail := mergeEvents_liftLabels P f xs (y::ys)
        simp only [List.map_cons] at hTail
        rw [← hTail]
        simp only [labelResult,List.map_cons]
      · have h' : eventLE P (x.liftLabels f) (y.liftLabels f) ≠ true := hTest ▸ h
        simp only [List.map_cons,mergeEvents,ite_eq_right h,ite_eq_right h']
        have hTail := mergeEvents_liftLabels P f (x::xs) ys
        simp only [List.map_cons] at hTail
        rw [← hTail]
        simp only [labelResult,List.map_cons]
termination_by xs.length+ys.length
decreasing_by all_goals simp_wf

private theorem mergeChains_liftLabels (P : Input n) (f : Fin k ↪ Fin n) (lower upper : List (Fin k)) :
    labelResult (List.map (Event.liftLabels f)) (mergeChains (P.onEmbedding f) lower upper) =
      mergeChains P (lower.map f) (upper.map f) := by
  have hLower : tagLower (lower.map f) = (tagLower lower).map (Event.liftLabels f) := by
    simp [tagLower,Event.liftLabels,List.map_map,Function.comp_def]
  have hUpper : tagUpper (upper.map f) = (tagUpper upper).map (Event.liftLabels f) := by
    simp [tagUpper,Event.liftLabels,List.map_map,Function.comp_def]
  unfold mergeChains
  rw [hLower,hUpper,← mergeEvents_liftLabels]
  simp [labelResult]

theorem run_liftLabels (P : Input n) (f : Fin k ↪ Fin n) (left right : Fin k) (lower upper : List (Fin k)) :
    let localRun := run (P.onEmbedding f) left right lower upper
    let globalRun := run P (f left) (f right) (lower.map f) (upper.map f)
    localRun.out.map (BoundaryTriangle.liftIndices f) = globalRun.out ∧ localRun.steps = globalRun.steps := by
  let localStream := mergeChains (P.onEmbedding f) lower upper
  let localWalk := walk (P.onEmbedding f) localStream.out ⟨left,[],false⟩
  let localClose := flushStack (P.onEmbedding f) right localWalk.out.stack.top localWalk.out.stack.below
  let globalStream := mergeChains P (lower.map f) (upper.map f)
  let globalWalk := walk P globalStream.out ⟨f left,[],false⟩
  let globalClose := flushStack P (f right) globalWalk.out.stack.top globalWalk.out.stack.below
  have hInit : (⟨left,[],false⟩ : Stack k).liftLabels f = ⟨f left,[],false⟩ := rfl
  have hStream : globalStream = labelResult (List.map (Event.liftLabels f)) localStream :=
    (mergeChains_liftLabels P f lower upper).symm
  have hWalk : globalWalk = labelResult (Output.liftLabels f) localWalk := by
    unfold globalWalk
    rw [hStream,← hInit]
    exact (walk_liftLabels P f localStream.out ⟨left,[],false⟩).symm
  have hClose : globalClose = labelResult (List.map (BoundaryTriangle.liftIndices f)) localClose := by
    unfold globalClose
    rw [hWalk]
    exact (flushStack_liftLabels P f right localWalk.out.stack.top localWalk.out.stack.below).symm
  have hFull : labelResult (List.map (BoundaryTriangle.liftIndices f)) (run (P.onEmbedding f) left right lower upper) =
      run P (f left) (f right) (lower.map f) (upper.map f) := by
    change labelResult (List.map (BoundaryTriangle.liftIndices f)) ⟨localWalk.out.triangles ++ localClose.out,
      localStream.steps+localWalk.steps+localClose.steps+8*localWalk.out.triangles.length+12⟩ =
      ⟨globalWalk.out.triangles ++ globalClose.out,
        globalStream.steps+globalWalk.steps+globalClose.steps+8*globalWalk.out.triangles.length+12⟩
    rw [hClose,hWalk,hStream]
    simp [labelResult,Output.liftLabels,List.map_append]
  exact ⟨congrArg Counted.out hFull,congrArg Counted.steps hFull⟩

end

end ConvexLean.PolygonVisibility.MonotoneTriangulation
