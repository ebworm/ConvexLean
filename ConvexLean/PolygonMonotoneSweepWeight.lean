import ConvexLean.PolygonMonotoneMerge
import ConvexLean.PolygonMonotoneStackHistory

/-! Chain separation makes every flush face the sweep. The weight of the
emitted triangles is the directed weight of the two input chains. -/

namespace ConvexLean.PolygonVisibility.MonotoneTriangulation

noncomputable section

variable {n : ℕ}

def onChain (lower upper : List (Fin n)) (side : Bool) : List (Fin n) :=
  if side then upper else lower

def chainSeparated (P : Input n) (left right : Fin n) (lower upper : List (Fin n)) : Prop :=
  ∀ (side : Bool) (a b : Fin n) (prior after : List (Fin n)),
    (left :: onChain lower upper side) ++ [right] = prior ++ a :: b :: after →
    ∀ v ∈ onChain lower upper (!side), abscissa P a < abscissa P v →
      abscissa P v < abscissa P b → earTurn P (!side) a v b

private theorem activeVertices_subset (top : Fin n) (below : List (Fin n)) :
    ∀ v ∈ activeVertices top below, v ∈ top :: below := by
  induction below generalizing top with
  | nil => simp [activeVertices]
  | cons a xs ih =>
    intro v hv
    change v ∈ top :: activeVertices a xs at hv
    exact (List.mem_cons.mp hv).elim (fun h => List.mem_cons.mpr (Or.inl h))
      (fun h => List.mem_cons_of_mem _ (ih a v h))

private theorem active_before (P : Input n) (S : Stack n) (hStack : S.decreasing P)
    {v : Fin n} (hv : abscissa P S.top < abscissa P v)
    {w : Fin n} (hw : w ∈ activeVertices S.top S.below) : abscissa P w < abscissa P v :=
  (List.mem_cons.mp (activeVertices_subset S.top S.below w hw)).elim
    (fun h => h.symm ▸ hv) (fun h => ((List.pairwise_cons.mp hStack).1 w h).trans hv)

private theorem event_chain_edge (left right : Fin n) (lower upper : List (Fin n))
    (past rest : List (Event n)) (e : Event n)
    (hChain : ∀ side, sideVertices side (past ++ e :: rest) = onChain lower upper side) :
    ∃ pre after, (left :: onChain lower upper e.upper) ++ [right] =
      pre ++ latest left past e.upper :: e.vertex :: after := by
  obtain ⟨pre,hSplit⟩ := endPoint_split left (sideVertices e.upper past)
  refine ⟨pre,sideVertices e.upper rest ++ [right],?_⟩
  rw [← hChain e.upper,sideVertices_append,sideVertices_cons,ite_eq_left rfl]
  unfold latest
  rw [← List.cons_append, hSplit]
  simp [List.append_assoc]

private theorem separated_event_flush (P : Input n) (left right : Fin n) (lower upper : List (Fin n))
    (hSep : chainSeparated P left right lower upper) (past rest : List (Event n))
    (S : Stack n) (hPast : S.matches left past)
    (hStack : S.decreasing P) (hReflex : reflexChain P S.upper S.top S.below)
    (e : Event n) (hNew : abscissa P S.top < abscissa P e.vertex)
    (hChain : ∀ side, sideVertices side (past ++ e :: rest) = onChain lower upper side)
    (hSwitch : e.upper ≠ S.upper) : flushTurns P S.upper e.vertex S.top S.below := by
  apply flushTurns_of_baseTurn P S.upper e.vertex S.top S.below hStack hNew hReflex
  apply baseTurn_of_active P S.upper e.vertex S.top S.below hStack
  intro v hv hBefore
  have hSwap : Bool.not e.upper = S.upper := by
    cases he : e.upper <;> cases hS : S.upper <;> simp_all
  have hOther : Bool.not S.upper = e.upper := by
    cases he : e.upper <;> cases hS : S.upper <;> simp_all
  have hBase : bottom S.top S.below = latest left past e.upper := by
    rw [hPast.2.1,hOther]
  have hTags : v ∈ onChain lower upper (!e.upper) := by
    rw [hSwap,← hChain S.upper,sideVertices_append]
    exact List.mem_append_left _ (hPast.2.2 v hv)
  obtain ⟨pre,after,hEdge⟩ := event_chain_edge left right lower upper past rest e hChain
  have hTurn := hSep e.upper (latest left past e.upper) e.vertex pre after hEdge v hTags
    (hBase ▸ hBefore) (active_before P S hStack hNew hv)
  rw [hSwap,← hBase] at hTurn
  exact hTurn

private theorem terminal_chain_edge (left right : Fin n) (lower upper : List (Fin n))
    (past : List (Event n)) (side : Bool)
    (hChain : ∀ side, sideVertices side past = onChain lower upper side) :
    ∃ pre, (left :: onChain lower upper side) ++ [right] = pre ++ [latest left past side,right] := by
  obtain ⟨pre,hSplit⟩ := endPoint_split left (sideVertices side past)
  refine ⟨pre,?_⟩
  rw [← hChain side,hSplit]
  simp [List.append_assoc,latest]

theorem separated_terminal_flush (P : Input n) (left right : Fin n) (lower upper : List (Fin n))
    (hSep : chainSeparated P left right lower upper) (past : List (Event n))
    (S : Stack n) (hPast : S.matches left past)
    (hStack : S.decreasing P) (hReflex : reflexChain P S.upper S.top S.below)
    (hNew : abscissa P S.top < abscissa P right)
    (hChain : ∀ side, sideVertices side past = onChain lower upper side) :
    flushTurns P S.upper right S.top S.below := by
  apply flushTurns_of_baseTurn P S.upper right S.top S.below hStack hNew hReflex
  apply baseTurn_of_active P S.upper right S.top S.below hStack
  intro v hv hBefore
  have hOther : Bool.not (Bool.not S.upper) = S.upper := by cases S.upper <;> rfl
  obtain ⟨pre,hEdge⟩ := terminal_chain_edge left right lower upper past (!S.upper) hChain
  have hTags : v ∈ onChain lower upper (!(!S.upper)) := by
    rw [hOther,← hChain S.upper]
    exact hPast.2.2 v hv
  have hTurn := hSep (!S.upper) (latest left past (!S.upper)) right pre [] hEdge v hTags
    (hPast.2.1 ▸ hBefore) (active_before P S hStack hNew hv)
  rw [hOther,← hPast.2.1] at hTurn
  exact hTurn

def pathWeight (w : EdgeWeight n) : Fin n → List (Fin n) → ℤ
  | _, [] => 0
  | a, b :: tail => w a b+pathWeight w b tail

theorem pathWeight_append (w : EdgeWeight n) (start : Fin n) (xs ys : List (Fin n)) :
    pathWeight w start (xs ++ ys) =
      pathWeight w start xs+pathWeight w (endPoint start xs) ys := by
  induction xs generalizing start with
  | nil => simp [pathWeight,endPoint]
  | cons a xs ih =>
    simp only [List.cons_append,pathWeight,endPoint,ih]
    omega

def sweptWeight (w : EdgeWeight n) (left : Fin n) (past : List (Event n)) : ℤ :=
  pathWeight w left (sideVertices true past) - pathWeight w left (sideVertices false past) +
    w (latest left past true) (latest left past false)

private theorem sweptWeight_snoc (w : EdgeWeight n) (hw : w.reverses)
    (left : Fin n) (past : List (Event n)) (S : Stack n) (hPast : S.matches left past) (e : Event n) :
    sweptWeight w left (past ++ [e]) =
      sweptWeight w left past + S.eventDelta w e.vertex := by
  unfold sweptWeight Stack.eventDelta
  have hSingleton (side : Bool) : sideVertices side [e] = if e.upper = side then [e.vertex] else [] := by
    rw [sideVertices_cons]
    rfl
  simp only [sideVertices_append,pathWeight_append,latest_snoc,hSingleton]
  have hTop := hPast.1
  have hBase := hPast.2.1
  rw [hBase,hTop]
  have hCross := hw (latest left past true) (latest left past false)
  have hLow := hw (latest left past false) e.vertex
  have hHigh := hw (latest left past true) e.vertex
  cases hS : S.upper <;> cases hE : e.upper <;>
    simp [latest] at hCross hLow hHigh <;>
    simp [hE,hS,directedWeight,pathWeight,latest] <;>
    omega

theorem walk_boundaryWeight (P : Input n) (hGP : Projection.GeneralPosition P)
    (w : EdgeWeight n) (hw : w.reverses)
    (left right : Fin n) (lower upper : List (Fin n))
    (hSep : chainSeparated P left right lower upper)
    (events past : List (Event n)) (S : Stack n) (hPast : S.matches left past)
    (hStack : S.decreasing P) (hReflex : reflexChain P S.upper S.top S.below)
    (hOrder : events.Pairwise (fun a b => abscissa P a.vertex < abscissa P b.vertex))
    (hStart : ∀ e ∈ events, abscissa P S.top < abscissa P e.vertex)
    (hChain : ∀ side, sideVertices side (past ++ events) = onChain lower upper side) :
    let r := (walk P events S).out
    r.stack.matches left (past ++ events) ∧ r.stack.decreasing P ∧
      reflexChain P r.stack.upper r.stack.top r.stack.below ∧
      r.stack.boundaryWeight w+trianglesWeight w r.triangles =
        S.boundaryWeight w+sweptWeight w left (past ++ events)-sweptWeight w left past := by
  induction events generalizing past S with
  | nil =>
    refine ⟨by simpa [walk] using hPast,hStack,hReflex,?_⟩
    simp [walk,trianglesWeight]
  | cons e events ih =>
    let hit := (insertEvent P S e).out
    let visited := past ++ [e]
    have hEq : visited ++ events = past ++ e :: events := by simp [visited,List.append_assoc]
    have hNew : abscissa P S.top < abscissa P e.vertex := hStart e List.mem_cons_self
    have hMatches : hit.stack.matches left visited := insertEvent_matches P S left past e hPast
    have hNextDown : hit.stack.decreasing P := (insertEvent_clockwise P hGP S e hStack hNew).1
    have hNextReflex : reflexChain P hit.stack.upper hit.stack.top hit.stack.below := insertEvent_reflex P S e hReflex
    obtain ⟨hEarlier,hOrder'⟩ := List.pairwise_cons.mp hOrder
    have hLater (f : Event n) (hf : f ∈ events) : abscissa P hit.stack.top < abscissa P f.vertex := by
      change abscissa P (insertEvent P S e).out.stack.top < _
      rw [insertEvent_top]
      exact hEarlier f hf
    have hChain' (side : Bool) : sideVertices side (visited ++ events) = onChain lower upper side := by
      rw [hEq]
      exact hChain side
    obtain ⟨hFuture,hEndDown,hEndReflex,hFutureWeight⟩ :=
      ih visited hit.stack hMatches hNextDown hNextReflex hOrder' hLater hChain'
    have hStepWeight := insertEvent_boundaryWeight P w hw S e
      (separated_event_flush P left right lower upper hSep past events S hPast hStack hReflex e hNew hChain)
    have hDelta := sweptWeight_snoc w hw left past S hPast e
    refine ⟨hEq ▸ hFuture,hEndDown,hEndReflex,?_⟩
    change ((walk P events hit.stack).out.stack).boundaryWeight w +
        trianglesWeight w (hit.triangles ++ (walk P events hit.stack).out.triangles) = _
    rw [trianglesWeight_append]
    change hit.stack.boundaryWeight w+trianglesWeight w hit.triangles = _ at hStepWeight
    rw [hEq] at hFutureWeight
    change sweptWeight w left visited = _ at hDelta
    omega

private theorem mergeEvents_sideVertices (P : Input n) (xs ys : List (Event n))
    (hx : ∀ e ∈ xs, e.upper = false) (hy : ∀ e ∈ ys, e.upper = true) :
    sideVertices false (mergeEvents P xs ys).out = xs.map Event.vertex ∧
      sideVertices true (mergeEvents P xs ys).out = ys.map Event.vertex := by
  have hSame (s t : Bool) (l : List (Event n)) (h : ∀ e ∈ l, e.upper = t) :
      sideVertices s l = if t = s then l.map Event.vertex else [] := by
    induction l with
    | nil => split <;> rfl
    | cons e l ih =>
      have hh := h e List.mem_cons_self
      have ht := ih (fun e he => h e (List.mem_cons_of_mem _ he))
      rw [sideVertices_cons,hh,ht]
      split <;> rfl
  cases xs with
  | nil =>
    simp only [mergeEvents,List.map_nil]
    rw [hSame false true ys hy,hSame true true ys hy]
    simp
  | cons x xs =>
    cases ys with
    | nil =>
      simp only [mergeEvents,List.map_nil]
      rw [hSame false false (x :: xs) hx,hSame true false (x :: xs) hx]
      simp
    | cons y ys =>
      have hX := hx x List.mem_cons_self
      have hY := hy y List.mem_cons_self
      rw [mergeEvents]
      split
      · obtain ⟨hLo,hHi⟩ := mergeEvents_sideVertices P xs (y :: ys)
          (fun e he => hx e (List.mem_cons_of_mem _ he)) hy
        simp [sideVertices_cons,hX,hLo,hHi]
      · obtain ⟨hLo,hHi⟩ := mergeEvents_sideVertices P (x :: xs) ys hx
          (fun e he => hy e (List.mem_cons_of_mem _ he))
        simp [sideVertices_cons,hY,hLo,hHi]
termination_by xs.length+ys.length
decreasing_by all_goals subst_vars; simp_wf

theorem mergeChains_sideVertices (P : Input n) (lower upper : List (Fin n)) (side : Bool) :
    sideVertices side (mergeChains P lower upper).out = onChain lower upper side := by
  have hx (e : Event n) (h : e ∈ tagLower lower) : e.upper = false := by
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
    rfl
  have hy (e : Event n) (h : e ∈ tagUpper upper) : e.upper = true := by
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
    rfl
  obtain ⟨hLo,hHi⟩ := mergeEvents_sideVertices P (tagLower lower) (tagUpper upper) hx hy
  cases side
  · exact hLo.trans (by simp [tagLower,List.map_map,Function.comp_def,onChain])
  · exact hHi.trans (by simp [tagUpper,List.map_map,Function.comp_def,onChain])

private theorem terminal_weight (w : EdgeWeight n) (hw : w.reverses)
    (left right : Fin n) (past : List (Event n)) (S : Stack n) (hPast : S.matches left past) :
    sweptWeight w left past+S.eventDelta w right =
      pathWeight w left (sideVertices true past ++ [right]) -
        pathWeight w left (sideVertices false past ++ [right]) := by
  unfold sweptWeight Stack.eventDelta
  rw [pathWeight_append,pathWeight_append]
  have hTop := hPast.1
  have hBase := hPast.2.1
  rw [hBase,hTop]
  have hCross := hw (latest left past true) (latest left past false)
  have hLow := hw (latest left past false) right
  have hHigh := hw (latest left past true) right
  cases hS : S.upper <;>
    simp [latest] at hCross hLow hHigh <;>
    simp [hS,directedWeight,pathWeight,latest] <;> omega

theorem run_boundary_weight (P : Input n) (hGP : Projection.GeneralPosition P)
    (w : EdgeWeight n) (hw : w.reverses) (left right : Fin n) (lower upper : List (Fin n))
    (hSep : chainSeparated P left right lower upper)
    (hLower : lower.Pairwise (fun a b => abscissa P a ≤ abscissa P b))
    (hUpper : upper.Pairwise (fun a b => abscissa P a ≤ abscissa P b))
    (hUnique : ((lower ++ upper).map (abscissa P)).Nodup)
    (hStart : ∀ v ∈ lower ++ upper, abscissa P left < abscissa P v)
    (hEnd : ∀ v ∈ left :: (lower ++ upper), abscissa P v < abscissa P right) :
    trianglesWeight w (run P left right lower upper).out =
      pathWeight w left (upper ++ [right]) - pathWeight w left (lower ++ [right]) := by
  let stream := (mergeChains P lower upper).out
  let init : Stack n := ⟨left,[],false⟩
  let middle := (walk P stream init).out
  have hStream (side : Bool) : sideVertices side stream = onChain lower upper side :=
    mergeChains_sideVertices P lower upper side
  have hInput (e : Event n) (he : e ∈ stream) : e.vertex ∈ lower ++ upper := by
    have hp := (mergeChains_perm P lower upper).mem_iff.mp he
    rcases List.mem_append.mp hp with he' | he'
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he'
      exact List.mem_append_left _ hv
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he'
      exact List.mem_append_right _ hv
  have hOrder := mergeChains_strict P lower upper hLower hUpper hUnique
  have hBefore (e : Event n) (he : e ∈ stream) : abscissa P init.top < abscissa P e.vertex :=
    hStart e.vertex (hInput e he)
  obtain ⟨hMatch,hStack,hReflex,hWalk⟩ := walk_boundaryWeight P hGP w hw left right lower upper hSep
    stream [] init (initial_matches left false) (by simp [Stack.decreasing,init]) trivial hOrder hBefore hStream
  have hMatch' : middle.stack.matches left stream := hMatch
  have hLast (side : Bool) : latest left stream side ∈ left :: (lower ++ upper) := by
    obtain ⟨pre,hSplit⟩ := endPoint_split left (sideVertices side stream)
    have hh : latest left stream side ∈ left :: sideVertices side stream := by
      rw [hSplit]
      exact List.mem_append_right _ List.mem_cons_self
    rw [hStream side] at hh
    cases side
    · exact (List.mem_cons.mp hh).elim (fun he => List.mem_cons.mpr (Or.inl he))
        (fun he => List.mem_cons_of_mem _ (List.mem_append_left _ he))
    · exact (List.mem_cons.mp hh).elim (fun he => List.mem_cons.mpr (Or.inl he))
        (fun he => List.mem_cons_of_mem _ (List.mem_append_right _ he))
  have hTop : abscissa P middle.stack.top < abscissa P right := hMatch'.1.symm ▸ hEnd _ (hLast middle.stack.upper)
  have hFlush := separated_terminal_flush P left right lower upper hSep stream middle.stack hMatch'
    hStack hReflex hTop hStream
  have hClose := flushStack_boundaryWeight P w hw middle.stack.upper right middle.stack.top middle.stack.below hFlush
  have hTerm := terminal_weight w hw left right stream middle.stack hMatch'
  have hLL : w left left = 0 := by have h := hw left left; omega
  have hInitial : init.boundaryWeight w = 0 := by simp [init,Stack.boundaryWeight,directedWeight,chainWeight,bottom,hLL]
  have hZero : sweptWeight w left [] = 0 := by simp [sweptWeight,sideVertices,pathWeight,latest,endPoint,hLL]
  simp only [List.nil_append,hInitial,hZero,zero_add,sub_zero] at hWalk
  change middle.stack.boundaryWeight w+trianglesWeight w middle.triangles = sweptWeight w left stream at hWalk
  rw [hStream true,hStream false] at hTerm
  simp only [onChain,ite_true,ite_false,Bool.false_eq_true] at hTerm
  change trianglesWeight w (middle.triangles ++ (flushStack P right middle.stack.top middle.stack.below).out) = _
  rw [trianglesWeight_append,hClose,← hTerm,← hWalk]
  unfold Stack.boundaryWeight Stack.eventDelta
  cases hSide : middle.stack.upper <;> simp [directedWeight,hSide] <;> omega

end

end ConvexLean.PolygonVisibility.MonotoneTriangulation
