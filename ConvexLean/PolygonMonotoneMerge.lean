import ConvexLean.PolygonMonotoneStack

/-! A linear merge of the increasing boundary chains feeds the stack.
The common first and last vertices are passed separately. -/

namespace ConvexLean.PolygonVisibility.MonotoneTriangulation

open Cost (Counted)

noncomputable section

variable {n : ℕ}

def eventLE (P : Input n) (a b : Event n) : Bool := decide (abscissa P a.vertex ≤ abscissa P b.vertex)

def mergeEvents (P : Input n) (xs ys : List (Event n)) : Counted (List (Event n)) :=
  match xs,ys with
  | [],ys => ⟨ys,8⟩
  | xs,[] => ⟨xs,8⟩
  | x :: xs,y :: ys =>
    if eventLE P x y then
      let rest := mergeEvents P xs (y :: ys)
      ⟨x :: rest.out,rest.steps+28⟩
    else
      let rest := mergeEvents P (x :: xs) ys
      ⟨y :: rest.out,rest.steps+28⟩
termination_by xs.length+ys.length
decreasing_by all_goals simp_wf

theorem mergeEvents_out (P : Input n) (xs ys : List (Event n)) :
    (mergeEvents P xs ys).out = List.merge xs ys (eventLE P) := by
  cases xs with
  | nil => simp [mergeEvents]
  | cons x xs =>
    cases ys with
    | nil => simp [mergeEvents]
    | cons y ys =>
      rw [mergeEvents,List.cons_merge_cons]
      by_cases h : eventLE P x y = true
      · simp only [ite_eq_left h]
        rw [mergeEvents_out P xs (y :: ys)]
      · simp only [ite_eq_right h]
        rw [mergeEvents_out P (x :: xs) ys]
termination_by xs.length+ys.length
decreasing_by all_goals simp_wf

theorem mergeEvents_accounting (P : Input n) (xs ys : List (Event n)) :
    (mergeEvents P xs ys).out.Perm (xs ++ ys) ∧
      (mergeEvents P xs ys).steps ≤ 28*(xs.length+ys.length)+8 := by
  cases xs with
  | nil => simp [mergeEvents]
  | cons x xs =>
    cases ys with
    | nil => simp [mergeEvents]
    | cons y ys =>
      rw [mergeEvents]
      split
      · obtain ⟨hPerm,hSteps⟩ := mergeEvents_accounting P xs (y :: ys)
        exact ⟨hPerm.cons x,by simp only [List.length_cons,Nat.mul_add] at hSteps ⊢; omega⟩
      · obtain ⟨hPerm,hSteps⟩ := mergeEvents_accounting P (x :: xs) ys
        refine ⟨(hPerm.cons y).trans List.perm_middle.symm,?_⟩
        simp only [List.length_cons,Nat.mul_add] at hSteps ⊢
        omega
termination_by xs.length+ys.length
decreasing_by all_goals simp_wf

theorem mergeEvents_sorted (P : Input n) (xs ys : List (Event n))
    (hx : xs.Pairwise (fun a b => abscissa P a.vertex ≤ abscissa P b.vertex))
    (hy : ys.Pairwise (fun a b => abscissa P a.vertex ≤ abscissa P b.vertex)) :
    (mergeEvents P xs ys).out.Pairwise (fun a b => abscissa P a.vertex ≤ abscissa P b.vertex) := by
  rw [mergeEvents_out]
  apply (List.pairwise_merge (le := eventLE P) ?_ ?_ xs ys ?_ ?_).imp
  · simp [eventLE]
  · intro a b c h₁ h₂
    exact decide_eq_true ((of_decide_eq_true h₁).trans (of_decide_eq_true h₂))
  · intro a b
    rcases le_total (abscissa P a.vertex) (abscissa P b.vertex) with h | h <;> simp [eventLE,h]
  · simpa only [eventLE,decide_eq_true_eq] using hx
  · simpa only [eventLE,decide_eq_true_eq] using hy

def tagLower (vs : List (Fin n)) : List (Event n) := vs.map fun v => ⟨v,false⟩

def tagUpper (vs : List (Fin n)) : List (Event n) := vs.map fun v => ⟨v,true⟩

def mergeChains (P : Input n) (lower upper : List (Fin n)) : Counted (List (Event n)) :=
  let r := mergeEvents P (tagLower lower) (tagUpper upper)
  ⟨r.out,r.steps+12*(lower.length+upper.length)+8⟩

theorem mergeChains_perm (P : Input n) (lower upper : List (Fin n)) :
    (mergeChains P lower upper).out.Perm (tagLower lower ++ tagUpper upper) :=
  (mergeEvents_accounting P _ _).1

theorem mergeChains_length (P : Input n) (lower upper : List (Fin n)) :
    (mergeChains P lower upper).out.length = lower.length+upper.length := by
  have h := (mergeChains_perm P lower upper).length_eq
  simpa [tagLower,tagUpper] using h

theorem mergeChains_steps (P : Input n) (lower upper : List (Fin n)) :
    (mergeChains P lower upper).steps ≤ 40*(lower.length+upper.length)+16 := by
  have h := (mergeEvents_accounting P (tagLower lower) (tagUpper upper)).2
  simp only [tagLower,tagUpper,List.length_map] at h
  change (mergeEvents P (tagLower lower) (tagUpper upper)).steps ≤ 28*(lower.length+upper.length)+8 at h
  change (mergeEvents P (tagLower lower) (tagUpper upper)).steps+12*(lower.length+upper.length)+8 ≤ _
  omega

theorem mergeChains_strict (P : Input n) (lower upper : List (Fin n))
    (hLower : lower.Pairwise (fun a b => abscissa P a ≤ abscissa P b))
    (hUpper : upper.Pairwise (fun a b => abscissa P a ≤ abscissa P b))
    (hUnique : ((lower ++ upper).map (abscissa P)).Nodup) :
    (mergeChains P lower upper).out.Pairwise (fun a b => abscissa P a.vertex < abscissa P b.vertex) := by
  let values := fun e : Event n => abscissa P e.vertex
  have hOrder : (mergeChains P lower upper).out.Pairwise fun a b => values a ≤ values b :=
    mergeEvents_sorted P _ _ (List.pairwise_map.mpr hLower) (List.pairwise_map.mpr hUpper)
  have hPerm := (mergeChains_perm P lower upper).map values
  have hNo : ((mergeChains P lower upper).out.map values).Nodup := hPerm.nodup_iff.mpr (by
    simpa only [tagLower,tagUpper,List.map_append,List.map_map,Function.comp_def,values] using hUnique)
  have hUne := List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp hNo)
  exact ((List.pairwise_and_iff).mpr ⟨hOrder,hUne⟩).imp fun h => lt_of_le_of_ne h.1 h.2

/-- Triangulate the merged stream, then close the remaining stack toward its
common final endpoint. -/
def run (P : Input n) (left right : Fin n) (lower upper : List (Fin n)) : Counted (List (BoundaryTriangle n)) :=
  let stream := mergeChains P lower upper
  let run := walk P stream.out ⟨left,[],false⟩
  let close := flushStack P right run.out.stack.top run.out.stack.below
  ⟨run.out.triangles ++ close.out,stream.steps+run.steps+close.steps+8*run.out.triangles.length+12⟩

theorem run_count_and_steps (P : Input n) (left right : Fin n) (lower upper : List (Fin n)) :
    (run P left right lower upper).out.length = lower.length+upper.length ∧
      (run P left right lower upper).steps ≤ 132*(lower.length+upper.length)+36 := by
  let stream := mergeChains P lower upper
  let r := walk P stream.out ⟨left,[],false⟩
  let close := flushStack P right r.out.stack.top r.out.stack.below
  have hLen := mergeChains_length P lower upper
  have hMerge := mergeChains_steps P lower upper
  obtain ⟨hRun,hCost⟩ := walk_accounting P stream.out ⟨left,[],false⟩
  obtain ⟨hClose,hFinish⟩ := flushStack_accounting P right r.out.stack.top r.out.stack.below
  change (r.out.triangles ++ close.out).length = _ ∧
    stream.steps+r.steps+close.steps+8*r.out.triangles.length+12 ≤ _
  change stream.out.length = _ at hLen
  change stream.steps ≤ _ at hMerge
  simp only [List.length_nil,zero_add] at hRun
  change r.out.stack.below.length+r.out.triangles.length = stream.out.length at hRun
  change r.steps ≤ 48*r.out.triangles.length+36*stream.out.length+4 at hCost
  change close.out.length = _ at hClose
  change close.steps = _ at hFinish
  rw [List.length_append,hClose]
  exact ⟨by omega,by omega⟩

theorem mergeChains_vertices_perm (P : Input n) (lower upper : List (Fin n)) :
    ((mergeChains P lower upper).out.map Event.vertex).Perm (lower ++ upper) := by
  simpa [tagLower,tagUpper,List.map_map,Function.comp_def] using
    (mergeChains_perm P lower upper).map Event.vertex

theorem walk_top_mem (P : Input n) (events : List (Event n)) (S : Stack n) :
    (walk P events S).out.stack.top ∈ S.top :: events.map Event.vertex := by
  induction events generalizing S with
  | nil => exact List.mem_cons_self
  | cons e events ih =>
    have hm := ih (insertEvent P S e).out.stack
    rw [insertEvent_top] at hm
    exact List.mem_cons_of_mem _ hm

theorem run_clockwise (P : Input n) (hGP : Projection.GeneralPosition P)
    (left right : Fin n) (lower upper : List (Fin n))
    (hLower : lower.Pairwise (fun a b => abscissa P a ≤ abscissa P b))
    (hUpper : upper.Pairwise (fun a b => abscissa P a ≤ abscissa P b))
    (hUnique : ((lower ++ upper).map (abscissa P)).Nodup)
    (hStart : ∀ v ∈ lower ++ upper, abscissa P left < abscissa P v)
    (hEnd : ∀ v ∈ left :: (lower ++ upper), abscissa P v < abscissa P right) :
    ∀ t ∈ (run P left right lower upper).out, t.clockwise P := by
  let events := (mergeChains P lower upper).out
  let init : Stack n := ⟨left,[],false⟩
  let r := (walk P events init).out
  have hPerm := mergeChains_vertices_perm P lower upper
  have hFirst (e : Event n) (he : e ∈ events) : abscissa P init.top < abscissa P e.vertex :=
    hStart e.vertex (hPerm.mem_iff.mp (List.mem_map.mpr ⟨e,he,rfl⟩))
  have hSorted := mergeChains_strict P lower upper hLower hUpper hUnique
  obtain ⟨hFinal,hFaces⟩ := walk_clockwise P hGP events init (by simp [Stack.decreasing,init]) hSorted hFirst
  have hLast : abscissa P r.stack.top < abscissa P right := by
    apply hEnd
    rcases List.mem_cons.mp (walk_top_mem P events init) with h | h
    · exact List.mem_cons.mpr (Or.inl h)
    · exact List.mem_cons_of_mem _ (hPerm.mem_iff.mp h)
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact hFaces t h
  · exact flushStack_clockwise P hGP right r.stack.top r.stack.below hFinal hLast t h

end

end ConvexLean.PolygonVisibility.MonotoneTriangulation
