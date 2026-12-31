import ConvexLean.PolygonShortestExistence

/-! Distinct simple visible walks contain a fork with disjoint interiors. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open PathRepresentation (Walk)
open scoped List

variable {n : ℕ} {P : Input n} {R : Set Point}

structure VertexWalkFork (P : Input n) (R : Set Point) where
  start : Fin n
  finish : Fin n
  different : start ≠ finish
  first : List (Fin n)
  second : List (Fin n)
  first_walk : VertexWalk P R start finish (first ++ [finish])
  second_walk : VertexWalk P R start finish (second ++ [finish])
  first_nodup : (start :: first ++ [finish]).Nodup
  second_nodup : (start :: second ++ [finish]).Nodup
  different_first : (first ++ [finish]).head? ≠ (second ++ [finish]).head?
  disjoint : ∀ v ∈ first, v ∉ second

private theorem walk_cons_iff {a b c : Fin n} {path : List (Fin n)} :
    VertexWalk P R a c (b :: path) ↔ Sees R (P.pt a) (P.pt b) ∧ VertexWalk P R b c path := by
  constructor
  · intro h
    cases h with
    | cons edge rest => exact ⟨edge,rest⟩
  · rintro ⟨edge,rest⟩
    exact .cons edge rest

private theorem walk_last {a b : Fin n} {path : List (Fin n)} (h : VertexWalk P R a b path) :
    (a :: path).getLast? = some b := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simpa only [List.getLast?_cons_cons] using ih

private theorem walk_nonempty_mem_end {a b : Fin n} {head : Fin n} {tail : List (Fin n)}
    (h : VertexWalk P R a b (head :: tail)) : b ∈ head :: tail := by
  apply List.mem_of_getLast?
  simpa only [List.getLast?_cons_cons] using walk_last h

private theorem simple_closed_walk_nil {a : Fin n} {path : List (Fin n)}
    (h : VertexWalk P R a a path) (hNo : (a :: path).Nodup) : path = [] := by
  cases path with
  | nil => rfl
  | cons head tail => exact ((List.nodup_cons.mp hNo).1 (walk_nonempty_mem_end h)).elim

private theorem walk_prefix_to_vertex {a b z : Fin n} {path pre post : List (Fin n)}
    (hWalk : VertexWalk P R a b path) (hSimple : (a :: path).Nodup)
    (he : path = pre ++ z :: post) :
    VertexWalk P R a z (pre ++ [z]) ∧ (a :: pre ++ [z]).Nodup ∧
      (pre ++ [z]).head? = path.head? := by
  have hSplit : path = (pre ++ [z]) ++ post := by simpa only [List.append_assoc,List.singleton_append] using he
  have hPath := hWalk
  rw [hSplit] at hPath
  obtain ⟨mid,hFirst,_⟩ := Walk.append_iff.mp hPath
  have hLast := walk_last hFirst
  have hEndpoint : z = mid := by
    rw [← List.cons_append,List.getLast?_append] at hLast
    simpa using hLast
  subst mid
  have hNo := hSimple
  rw [hSplit, ← List.cons_append] at hNo
  refine ⟨hFirst,hNo.of_append_left,?_⟩
  rw [hSplit]
  cases pre <;> rfl

private theorem first_common_vertex (xs ys : List (Fin n)) (hCommon : ∃ v ∈ xs, v ∈ ys) :
    ∃ pre v post, xs = pre ++ v :: post ∧ v ∈ ys ∧ ∀ a ∈ pre, a ∉ ys := by
  induction xs with
  | nil => simp at hCommon
  | cons u xs ih =>
    by_cases hu : u ∈ ys
    · exact ⟨[],u,xs,rfl,hu,by simp⟩
    have hTail : ∃ v ∈ xs, v ∈ ys := by
      obtain ⟨v,hv,hV⟩ := hCommon
      rcases List.mem_cons.mp hv with rfl | hv
      · exact (hu hV).elim
      · exact ⟨v,hv,hV⟩
    obtain ⟨pre,v,post,he,hV,hAvoid⟩ := ih hTail
    refine ⟨u::pre,v,post,congrArg (List.cons u) he,hV,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hu
    · exact hAvoid a ha

private theorem fork_from_distinct_first {a b : Fin n} {x y : Fin n} {xs ys : List (Fin n)}
    (hX : VertexWalk P R a b (x :: xs)) (hY : VertexWalk P R a b (y :: ys))
    (hNoX : (a :: x :: xs).Nodup) (hNoY : (a :: y :: ys).Nodup)
    (hNe : x ≠ y) :
    ∃ fork : VertexWalkFork P R, (fork.start :: fork.first ++ [fork.finish]) <:+: a :: x :: xs ∧
      (fork.start :: fork.second ++ [fork.finish]) <:+: a :: y :: ys := by
  have hCommon : ∃ v ∈ x :: xs, v ∈ y :: ys := ⟨b,walk_nonempty_mem_end hX,walk_nonempty_mem_end hY⟩
  obtain ⟨left,v,tailX,heX,hV,hAvoid⟩ := first_common_vertex (x::xs) (y::ys) hCommon
  obtain ⟨right,tailY,heY⟩ := List.mem_iff_append.mp hV
  obtain ⟨hLeft,hLeftNo,hLeftHead⟩ := walk_prefix_to_vertex hX hNoX heX
  obtain ⟨hRight,hRightNo,hRightHead⟩ := walk_prefix_to_vertex hY hNoY heY
  have hDifferent : a ≠ v := by
    intro he
    exact (List.nodup_cons.mp hLeftNo).1 (he.symm ▸ List.mem_append_right left (List.mem_cons_self))
  have hHeads : (left++[v]).head? ≠ (right++[v]).head? := by
    rw [hLeftHead,hRightHead]
    exact fun h => hNe (Option.some.inj h)
  have hDisjoint : ∀ u ∈ left, u ∉ right := by
    intro u hu huRight
    apply hAvoid u hu
    rw [heY]
    exact List.mem_append_left _ huRight
  let fork : VertexWalkFork P R :=
    ⟨a,v,hDifferent,left,right,hLeft,hRight,hLeftNo,hRightNo,hHeads,hDisjoint⟩
  refine ⟨fork,⟨[],tailX,?_⟩,⟨[],tailY,?_⟩⟩
  · simpa only [fork,List.nil_append,List.cons_append,List.append_assoc] using congrArg (a :: ·) heX.symm
  · simpa only [fork,List.nil_append,List.cons_append,List.append_assoc] using congrArg (a :: ·) heY.symm

theorem vertexWalkFork_exists_with_subpaths {a b : Fin n} {xs ys : List (Fin n)}
    (hX : VertexWalk P R a b xs) (hY : VertexWalk P R a b ys)
    (hNoX : (a :: xs).Nodup) (hNoY : (a :: ys).Nodup)
    (hDifferent : xs ≠ ys) :
    ∃ fork : VertexWalkFork P R, (fork.start :: fork.first ++ [fork.finish]) <:+: a :: xs ∧
      (fork.start :: fork.second ++ [fork.finish]) <:+: a :: ys := by
  induction xs generalizing a ys with
  | nil =>
    cases hX
    exact (hDifferent (simple_closed_walk_nil hY hNoY).symm).elim
  | cons x xs ih =>
    cases ys with
    | nil =>
      cases hY
      exact (hDifferent (simple_closed_walk_nil hX hNoX)).elim
    | cons y ys =>
      by_cases he : x = y
      · subst y
        obtain ⟨_,hTailX⟩ := walk_cons_iff.mp hX
        have hTailY := (walk_cons_iff.mp hY).2
        obtain ⟨fork,hForkX,hForkY⟩ := ih hTailX hTailY (List.nodup_cons.mp hNoX).2 (List.nodup_cons.mp hNoY).2
          (fun he => hDifferent (congrArg (List.cons x) he))
        exact ⟨fork,hForkX.trans (List.infix_cons List.infix_rfl),hForkY.trans (List.infix_cons List.infix_rfl)⟩
      · exact fork_from_distinct_first hX hY hNoX hNoY he

end ConvexLean.PolygonVisibility.ParentJournal

