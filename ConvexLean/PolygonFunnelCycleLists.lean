import ConvexLean.PolygonFunnelActualHull

/-! List representations of edges and corners in a closed arm. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped List
open PathRepresentation (Walk)
open PolygonWinding (Trace)

noncomputable section

variable {n : ℕ}

private theorem lift_walk {V : Type*} {E D : V → V → Prop}
    (hImp : ∀ {a b}, E a b → D a b) {a b : V} {path : List V} (hWalk : Walk E a b path) :
    Walk D a b path := by
  induction hWalk with
  | nil => exact .nil _
  | cons hEdge _ ih => exact .cons (hImp hEdge) ih

private theorem walk_of_adjacent_pairs {V : Type*} {start last : V} (tail : List V)
    (hLast : (start :: tail).getLast? = some last) :
    Walk (fun a b => [a,b] <:+: start :: tail) start last tail := by
  induction tail generalizing start with
  | nil =>
    have hEq : start = last := Option.some.inj hLast
    subst last
    exact .nil _
  | cons v rest ih =>
    have hTail : v :: rest <:+: start :: v :: rest := by
      have h : v :: rest <:+: [start] ++ (v :: rest) := List.infix_append_right
      exact h
    have hRest := ih (start := v) (by rwa [← List.getLast?_cons_cons])
    exact .cons List.infix_append_left (lift_walk (fun h => h.trans hTail) hRest)

/-- A trace edge either occurs consecutively in its underlying list or is
the closing edge from the last list vertex to its first vertex. -/
theorem Trace.ofCycle_edge_infix_or_closing {cycle : List (Fin n)} (hSimple : cycle.Nodup)
    (hLength : 2 ≤ cycle.length) {first last a b : Fin n}
    (hFirst : cycle.head? = some first) (hLast : cycle.getLast? = some last)
    (hEdge : (a,b) ∈ (Trace.ofCycle cycle hSimple hLength).edges) :
    [a,b] <:+: cycle ∨ (a,b) = (last,first) := by
  let arc (u v : Fin n) := [u,v] <:+: cycle ∨ (u,v) = (last,first)
  obtain ⟨tail,hTail⟩ := List.head?_eq_some_iff.mp hFirst
  have hAlong : Walk arc first last tail := by
    have hPath := walk_of_adjacent_pairs tail (show (first :: tail).getLast? = some last from hTail ▸ hLast)
    exact lift_walk (fun h => Or.inl (hTail.symm ▸ h)) hPath
  have hClosed : Walk arc first first (cycle.tail ++ [first]) := by
    rw [hTail,List.tail_cons]
    exact hAlong.append (.cons (Or.inr rfl) (.nil _))
  exact Trace.ofCycle_arcs hSimple hLength hFirst hClosed hEdge

/-- Reversing a contiguous pair reverses its order. -/
theorem reverse_pair_infix {α : Type*} {xs : List α} {a b : α}
    (h : [a,b] <:+: xs.reverse) : [b,a] <:+: xs := by
  obtain ⟨pre,post,hEq⟩ := h
  have hReverse := congrArg List.reverse hEq
  exact ⟨post.reverse,pre.reverse,by simpa [List.reverse_append,List.append_assoc] using hReverse⟩

/-- Reversing a contiguous triple reverses its order. -/
theorem reverse_triple_infix {α : Type*} {xs : List α} {a b c : α}
    (h : [a,b,c] <:+: xs.reverse) : [c,b,a] <:+: xs := by
  obtain ⟨pre,post,hEq⟩ := h
  have hReverse := congrArg List.reverse hEq
  exact ⟨post.reverse,pre.reverse,by simpa [List.reverse_append,List.append_assoc] using hReverse⟩

private theorem unique_split_at_vertex {α : Type*} {xs pre other post trailing : List α} {v : α}
    (hNodup : xs.Nodup) (hFirst : xs = pre ++ v :: post) (hSecond : xs = other ++ v :: trailing) :
    pre = other ∧ post = trailing := by
  have hI : pre.length < xs.length := by rw [hFirst,List.length_append]; simp
  have hJ : other.length < xs.length := by rw [hSecond,List.length_append]; simp
  have hAtI : xs[pre.length] = v := by
    simp only [hFirst,List.getElem_append_right le_rfl,Nat.sub_self,List.getElem_cons_zero]
  have hAtJ : xs[other.length] = v := by
    simp only [hSecond,List.getElem_append_right le_rfl,Nat.sub_self,List.getElem_cons_zero]
  have hLen := hNodup.eq_of_getElem_eq hI hJ (hAtI.trans hAtJ.symm)
  have hPre : pre = other := by
    have hh : xs.take pre.length = pre := by simp [hFirst]
    rw [hLen] at hh
    simpa [hSecond] using hh.symm
  rw [← hPre] at hSecond
  have hTail := List.append_cancel_left (hFirst.symm.trans hSecond)
  exact ⟨hPre,(List.cons.inj hTail).2⟩

/-- Two adjacent pairs sharing a vertex form one triple in a distinct
vertex list. -/
theorem triple_infix_of_pairs {α : Type*} {xs : List α} (hNodup : xs.Nodup)
    {a v b : α} (hFirst : [a,v] <:+: xs) (hSecond : [v,b] <:+: xs) : [a,v,b] <:+: xs := by
  obtain ⟨pre,post,hOne⟩ := hFirst
  obtain ⟨other,trailing,hTwo⟩ := hSecond
  have hOne' : xs = (pre ++ [a]) ++ v :: post := by
    simpa [List.append_assoc] using hOne.symm
  have hTwo' : xs = other ++ v :: b :: trailing := by
    simpa [List.append_assoc] using hTwo.symm
  obtain ⟨_,hPost⟩ := unique_split_at_vertex hNodup hOne' hTwo'
  refine ⟨pre,trailing,?_⟩
  rw [hOne',hPost]
  simp [List.append_assoc]

end

end ConvexLean.PolygonVisibility.ParentJournal
