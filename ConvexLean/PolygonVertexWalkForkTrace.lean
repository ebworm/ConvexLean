import ConvexLean.PolygonVertexWalkFork
import ConvexLean.PolygonFunnelActualTurns

/-! The cycle formed by a fork of visible walks. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped List
open PolygonWinding (Trace)

variable {n : ℕ} {P : Input n} {R : Set Point}

def VertexWalkFork.loopVertices (F : VertexWalkFork P R) : List (Fin n) :=
  (F.start :: F.first) ++ [F.finish] ++ F.second.reverse

theorem VertexWalkFork.loopVertices_nodup (F : VertexWalkFork P R) : F.loopVertices.Nodup := by
  have hFirst := F.first_nodup
  have hSecond := F.second_nodup
  change ((F.start :: F.first) ++ [F.finish]).Nodup at hFirst
  have hSecondParts := List.nodup_append.mp (show ((F.start :: F.second) ++ [F.finish]).Nodup from hSecond)
  have hNoStart := (List.nodup_cons.mp hSecondParts.1).1
  have hNoFinish : F.finish ∉ F.second := fun h =>
    hSecondParts.2.2 _ (List.mem_cons_of_mem _ h) _ List.mem_cons_self rfl
  apply List.nodup_append.mpr
  refine ⟨hFirst,List.nodup_reverse.mpr (List.nodup_cons.mp hSecondParts.1).2,?_⟩
  intro a ha b hb he
  subst b
  have hb' := List.mem_reverse.mp hb
  rcases List.mem_append.mp ha with ha | ha
  · rcases List.mem_cons.mp ha with rfl | ha
    · exact hNoStart hb'
    · exact F.disjoint a ha hb'
  · have he : a = F.finish := List.mem_singleton.mp ha
    subst a
    exact hNoFinish hb'

theorem VertexWalkFork.loopVertices_length (F : VertexWalkFork P R) : 3 ≤ F.loopVertices.length := by
  unfold VertexWalkFork.loopVertices
  simp only [List.length_append,List.length_cons,List.length_reverse]
  by_contra! h
  have hFirst : F.first.length = 0 := by omega
  have hSecond : F.second.length = 0 := by omega
  exact F.different_first (by simp [List.length_eq_zero_iff.mp hFirst,List.length_eq_zero_iff.mp hSecond])

def VertexWalkFork.loopTrace (F : VertexWalkFork P R) : Trace n :=
  Trace.ofCycle F.loopVertices F.loopVertices_nodup ((by decide : 2 ≤ 3).trans F.loopVertices_length)

private theorem VertexWalkFork.loop_start (F : VertexWalkFork P R) :
    F.loopVertices.head? = some F.start := by
  simp [loopVertices,List.cons_append]

private theorem VertexWalkFork.closed_walk (F : VertexWalkFork P R) :
    VertexWalk P R F.start F.start (F.loopVertices.tail ++ [F.start]) := by
  have hBack := vertexWalk_reverse F.second_walk
  have he : (F.start :: (F.second ++ [F.finish])).reverse.tail = F.second.reverse ++ [F.start] := by
    rw [List.reverse_cons,List.reverse_append]
    rfl
  rw [he] at hBack
  simpa only [VertexWalkFork.loopVertices,List.cons_append,List.tail_cons,List.append_assoc,VertexWalk]
    using F.first_walk.append hBack

theorem VertexWalkFork.loopTrace_subset_region (F : VertexWalkFork P R) :
    F.loopTrace.support P ⊆ R := by
  rintro w ⟨edge,he,hw⟩
  exact Trace.ofCycle_arcs F.loopVertices_nodup _ F.loop_start F.closed_walk he hw

theorem VertexWalkFork.loopTrace_endpoints (F : VertexWalkFork P R) {e : Fin n × Fin n}
    (he : e ∈ F.loopTrace.edges) : e.1 ∈ F.loopVertices ∧ e.2 ∈ F.loopVertices := by
  obtain ⟨i,rfl⟩ := (Trace.mem_ofCycle_edges F.loopVertices_nodup _).mp he
  exact ⟨List.getElem_mem _,List.getElem_mem _⟩

private theorem VertexWalkFork.loopTrace_of_infix (F : VertexWalkFork P R) {a b : Fin n}
    (h : [a,b] <:+: F.loopVertices ++ [F.start]) : (a,b) ∈ F.loopTrace.edges :=
  Trace.ofCycle_edge_of_closed_infix F.loopVertices_nodup _ F.loop_start h

private theorem triple_of_middle {s t v : Fin n} {xs : List (Fin n)} (hv : v ∈ xs) :
    ∃ a b, [a,v,b] <:+: s :: xs ++ [t] := by
  obtain ⟨pre,post,he⟩ := List.mem_iff_append.mp hv
  let front := s :: pre
  let back := post ++ [t]
  have hPre : front ≠ [] := by simp [front]
  have hSuf : back ≠ [] := by simp [back]
  cases ea : front.getLast? with
  | none => exact (hPre (List.getLast?_eq_none_iff.mp ea)).elim
  | some a =>
    cases eb : back.head? with
    | none => exact (hSuf (List.head?_eq_none_iff.mp eb)).elim
    | some b =>
      obtain ⟨l,hl⟩ := List.getLast?_eq_some_iff.mp ea
      obtain ⟨r,hr⟩ := List.head?_eq_some_iff.mp eb
      refine ⟨a,b,l,r,?_⟩
      have hJoin : s :: (pre ++ v :: post) ++ [t] = front ++ v :: back := by
        simp [front,back,List.cons_append,List.append_assoc]
      rw [he,hJoin,hl,hr]
      simp [List.append_assoc]

theorem VertexWalkFork.left_middle_edges (F : VertexWalkFork P R) {v : Fin n} (hv : v ∈ F.first) :
    ∃ a b, [a,v,b] <:+: F.start :: F.first ++ [F.finish] ∧
      (a,v) ∈ F.loopTrace.edges ∧ (v,b) ∈ F.loopTrace.edges := by
  obtain ⟨a,b,h⟩ := triple_of_middle (s := F.start) (t := F.finish) hv
  have hLoop : [a,v,b] <:+: F.loopVertices ++ [F.start] := by
    have hAppend := List.infix_append_of_infix_left (l₃ := F.second.reverse ++ [F.start]) h
    simpa [loopVertices,List.append_assoc,List.cons_append] using hAppend
  have ha : [a,v] <:+: [a,v,b] := List.infix_append_left
  have hb : [v,b] <:+: [a,v,b] := List.infix_cons List.infix_rfl
  exact ⟨a,b,h,F.loopTrace_of_infix (ha.trans hLoop),F.loopTrace_of_infix (hb.trans hLoop)⟩

theorem VertexWalkFork.right_middle_edges (F : VertexWalkFork P R) {v : Fin n} (hv : v ∈ F.second) :
    ∃ a b, [a,v,b] <:+: F.start :: F.second ++ [F.finish] ∧
      (b,v) ∈ F.loopTrace.edges ∧ (v,a) ∈ F.loopTrace.edges := by
  obtain ⟨a,b,h⟩ := triple_of_middle (s := F.start) (t := F.finish) hv
  have hReversed : [b,v,a] <:+: F.finish :: F.second.reverse ++ [F.start] := by
    simpa [List.reverse_append,List.reverse_cons,List.cons_append,List.append_assoc] using h.reverse
  have hLoop : [b,v,a] <:+: F.loopVertices ++ [F.start] := by
    have hAppend := List.infix_append_of_infix_right (l₂ := F.start :: F.first) hReversed
    simpa [loopVertices,List.append_assoc,List.cons_append] using hAppend
  have hb : [b,v] <:+: [b,v,a] := List.infix_append_left
  have ha : [v,a] <:+: [b,v,a] := List.infix_cons List.infix_rfl
  exact ⟨a,b,h,F.loopTrace_of_infix (hb.trans hLoop),F.loopTrace_of_infix (ha.trans hLoop)⟩

end ConvexLean.PolygonVisibility.ParentJournal

