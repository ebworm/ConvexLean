import ConvexLean.PolygonGeodesicFork
import ConvexLean.PolygonWindingSlice

/-! The oriented trace of a fork of shortest vertex paths. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open PathRepresentation (Walk)
open PolygonWinding (Trace)

variable {n : ℕ} {P : Input n} {R : Set Point}

def GeodesicFork.loopVertices (F : GeodesicFork P R) : List (Fin n) :=
  (F.start :: F.first) ++ [F.finish] ++ F.second.reverse

theorem GeodesicFork.loopVertices_nodup (F : GeodesicFork P R) : F.loopVertices.Nodup := by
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

theorem GeodesicFork.loopVertices_length (F : GeodesicFork P R) : 3 ≤ F.loopVertices.length := by
  unfold GeodesicFork.loopVertices
  simp only [List.length_append,List.length_cons,List.length_reverse]
  by_contra! h
  have hFirst : F.first.length = 0 := by omega
  have hSecond : F.second.length = 0 := by omega
  exact F.different_first (by simp [List.length_eq_zero_iff.mp hFirst,List.length_eq_zero_iff.mp hSecond])

private def backward (i : Fin n) : Fin n :=
  if i.val = 0 then ⟨n-1,by have := i.isLt; omega⟩ else ⟨i.val-1,(Nat.sub_le _ _).trans_lt i.isLt⟩

private theorem advance_backward (i : Fin n) : advance (backward i) = i := by
  apply Fin.ext
  by_cases h : i.val = 0
  · have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
    change ((backward i).val+1)%n = i.val
    rw [backward,ite_eq_left h]
    change (n-1+1)%n = i.val
    rw [show n-1+1 = n from by omega,Nat.mod_self,h]
  · change ((backward i).val+1)%n = i.val
    rw [backward,ite_eq_right h]
    change (i.val-1+1)%n = i.val
    rw [show i.val-1+1 = i.val from by omega,Nat.mod_eq_of_lt i.isLt]

private theorem backward_advance (i : Fin n) : backward (advance i) = i := by
  apply Fin.ext
  by_cases h : i.val+1 < n
  · have he : (advance i).val = i.val+1 := Nat.mod_eq_of_lt h
    have hNe : (advance i).val ≠ 0 := by omega
    rw [backward,ite_eq_right hNe]
    change (advance i).val-1 = i.val
    omega
  · have he : (advance i).val = 0 := by
      change (i.val+1)%n = 0
      have hi := i.isLt
      rw [show i.val+1 = n from by omega,Nat.mod_self]
    rw [backward,ite_eq_left he]
    change n-1 = i.val
    have hi := i.isLt
    omega

private theorem advance_ne_self {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : advance i ≠ i := by
  intro he
  have hVal := congrArg Fin.val he
  have hi := i.isLt
  change (i.val+1)%k = i.val at hVal
  by_cases h : i.val+1 < k
  · rw [Nat.mod_eq_of_lt h] at hVal
    omega
  · rw [show i.val+1 = k from by omega,Nat.mod_self] at hVal
    omega

private def loopTraceOf {k : ℕ} (label : Fin k → Fin n) (hLabel : Function.Injective label)
    (hk : 2 ≤ k) : Trace n where
  edges := Finset.univ.image fun i : Fin k => (label i,label (advance i))
  distinct := by
    intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact fun h => advance_ne_self hk i (hLabel h.symm)
  incident := by
    intro p hp
    obtain ⟨f,hf,hen⟩ := hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    have hAt : ∃ j, label j = p := hen.elim (fun h => ⟨i,h⟩) (fun h => ⟨advance i,h⟩)
    obtain ⟨j,rfl⟩ := hAt
    refine ⟨label (backward j),label (advance j),?_,?_,?_⟩
    · exact Finset.mem_image.mpr ⟨backward j,Finset.mem_univ _,
        Prod.ext rfl (congrArg label (advance_backward j))⟩
    · exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    · intro e he hEnds
      obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp he
      rcases hEnds with h | h
      · have hEq := hLabel h
        subst s
        exact Or.inr rfl
      · have hEq := hLabel h
        exact Or.inl (Prod.ext (congrArg label ((backward_advance s).symm.trans (congrArg backward hEq))) h)

def GeodesicFork.loopLabel (F : GeodesicFork P R) (i : Fin F.loopVertices.length) : Fin n := F.loopVertices[i.val]

theorem GeodesicFork.loopLabel_injective (F : GeodesicFork P R) : Function.Injective F.loopLabel := by
  intro i j he
  exact Fin.ext (F.loopVertices_nodup.eq_of_getElem_eq i.isLt j.isLt he)

def GeodesicFork.loopTrace (F : GeodesicFork P R) : Trace n :=
  loopTraceOf F.loopLabel F.loopLabel_injective ((by decide : 2 ≤ 3).trans F.loopVertices_length)

private theorem walk_edge_at {a b : Fin n} {path : List (Fin n)} (h : VertexWalk P R a b path)
    (i : ℕ) (hi : i+1 < (a :: path).length) :
    Sees R (P.pt ((a :: path)[i]'(Nat.lt_of_succ_lt hi))) (P.pt ((a :: path)[i+1]'hi)) := by
  induction h generalizing i with
  | nil => simp at hi
  | @cons a b c tail hAB _ ih =>
    cases i with
    | zero => exact hAB
    | succ i =>
      have hi' : i+1 < (b :: tail).length := by simp only [List.length_cons] at hi ⊢; omega
      exact ih i hi'

private theorem GeodesicFork.closed_walk (F : GeodesicFork P R) :
    VertexWalk P R F.start F.start (F.first ++ [F.finish] ++ F.second.reverse ++ [F.start]) := by
  have hBack := vertexWalk_reverse F.second_walk
  have he : (F.start :: (F.second ++ [F.finish])).reverse.tail = F.second.reverse ++ [F.start] := by
    rw [List.reverse_cons,List.reverse_append]
    rfl
  rw [he] at hBack
  simpa only [List.append_assoc,VertexWalk] using F.first_walk.append hBack

theorem GeodesicFork.loopTrace_edge (F : GeodesicFork P R) {e : Fin n × Fin n} :
    e ∈ F.loopTrace.edges ↔ ∃ i, e = (F.loopLabel i,F.loopLabel (advance i)) := by
  change e ∈ Finset.univ.image (fun i => (F.loopLabel i,F.loopLabel (advance i))) ↔ _
  constructor
  · intro he
    obtain ⟨i,_,h⟩ := Finset.mem_image.mp he
    exact ⟨i,h.symm⟩
  · rintro ⟨i,h⟩
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h.symm⟩

private theorem GeodesicFork.loopLabel_zero (F : GeodesicFork P R) (i : Fin F.loopVertices.length)
    (hi : i.val = 0) : F.loopLabel i = F.start := by
  unfold loopLabel
  simp [hi,loopVertices]

theorem GeodesicFork.loopTrace_visible (F : GeodesicFork P R) {e : Fin n × Fin n}
    (he : e ∈ F.loopTrace.edges) : Sees R (P.pt e.1) (P.pt e.2) := by
  obtain ⟨i,rfl⟩ := F.loopTrace_edge.mp he
  let path := F.first ++ [F.finish] ++ F.second.reverse ++ [F.start]
  have hList : F.start :: path = F.loopVertices ++ [F.start] := by
    simp [path,loopVertices,List.cons_append,List.append_assoc]
  have hi : i.val+1 < (F.start :: path).length := by
    rw [hList,List.length_append,List.length_singleton]
    exact Nat.succ_lt_succ i.isLt
  have hSee := walk_edge_at F.closed_walk i.val hi
  rw [List.getElem_of_eq hList (Nat.lt_of_succ_lt hi),List.getElem_of_eq hList hi,
    List.getElem_append_left i.isLt] at hSee
  by_cases hNext : i.val+1 < F.loopVertices.length
  · have hv : (advance i).val = i.val+1 := Nat.mod_eq_of_lt hNext
    rw [List.getElem_append_left hNext] at hSee
    rw [show advance i = ⟨i.val+1,hNext⟩ from Fin.ext hv]
    exact hSee
  · have hv : i.val+1 = F.loopVertices.length := by have := i.isLt; omega
    have hWrap : (advance i).val = 0 := by change (i.val+1)%F.loopVertices.length = 0; rw [hv,Nat.mod_self]
    rw [F.loopLabel_zero (advance i) hWrap]
    rw [List.getElem_append_right hv.ge] at hSee
    simpa [hv,GeodesicFork.loopLabel] using hSee

theorem GeodesicFork.loopTrace_subset_region (F : GeodesicFork P R) : F.loopTrace.support P ⊆ R := by
  rintro z ⟨e,he,hz⟩
  exact F.loopTrace_visible he hz

private theorem adjacent_index_of_infix {α : Type*} {xs : List α} {a b : α} (h : [a,b] <:+: xs) :
    ∃ (i : ℕ) (hi : i+1 < xs.length), xs[i]'(Nat.lt_of_succ_lt hi) = a ∧ xs[i+1]'hi = b := by
  obtain ⟨pre,post,he⟩ := h
  have hSplit : pre ++ a :: b :: post = xs := by simpa [List.append_assoc] using he
  rw [← hSplit]
  have hi : pre.length + 1 < (pre ++ a :: b :: post).length := by
    simp only [List.length_append,List.length_cons]
    omega
  refine ⟨pre.length,hi,?_⟩
  constructor
  · simp only [List.getElem_append_right le_rfl,Nat.sub_self,List.getElem_cons_zero]
  · rw [List.getElem_append_right (Nat.le_succ _)]
    have he : pre.length.succ-pre.length = 1 := by omega
    simp [he]

theorem GeodesicFork.loopTrace_of_infix (F : GeodesicFork P R) {a b : Fin n}
    (h : [a,b] <:+: F.loopVertices ++ [F.start]) : (a,b) ∈ F.loopTrace.edges := by
  obtain ⟨i,hi,hA,hB⟩ := adjacent_index_of_infix h
  have hi' : i < F.loopVertices.length := by
    simp only [List.length_append,List.length_singleton] at hi
    omega
  let j : Fin F.loopVertices.length := ⟨i,hi'⟩
  apply F.loopTrace_edge.mpr
  refine ⟨j,Prod.ext ?_ ?_⟩
  · rw [List.getElem_append_left hi'] at hA
    exact hA.symm
  by_cases hNext : i+1 < F.loopVertices.length
  · have hj : (advance j).val = i+1 := Nat.mod_eq_of_lt hNext
    rw [List.getElem_append_left hNext] at hB
    rw [show advance j = ⟨i+1,hNext⟩ from Fin.ext hj]
    exact hB.symm
  · have ht : i+1 = F.loopVertices.length := by omega
    have hZero : (advance j).val = 0 := by
      change (i+1)%F.loopVertices.length = 0
      rw [ht,Nat.mod_self]
    rw [F.loopLabel_zero _ hZero]
    rw [List.getElem_append_right ht.ge] at hB
    simpa [ht] using hB.symm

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

theorem GeodesicFork.left_middle_edges (F : GeodesicFork P R) {v : Fin n} (hv : v ∈ F.first) :
    ∃ a b, [a,v,b] <:+: F.start :: F.first ++ [F.finish] ∧
      (a,v) ∈ F.loopTrace.edges ∧ (v,b) ∈ F.loopTrace.edges := by
  obtain ⟨a,b,h⟩ := triple_of_middle (s := F.start) (t := F.finish) hv
  have hLoop : [a,v,b] <:+: F.loopVertices ++ [F.start] := by
    have hAppend := List.infix_append_of_infix_left (l₃ := F.second.reverse ++ [F.start]) h
    simpa [loopVertices,List.append_assoc,List.cons_append] using hAppend
  have ha : [a,v] <:+: [a,v,b] := List.infix_append_left
  have hb : [v,b] <:+: [a,v,b] := List.infix_cons List.infix_rfl
  exact ⟨a,b,h,F.loopTrace_of_infix (ha.trans hLoop),F.loopTrace_of_infix (hb.trans hLoop)⟩

theorem GeodesicFork.right_middle_edges (F : GeodesicFork P R) {v : Fin n} (hv : v ∈ F.second) :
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
