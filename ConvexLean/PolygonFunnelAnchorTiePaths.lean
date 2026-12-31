import ConvexLean.PolygonFunnelAnchorTieGeometry
import ConvexLean.PolygonFunnelAnchorUnique

/-! Distinct anchors for one query point have a terminal fork whose two
legs are collinear. The fork retains their exact suffix positions. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped List
open PathRepresentation (Walk)

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {root : Fin n}

private theorem terminal_of_walk {v t : Fin n} {path : List (Fin n)} (h : VertexWalk P R v t path) :
    (v :: path).getLast? = some t := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simpa only [List.getLast?_cons_cons] using ih

private theorem dropLast_append_nonempty {A : Type*} {xs ys : List A} (h : ys ≠ []) :
    (xs ++ ys).dropLast = xs ++ ys.dropLast := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    have hNe : rest ++ ys ≠ [] := by simp [h]
    simp only [List.cons_append,List.dropLast_cons_of_ne_nil hNe,ih]

private theorem infix_with_last_cases {A : Type*} {xs front : List A} {last finish : A}
    (h : front ++ [finish] <:+: xs ++ [last]) :
    (∃ pre, xs = pre ++ front ∧ finish = last) ∨ front ++ [finish] <:+: xs := by
  obtain ⟨pre,post,hFull⟩ := h
  cases post with
  | nil =>
    have hEq : (pre ++ front) ++ [finish] = xs ++ [last] := by
      simpa only [List.append_nil,List.append_assoc] using hFull
    have he : finish = last := Option.some.inj (by
      simpa [List.getLast?_append] using congrArg List.getLast? hEq)
    exact Or.inl ⟨pre,(List.append_cancel_right (he ▸ hEq)).symm,he⟩
  | cons a rest =>
    have he := congrArg List.dropLast hFull
    rw [dropLast_append_nonempty (by simp),List.dropLast_concat] at he
    exact Or.inr ⟨pre,(a :: rest).dropLast,he⟩

structure AnchorTieFork (F : RootPaths P R root) (x : Point) (hNew : x ∉ Set.range P.pt)
    (a b : Fin n) where
  fork : GeodesicFork (addQueryPoint P x hNew) R
  finish : fork.finish = Fin.last n
  leftPrefix : List (Fin (n+1))
  rightPrefix : List (Fin (n+1))
  left_suffix : (root :: F.paths a).map Fin.castSucc = leftPrefix ++ (fork.start :: fork.first)
  right_suffix : (root :: F.paths b).map Fin.castSucc = rightPrefix ++ (fork.start :: fork.second)
  collinear : ∀ v, v ∈ fork.first ∨ v ∈ fork.second →
    orient ((addQueryPoint P x hNew).pt fork.start) x ((addQueryPoint P x hNew).pt v) = 0

theorem RootPaths.anchor_tie_fork (F : RootPaths P R root)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    (hExterior : IsPreconnected Rᶜ) (hGP : Projection.GeneralPosition P)
    {x : Point} (hNew : x ∉ Set.range P.pt) {a b : Fin n} (hDifferent : a ≠ b)
    (ha : F.IsAnchor a x) (hb : F.IsAnchor b x) : Nonempty (AnchorTieFork F x hNew a b) := by
  let Q := addQueryPoint P x hNew
  let old (v : Fin n) := (root :: F.paths v).map Fin.castSucc
  have hVertices : Set.range P.pt ⊆ Set.range Q.pt := by
    rintro _ ⟨v,rfl⟩
    exact ⟨v.castSucc,addQueryPoint_old P x hNew v⟩
  have hOldIn (v : Fin n) : P.pt v ∈ R := by
    simpa only [S.closed.closure_eq] using frontier_subset_closure (S.vertices v)
  have hIn (v : Fin (n+1)) : Q.pt v ∈ R := by
    cases v using Fin.lastCases with
    | last => simpa only [Q,addQueryPoint_last] using (ha.1 (right_mem_segment ℝ (P.pt a) x))
    | cast v => simpa only [Q,addQueryPoint_old] using hOldIn v
  have hCast : Function.Injective (Fin.castSucc : Fin n → Fin (n+1)) :=
    fun _ _ he => Fin.ext (congrArg (fun k : Fin (n+1) => k.val) he)
  have hPathNe : (F.paths a).map Fin.castSucc ++ [Fin.last n] ≠ (F.paths b).map Fin.castSucc ++ [Fin.last n] := by
    intro he
    have hSame := List.map_injective_iff.mpr hCast (List.append_cancel_right he)
    have hLast := terminal_of_walk (F.feasible a)
    rw [hSame,terminal_of_walk (F.feasible b)] at hLast
    exact hDifferent (Option.some.inj hLast).symm
  obtain ⟨wa,na,_,ma⟩ := F.anchor_query_walk S hLeft hCompact hNew ha
  obtain ⟨wb,nb,_,mb⟩ := F.anchor_query_walk S hLeft hCompact hNew hb
  obtain ⟨fork,hSubA,hSubB⟩ := geodesicFork_exists_with_subpaths wa wb na nb ma mb hPathNe
  have hCol := fork.point_minimum_middle_collinear hCompact hExterior hIn
    (extended_minimum_is_point_minimum S hLeft hCompact hVertices (hIn fork.start) fork.first_minimum)
    (extended_minimum_is_point_minimum S hLeft hCompact hVertices (hIn fork.start) fork.second_minimum)
  have hSubA' : (fork.start :: fork.first) ++ [fork.finish] <:+: old a ++ [Fin.last n] := hSubA
  have hSubB' : (fork.start :: fork.second) ++ [fork.finish] <:+: old b ++ [Fin.last n] := hSubB
  have hCasesA := infix_with_last_cases hSubA'
  have hCasesB := infix_with_last_cases hSubB'
  have hCastOld (i : Fin (n+1)) (v : Fin n) (hi : i ∈ old v) : ∃ j : Fin n, i = j.castSucc := by
    obtain ⟨j,_,he⟩ := List.mem_map.mp hi
    exact ⟨j,he.symm⟩
  have hNoLast (v : Fin n) : Fin.last n ∉ old v := by
    intro h
    obtain ⟨j,hj⟩ := hCastOld _ _ h
    have he := congrArg Fin.val hj
    change n = j.val at he
    have hlt := j.isLt
    omega
  have hFinish : fork.finish = Fin.last n := by
    by_contra hMiss
    have hBeforeA := hCasesA.resolve_left (fun ⟨_,_,h⟩ => hMiss h)
    have hBeforeB := hCasesB.resolve_left (fun ⟨_,_,h⟩ => hMiss h)
    have hMiddle : ∃ c, c ∈ fork.first ∨ c ∈ fork.second := by
      cases hl : fork.first with
      | cons c tail => exact ⟨c,Or.inl List.mem_cons_self⟩
      | nil =>
        cases hr : fork.second with
        | cons c tail => exact ⟨c,Or.inr List.mem_cons_self⟩
        | nil => exact (fork.different_first (by simp [hl,hr])).elim
    obtain ⟨c,hc⟩ := hMiddle
    obtain ⟨start,hStart⟩ := hCastOld _ _ (hBeforeA.subset (List.mem_append_left _ List.mem_cons_self))
    obtain ⟨finish,hTerminal⟩ := hCastOld _ _ (hBeforeA.subset (List.mem_append_right _ List.mem_cons_self))
    have hContains : c ∈ old a ∨ c ∈ old b := hc.elim
      (fun h => Or.inl (hBeforeA.subset (List.mem_append_left _ (List.mem_cons_of_mem _ h))))
      (fun h => Or.inr (hBeforeB.subset (List.mem_append_left _ (List.mem_cons_of_mem _ h))))
    obtain ⟨middle,hC⟩ := hContains.elim (hCastOld _ a) (hCastOld _ b)
    have distinct {cs : List (Fin (n+1))} (hN : (fork.start :: cs ++ [fork.finish]).Nodup)
        (hm : c ∈ cs) : fork.start ≠ c ∧ fork.finish ≠ c := by
      obtain ⟨hStartNo,_,hLastNo⟩ := List.nodup_append.mp hN
      exact ⟨fun e => (List.nodup_cons.mp hStartNo).1 (e.symm ▸ hm),
        fun e => hLastNo c (List.mem_cons_of_mem _ hm) fork.finish List.mem_cons_self e.symm⟩
    obtain ⟨hsc,hfc⟩ := hc.elim (distinct fork.first_nodup) (distinct fork.second_nodup)
    have hNonzero := hGP start finish middle
      (fun he => fork.different (hStart.trans ((congrArg Fin.castSucc he).trans hTerminal.symm)))
      (fun he => hsc (hStart.trans ((congrArg Fin.castSucc he).trans hC.symm)))
      (fun he => hfc (hTerminal.trans ((congrArg Fin.castSucc he).trans hC.symm)))
    exact hNonzero (by simpa only [Q,hStart,hTerminal,hC,addQueryPoint_old] using hCol c hc)
  have hPreA := hCasesA.resolve_right (fun h => hNoLast a (h.subset
    (List.mem_append_right _ (show Fin.last n ∈ [fork.finish] by simp [hFinish]))))
  have hPreB := hCasesB.resolve_right (fun h => hNoLast b (h.subset
    (List.mem_append_right _ (show Fin.last n ∈ [fork.finish] by simp [hFinish]))))
  obtain ⟨preA,hA,_⟩ := hPreA
  obtain ⟨preB,hB,_⟩ := hPreB
  exact ⟨⟨fork,hFinish,preA,preB,hA,hB,by
    intro v hv
    simpa only [Q,hFinish,addQueryPoint_last] using hCol v hv⟩⟩

end

end ConvexLean.PolygonVisibility.ParentJournal
