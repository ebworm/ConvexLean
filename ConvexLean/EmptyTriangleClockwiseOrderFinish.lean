import ConvexLean.EmptyTriangleClockwiseUpperStep

namespace ConvexLean.EmptyTriangleClockwiseIndex

open EmptyTriangleDualBayGeometry (Frontier)

variable {n : Nat} {P : Input n}

theorem aligned_order_nodup {F : Frontier P} {order : Array (Fin n)} (h : F.Aligned order) : order.toList.Nodup := by
  apply List.nodup_iff_getElem?_ne_getElem?.mpr
  intro i j hij hj he
  have hi : i < order.toList.length := hij.trans hj
  let a := order.toList[i]
  have ha : order[i]? = some a := by
    rw [← Array.getElem?_toList]
    exact List.getElem?_eq_getElem hi
  have hb : order[j]? = some a := by
    rw [← Array.getElem?_toList,← he,Array.getElem?_toList]
    exact ha
  exact hij.ne (((h.read_iff i a).mp ha).symm.trans ((h.read_iff j a).mp hb))

theorem swap_array_view {order : Array (Fin n)} {a b : Fin n} {i : Nat}
    (ha : order[i]? = some a) (hb : order[i+1]? = some b) (hUnique : order.toList.Nodup) :
    ((order.setIfInBounds i b).setIfInBounds (i+1) a).toList = order.toList.map (Equiv.swap a b) := by
  have hi : i < order.size := (Array.getElem?_eq_some_iff.mp ha).1
  have hj : i+1 < order.size := (Array.getElem?_eq_some_iff.mp hb).1
  have ha' : order[i] = a := (Array.getElem?_eq_some_iff.mp ha).2
  have hb' : order[i+1] = b := (Array.getElem?_eq_some_iff.mp hb).2
  apply List.ext_getElem
  · simp
  · intro k hk hk'
    have hOld : k < order.size := by simpa using hk
    have hMid : k < (order.setIfInBounds i b).size := by simpa using hOld
    have hList : k < order.toList.length := by simpa using hOld
    simp only [List.getElem_map,Array.getElem_toList]
    by_cases hki : k = i
    · subst k
      rw [Array.getElem_setIfInBounds_ne hMid (by omega),Array.getElem_setIfInBounds_self,ha',Equiv.swap_apply_left]
    · by_cases hkj : k = i+1
      · subst k
        rw [Array.getElem_setIfInBounds_self,hb',Equiv.swap_apply_right]
      · have hNeA : order[k] ≠ a := by
          intro he
          apply hki
          have hi' : i < order.toList.length := by simpa using hi
          have he' : order.toList[k]'hList = order.toList[i]'hi' := by
            rw [Array.getElem_toList,Array.getElem_toList]
            exact he.trans ha'.symm
          exact hUnique.getElem_inj_iff.mp he'
        have hNeB : order[k] ≠ b := by
          intro he
          apply hkj
          have hj' : i+1 < order.toList.length := by simpa using hj
          have he' : order.toList[k]'hList = order.toList[i+1]'hj' := by
            rw [Array.getElem_toList,Array.getElem_toList]
            exact he.trans hb'.symm
          exact hUnique.getElem_inj_iff.mp he'
        rw [Array.getElem_setIfInBounds_ne hMid (Ne.symm hkj),Array.getElem_setIfInBounds_ne hOld (Ne.symm hki)]
        simp [Equiv.swap_apply_def,hNeA,hNeB]

private theorem leaf_labels_keep {a b : Fin n} (xs : List (Option (Fin n))) (ha : some a ∉ xs) (hb : some b ∉ xs) :
    xs.map (Option.map (Equiv.swap a b)) = xs := by
  refine (List.map_congr_left (g := id) fun x hx => ?_).trans (List.map_id _)
  cases x with
  | none => rfl
  | some j =>
    have hA : j ≠ a := fun he => ha (he ▸ hx)
    have hB : j ≠ b := fun he => hb (he ▸ hx)
    simp [Equiv.swap_apply_def,hA,hB]

theorem Shifted.swapped_leaves {t : Index n} {shape : Shape n} {a b : Fin n} {r : ReadyBranches shape a b} {hit : Hit n}
    (sh : Shifted P t shape r hit) (hUnique : shape.leaves.Nodup) :
    sh.next.leaves = shape.leaves.map (Option.map (Equiv.swap a b)) := by
  obtain ⟨pre,post,hOld,hNew⟩ := sh.leaves
  have hNu : (pre++(some a::some b::(r.lower.leaves++post))).Nodup := by
    simpa [hOld,List.append_assoc] using hUnique
  obtain ⟨_,hTail,hSep⟩ := List.nodup_append.mp hNu
  obtain ⟨hA,hBRest⟩ := List.nodup_cons.mp hTail
  obtain ⟨hB,_⟩ := List.nodup_cons.mp hBRest
  have hPreA : some a ∉ pre := fun ha => hSep _ ha _ List.mem_cons_self rfl
  have hPreB : some b ∉ pre := fun hb => hSep _ hb _ (by simp) rfl
  have hTailA : some a ∉ r.lower.leaves++post := fun h => hA (List.mem_cons_of_mem _ h)
  rw [hOld,hNew]
  simp only [List.append_assoc,List.cons_append,List.nil_append,List.map_append,List.map_cons,
    Option.map_some,Equiv.swap_apply_left,Equiv.swap_apply_right]
  rw [leaf_labels_keep pre hPreA hPreB]
  have hTailFixed := leaf_labels_keep (r.lower.leaves++post) hTailA hB
  simpa only [List.map_append] using congrArg (fun xs => pre++some b::some a::xs) hTailFixed.symm

theorem Shifted.after_swap_model {t : Index n} {order : Array (Fin n)} {parents : EmptyTriangleDualSweep.Parents n}
    (m : Model P t order.toList parents) {a b : Fin n} {i : Nat} {r : ReadyBranches m.shape a b} {hit : Hit n}
    (sh : Shifted P t m.shape r hit) (hUnique : order.toList.Nodup)
    (ha : order[i]? = some a) (hb : order[i+1]? = some b) :
    Nonempty (Model P ((t.removeReady a b).insert hit.edge a hit.stop)
      ((order.setIfInBounds i b).setIfInBounds (i+1) a).toList (EmptyTriangleDualSweep.setAt parents a hit.stop)) := by
  have hMap := swap_array_view ha hb hUnique
  have hAfter : sh.next.leaves = ((order.setIfInBounds i b).setIfInBounds (i+1) a).toList.map some++[none] := by
    rw [sh.swapped_leaves (m.leaves_nodup hUnique),m.leaves,hMap]
    simp [List.map_map,Function.comp_def]
  have hPermLeaves : sh.next.leaves.Perm m.shape.leaves := by
    obtain ⟨pre,post,hOld,hNew⟩ := sh.leaves
    rw [hOld,hNew]
    simpa [List.append_assoc] using (List.Perm.swap (some a) (some b) (r.lower.leaves++post)).append_left pre
  rw [hAfter,m.leaves] at hPermLeaves
  have hPerm := hPermLeaves.filterMap id
  have hSimplify (xs : List (Fin n)) : (xs.map some++[none]).filterMap id = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp
  have hOrderPerm : ((order.setIfInBounds i b).setIfInBounds (i+1) a).toList.Perm order.toList := by
    simpa only [hSimplify] using hPerm
  exact sh.model m hOrderPerm (List.mem_of_getElem? (by simpa using ha)) hAfter

end ConvexLean.EmptyTriangleClockwiseIndex
