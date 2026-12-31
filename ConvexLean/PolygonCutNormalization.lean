import ConvexLean.PolygonNormalizedCut

/-! Changing the boundary origin to the lower diagonal endpoint leaves
both output lists of the physical split unchanged. -/

namespace ConvexLean.PolygonVisibility.PolygonWinding

open ParentJournal (BoundaryOrder)

noncomputable section

variable {n : ℕ} [NeZero n]

private theorem identity_boundary_rank (hn : 1 < n) (a j : Fin n) :
    ((BoundaryOrder.ofEnumeration (Equiv.refl (Fin n)) hn).fromRoot a j).val =
      (j.val+a.val)%n := rfl

theorem normalized_identity_split (hn : 3 ≤ n) (lo hi : Fin n) (hRank : lo ≤ hi) :
    let C := BoundaryOrder.ofEnumeration (Equiv.refl (Fin n)) (by omega)
    let d := (C.fromRoot lo).symm hi
    (splitBoundaryList (VertexCycle.parent C lo hn).labels 0 d.val).out =
      (splitBoundaryList (List.ofFn (id : Fin n → Fin n)) lo.val hi.val).out := by
  let C := BoundaryOrder.ofEnumeration (Equiv.refl (Fin n)) (by omega)
  let d := (C.fromRoot lo).symm hi
  let k := hi.val-lo.val
  have hLo : lo.val ≤ hi.val := hRank
  have hHi := hi.isLt
  have hK : k < n := by dsimp [k]; omega
  have hD : d.val = k := by
    let i : Fin n := ⟨k,hK⟩
    have hI : C.fromRoot lo i = hi := by
      apply Fin.ext
      rw [identity_boundary_rank]
      change (k+lo.val)%n = hi.val
      have hSum : k+lo.val = hi.val := by dsimp [k]; omega
      rw [hSum,Nat.mod_eq_of_lt hHi]
    have hEq : d = i := (C.fromRoot lo).injective ((C.fromRoot lo).apply_symm_apply hi |>.trans hI.symm)
    exact congrArg Fin.val hEq
  let f := C.fromRoot lo
  have hF (i : Fin n) : (f i).val = (i.val+lo.val)%n := identity_boundary_rank _ _ _
  change ((List.ofFn f).take (d.val+1),(List.ofFn f).drop d.val ++ (List.ofFn f).take 1) =
    (((List.ofFn (id : Fin n → Fin n)).drop lo.val).take (hi.val-lo.val+1),
      (List.ofFn (id : Fin n → Fin n)).drop hi.val ++ (List.ofFn (id : Fin n → Fin n)).take (lo.val+1))
  rw [hD]
  apply Prod.ext
  · apply List.ext_getElem
    · simp only [List.length_take,List.length_drop,List.length_ofFn]
      rw [min_eq_left (show k+1 ≤ n by omega),min_eq_left (show hi.val-lo.val+1 ≤ n-lo.val by omega)]
    · intro j hj₁ hj₂
      have hj : j < k+1 := by simpa only [List.length_take,List.length_ofFn,min_eq_left (show k+1 ≤ n by omega)] using hj₁
      simp only [List.getElem_take,List.getElem_drop,List.getElem_ofFn]
      apply Fin.ext
      rw [hF]
      change (j+lo.val)%n = lo.val+j
      rw [Nat.mod_eq_of_lt (show j+lo.val < n by dsimp [k] at hj; omega),Nat.add_comm]
  · have hLen₁ : ((List.ofFn f).drop k).length = n-k := by simp
    have hLen₂ : ((List.ofFn (id : Fin n → Fin n)).drop hi.val).length = n-hi.val := by simp
    have hL1 : ((List.ofFn f).take 1).length = 1 := by
      rw [List.length_take,List.length_ofFn,min_eq_left (by omega)]
    have hL2 : ((List.ofFn (id : Fin n → Fin n)).take (lo.val+1)).length = lo.val+1 := by
      rw [List.length_take,List.length_ofFn,min_eq_left (by omega)]
    apply List.ext_getElem
    · simp only [List.length_append,hLen₁,hLen₂,hL1,hL2]
      dsimp [k]
      omega
    · intro j hj₁ hj₂
      have hj : j < n-k+1 := by simpa only [List.length_append,hLen₁,hL1] using hj₁
      by_cases hBefore : j < n-hi.val
      · have hBeforeA : j < ((List.ofFn f).drop k).length := by rw [hLen₁]; dsimp [k]; omega
        have hBeforeB : j < ((List.ofFn (id : Fin n → Fin n)).drop hi.val).length := by rwa [hLen₂]
        simp only [List.getElem_append_left hBeforeA,List.getElem_append_left hBeforeB,List.getElem_drop,List.getElem_ofFn]
        apply Fin.ext
        rw [hF]
        change (k+j+lo.val)%n = hi.val+j
        have hSum : k+j+lo.val = hi.val+j := by dsimp [k]; omega
        rw [hSum,Nat.mod_eq_of_lt (by omega)]
      · have hCutB : ((List.ofFn (id : Fin n → Fin n)).drop hi.val).length ≤ j := by rw [hLen₂]; omega
        by_cases hBeforeA : j < n-k
        · have hIA : j < ((List.ofFn f).drop k).length := by rwa [hLen₁]
          rw [List.getElem_append_left hIA,List.getElem_append_right hCutB]
          simp only [List.getElem_drop,List.getElem_take,List.getElem_ofFn]
          apply Fin.ext
          rw [hF]
          change (k+j+lo.val)%n = j-((List.ofFn (id : Fin n → Fin n)).drop hi.val).length
          rw [hLen₂]
          have hSum : k+j+lo.val = n+(j-(n-hi.val)) := by dsimp [k] at *; omega
          rw [hSum,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
        · have hCutA : ((List.ofFn f).drop k).length ≤ j := by rw [hLen₁]; omega
          rw [List.getElem_append_right hCutA,List.getElem_append_right hCutB]
          simp only [List.getElem_take,List.getElem_ofFn]
          apply Fin.ext
          rw [hF]
          change ((j-((List.ofFn f).drop k).length)+lo.val)%n =
            j-((List.ofFn (id : Fin n → Fin n)).drop hi.val).length
          rw [hLen₁,hLen₂]
          have hJ : j = n-k := by omega
          rw [hJ,Nat.sub_self,Nat.zero_add,Nat.mod_eq_of_lt lo.isLt]
          dsimp [k]
          omega

end

end ConvexLean.PolygonVisibility.PolygonWinding
