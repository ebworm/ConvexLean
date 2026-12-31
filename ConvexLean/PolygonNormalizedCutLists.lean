import ConvexLean.PolygonCutCycles
import ConvexLean.PolygonTriangulationCutList

/-! The normalized trace labels are precisely the output of the counted
boundary-list split, when rank zero is the first diagonal endpoint. -/

namespace ConvexLean.PolygonVisibility.PolygonWinding

open ParentJournal (BoundaryOrder)

noncomputable section

variable {n : ℕ}

theorem VertexCycle.arc_left_eq_take (C : BoundaryOrder n) (a : Fin n) (d : ℕ)
    (hn : 3 ≤ n) (hd : d < n) (hMiddle : 2 ≤ d) :
    (arc C a 0 d (by omega) hd hMiddle).labels = (parent C a hn).labels.take (d+1) := by
  change List.ofFn (fun i : Fin (d+1) => C.fromRoot a (arcRank a 0 i.val)) =
    (List.ofFn (C.fromRoot a)).take (d+1)
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_take]
    exact (min_eq_left (by omega)).symm
  · intro i hi hj
    have hI : i < d+1 := hi.trans_eq List.length_ofFn
    simp only [List.getElem_ofFn,List.getElem_take]
    apply congrArg (C.fromRoot a)
    apply Fin.ext
    change (arcRank a 0 i).val = i
    simpa only [Nat.zero_add] using neat_arc_rank a (show 0+i < n by omega)

theorem VertexCycle.arc_right_eq_drop_append (C : BoundaryOrder n) (a : Fin n) (d : ℕ)
    (hn : 3 ≤ n) (hd : d < n) (hMiddle : 2 ≤ d) (hWrap : 2 ≤ n-d) :
    (arc C a d (n-d) (by omega) (by omega) hWrap).labels =
      (parent C a hn).labels.drop d ++ [a] := by
  change List.ofFn (fun i : Fin (n-d+1) => C.fromRoot a (arcRank a d i.val)) =
    (List.ofFn (C.fromRoot a)).drop d ++ [a]
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_append,List.length_drop,List.length_cons,List.length_nil]
  · intro i hi hj
    have hI : i < n-d+1 := hi.trans_eq List.length_ofFn
    rw [List.getElem_ofFn]
    by_cases h : i < n-d
    · have hBefore : i < ((List.ofFn (C.fromRoot a)).drop d).length := by simpa using h
      rw [List.getElem_append_left hBefore,List.getElem_drop,List.getElem_ofFn]
      apply congrArg (C.fromRoot a)
      apply Fin.ext
      change (arcRank a d i).val = d+i
      exact neat_arc_rank a (show d+i < n by omega)
    · have hLast : i = n-d := by omega
      have hLc : ((List.ofFn (C.fromRoot a)).drop d).length = n-d := by simp
      have hAfter : ((List.ofFn (C.fromRoot a)).drop d).length ≤ i := by omega
      rw [List.getElem_append_right hAfter]
      simp only [hLc,hLast,Nat.sub_self,List.getElem_cons_zero]
      apply C.startsAt
      change (d+(n-d))%n = 0
      rw [Nat.add_sub_of_le (Nat.le_of_lt hd),Nat.mod_self]

theorem VertexCycle.arc_pair_eq_split (C : BoundaryOrder n) (a : Fin n) (d : ℕ)
    (hn : 3 ≤ n) (hd : d < n) (hMiddle : 2 ≤ d) (hWrap : 2 ≤ n-d) :
    ((arc C a 0 d (by omega) hd hMiddle).labels,
      (arc C a d (n-d) (by omega) (by omega) hWrap).labels) =
      (splitBoundaryList (parent C a hn).labels 0 d).out := by
  have hPrefix : (parent C a hn).labels.take 1 = [a] := by
    have hPositive : 0 < n := by omega
    let z : Fin n := ⟨0,hPositive⟩
    change (List.ofFn (C.fromRoot a)).take 1 = [a]
    apply List.ext_getElem
    · simp only [List.length_take,List.length_ofFn,List.length_cons,List.length_nil]
      rw [min_eq_left (by omega)]
    · intro i hi hj
      have hI : i = 0 := by simp only [List.length_cons,List.length_nil] at hj; omega
      subst i
      rw [List.getElem_take,List.getElem_ofFn]
      exact C.startsAt a z rfl
  rw [arc_left_eq_take C a d hn hd hMiddle,arc_right_eq_drop_append C a d hn hd hMiddle hWrap]
  change _ = (((parent C a hn).labels.drop 0).take (d-0+1),
    (parent C a hn).labels.drop d ++ (parent C a hn).labels.take (0+1))
  simp [hPrefix]

end

end ConvexLean.PolygonVisibility.PolygonWinding
