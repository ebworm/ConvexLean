import ConvexLean.PolygonMonotoneSweepWeight
import ConvexLean.PolygonCutCycles
import ConvexLean.PolygonTriangleWindingExact

/-! In the cyclic boundary order the lower chain runs forward and the upper
chain backward. Its winding is the negative of the sweep's boundary weight. -/

namespace ConvexLean.PolygonVisibility.MonotoneTriangulation

open PolygonWinding
open scoped BigOperators

noncomputable section

variable {n : ℕ}

private def pathEdges : Fin n → List (Fin n) → List (Fin n × Fin n)
  | _, [] => []
  | a, b :: xs => (a,b) :: pathEdges b xs

private theorem pathWeight_eq_edgeSum (w : EdgeWeight n) (a : Fin n) (xs : List (Fin n)) :
    pathWeight w a xs = ((pathEdges a xs).map fun e => w e.1 e.2).sum := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih => simp [pathWeight,pathEdges,ih]

private theorem pathEdges_mem (a : Fin n) (xs : List (Fin n)) (e : Fin n × Fin n) :
    e ∈ pathEdges a xs ↔ ∃ i : Fin xs.length, e = ((a :: xs)[i.val]'(by
      have := i.isLt
      simp only [List.length_cons]
      omega),xs[i.val]) := by
  induction xs generalizing a with
  | nil => simp [pathEdges]
  | cons b xs ih =>
    constructor
    · intro h
      change e ∈ (a,b) :: pathEdges b xs at h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨⟨0,by simp⟩,rfl⟩
      · obtain ⟨i,hi⟩ := (ih b).mp h
        exact ⟨⟨i.val+1,by simp only [List.length_cons]; exact Nat.succ_lt_succ i.isLt⟩,hi⟩
    · rintro ⟨i,hi⟩
      change e ∈ (a,b) :: pathEdges b xs
      cases h : i.val with
      | zero =>
        exact List.mem_cons.mpr (Or.inl (by simpa [h] using hi))
      | succ j =>
        have hj : j < xs.length := by
          have hBound : i.val < xs.length+1 := i.isLt
          rw [h] at hBound
          omega
        refine List.mem_cons_of_mem _ ((ih b).mpr ⟨⟨j,hj⟩,?_⟩)
        simpa [h,List.getElem_cons_succ] using hi

private theorem pathEdges_closed_fst (a b : Fin n) (xs : List (Fin n)) :
    (pathEdges a (xs ++ [b])).map Prod.fst = a :: xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons c xs ih => simp [pathEdges,ih]

private theorem cycleEdges_eq_closed_path (a : Fin n) (xs : List (Fin n))
    (hSimple : (a :: xs).Nodup) (hLength : 2 ≤ (a :: xs).length) :
    (ParentJournal.Trace.ofCycle (a :: xs) hSimple hLength).edges =
      (pathEdges a (xs ++ [a])).toFinset := by
  ext e
  rw [ParentJournal.Trace.mem_ofCycle_edges,List.mem_toFinset,pathEdges_mem]
  have hLengthEq : (xs ++ [a]).length = (a :: xs).length := by simp
  have hLabel (i : Fin (a :: xs).length) :
      (a :: (xs ++ [a]))[i.val]'(by have h := i.isLt; simp [List.length_cons] at h ⊢) =
        (a :: xs)[i.val] := by
    have hi := i.isLt
    change ((a :: xs) ++ [a])[i.val]'(by simp) = (a :: xs)[i.val]
    exact List.getElem_append_left hi
  have hNext (i : Fin (a :: xs).length) :
      (xs ++ [a])[i.val]'(i.isLt.trans_eq hLengthEq.symm) = (a :: xs)[(finRotate _ i).val] := by
    have hRot := rotate_val i
    have hLen : (a :: xs).length = xs.length+1 := rfl
    by_cases hi : i.val < xs.length
    · have hStep : (finRotate _ i).val = i.val+1 := by
        rw [hRot]
        exact Nat.mod_eq_of_lt (Nat.succ_lt_succ hi)
      rw [List.getElem_append_left hi]
      simp only [hStep,List.getElem_cons_succ]
    · have hLast : i.val = xs.length := by have h := i.isLt; simp only [List.length_cons] at h; omega
      have hStep : (finRotate _ i).val = 0 := by
        calc
          _ = (i.val+1)%(a :: xs).length := hRot
          _ = (a :: xs).length%(a :: xs).length := congrArg (fun k => k%(a :: xs).length)
            (show i.val+1 = (a :: xs).length from congrArg (·+1) hLast)
          _ = 0 := Nat.mod_self _
      rw [List.getElem_append_right (by omega)]
      simp only [hLast,Nat.sub_self,hStep,List.getElem_cons_zero]
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨Fin.cast hLengthEq.symm i,?_⟩
    change e = ((a :: (xs ++ [a]))[i.val]'(by have h := i.isLt; simp [List.length_cons] at h ⊢),
      (xs ++ [a])[i.val]'(i.isLt.trans_eq hLengthEq.symm))
    rw [hLabel,hNext]
    exact hi
  · rintro ⟨j,hj⟩
    let i := Fin.cast hLengthEq j
    refine ⟨i,?_⟩
    rw [← hLabel,← hNext]
    exact hj

theorem cycle_winding_eq_pathWeight (P : Input n) (a : Fin n) (xs : List (Fin n))
    (hSimple : (a :: xs).Nodup) (hLength : 2 ≤ (a :: xs).length) (z : Point) :
    (ParentJournal.Trace.ofCycle (a :: xs) hSimple hLength).winding P z =
      pathWeight (fun b c => edgeWeight (P.pt b) (P.pt c) z) a (xs ++ [a]) := by
  have hMap : ((pathEdges a (xs ++ [a])).map Prod.fst).Nodup :=
    (pathEdges_closed_fst a a xs).symm ▸ hSimple
  have hEdges : (pathEdges a (xs ++ [a])).Nodup := List.Nodup.of_map Prod.fst hMap
  rw [Trace.winding,cycleEdges_eq_closed_path,pathWeight_eq_edgeSum,← List.sum_toFinset _ hEdges]

private theorem endPoint_snoc (a b : Fin n) (xs : List (Fin n)) : endPoint a (xs ++ [b]) = b := by
  rw [endPoint_append]
  rfl

theorem pathWeight_reverse (w : EdgeWeight n) (hw : w.reverses) (a b : Fin n) (xs : List (Fin n)) :
    pathWeight w b (xs.reverse ++ [a]) = -pathWeight w a (xs ++ [b]) := by
  induction xs generalizing a b with
  | nil => simpa [pathWeight] using hw a b
  | cons c xs ih =>
    rw [List.reverse_cons,pathWeight_append,endPoint_snoc,ih c b]
    simp only [List.cons_append,pathWeight,add_zero]
    rw [hw a c]
    omega

def counterclockwiseLoop (left right : Fin n) (lower upper : List (Fin n)) : List (Fin n) :=
  left :: ((lower ++ [right]) ++ upper.reverse)

theorem counterclockwiseLoop_winding (P : Input n) (left right : Fin n) (lower upper : List (Fin n))
    (hSimple : (counterclockwiseLoop left right lower upper).Nodup)
    (hLength : 2 ≤ (counterclockwiseLoop left right lower upper).length)
    (hX : Function.Injective fun i => (P.pt i).1) (z : Point) :
    let w : EdgeWeight n := fun a b => edgeWeight (P.pt a) (P.pt b) z
    (ParentJournal.Trace.ofCycle (counterclockwiseLoop left right lower upper) hSimple hLength).winding P z =
      pathWeight w left (lower ++ [right])-pathWeight w left (upper ++ [right]) := by
  let w : EdgeWeight n := fun a b => edgeWeight (P.pt a) (P.pt b) z
  have hw : w.reverses := by
    intro a b
    by_cases h : a = b
    · subst b
      unfold w edgeWeight
      split <;> simp
    · exact edgeWeight_reversed (fun he => h (hX he.symm)) z
  calc
    _ = pathWeight w left (((lower ++ [right]) ++ upper.reverse) ++ [left]) :=
      cycle_winding_eq_pathWeight P left _ hSimple hLength z
    _ = _ := by
      change _ = pathWeight w left (lower ++ [right])-pathWeight w left (upper ++ [right])
      rw [List.append_assoc,pathWeight_append,endPoint_snoc,pathWeight_reverse w hw left right upper]
      omega

end

end ConvexLean.PolygonVisibility.MonotoneTriangulation
