import ConvexLean.PolygonCoordinateBoundary
import ConvexLean.PolygonCanonicalBoundary
import ConvexLean.PolygonTriangulationDiagonal
import ConvexLean.CoordinateFastShear

/-! Determine the correct boundary direction by a charged shear, a scan
for the leftmost vertex, and one turn test. The region construction is used
only in the correctness proof of the direction test. -/

namespace ConvexLean.PolygonVisibility

open Cost (Counted)
open PolygonWinding (rotate_val)

noncomputable section

variable {n : ℕ}

private def scanBoundaryLeftmost (P : Input n) (best : Fin n) : List (Fin n) → Counted (Fin n)
  | [] => ⟨best,4⟩
  | i :: rest =>
    let chosen := if (P.pt i).1 < (P.pt best).1 then i else best
    let result := scanBoundaryLeftmost P chosen rest
    ⟨result.out,result.steps+16⟩

private theorem scanBoundaryLeftmost_verified (P : Input n) (xs : List (Fin n)) (best : Fin n) :
    let result := scanBoundaryLeftmost P best xs
    (P.pt result.out).1 ≤ (P.pt best).1 ∧ (∀ i ∈ xs, (P.pt result.out).1 ≤ (P.pt i).1) ∧
      result.steps = 16*xs.length+4 := by
  induction xs generalizing best with
  | nil => simp [scanBoundaryLeftmost]
  | cons i rest ih =>
    by_cases h : (P.pt i).1 < (P.pt best).1
    · obtain ⟨hBest,hRest,hSteps⟩ := ih i
      simp only [scanBoundaryLeftmost,ite_eq_left h]
      refine ⟨hBest.trans h.le,fun j hj => ?_,by rw [hSteps,List.length_cons]; omega⟩
      rcases List.mem_cons.mp hj with rfl | hm
      · exact hBest
      · exact hRest j hm
    · obtain ⟨hBest,hRest,hSteps⟩ := ih best
      simp only [scanBoundaryLeftmost,ite_eq_right h]
      refine ⟨hBest,fun j hj => ?_,by rw [hSteps,List.length_cons]; omega⟩
      rcases List.mem_cons.mp hj with rfl | hm
      · exact hBest.trans (le_of_not_gt h)
      · exact hRest j hm

variable [NeZero n]

private def orientationTurn (P : Input n) (p : Fin n) : ℝ :=
  orient (P.pt ((polygonLabelCycle n).symm p)) (P.pt p) (P.pt (polygonLabelCycle n p))

def coordinateBoundaryOrder (P : Input n) (hn : 3 ≤ n) : Counted (Equiv.Perm (Fin n)) :=
  let geometry := CoordinateFastShear.run P
  let left := scanBoundaryLeftmost geometry.out ⟨0,by omega⟩ (List.finRange n)
  let labels := if 0 < orientationTurn geometry.out left.out then Equiv.refl (Fin n) else Fin.revPerm
  ⟨labels,geometry.steps+left.steps+8*n+32⟩

private theorem labelCycle_rev (hn : 1 < n) (i : Fin n) :
    polygonLabelCycle n (polygonLabelCycle n i).rev = i.rev := by
  have hCycle : polygonLabelCycle n = finRotate n := by
    apply Equiv.ext
    intro j
    apply Fin.ext
    rw [rotate_val]
    change (j + (1 : Fin n)).val = _
    simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hn]
  rw [hCycle]
  have hi := i.isLt
  apply Fin.ext
  rw [rotate_val,Fin.val_rev,Fin.val_rev,rotate_val]
  by_cases h : i.val+1 < n
  · rw [Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [show i.val+1 = n by omega,Nat.mod_self,show n-(0+1)+1 = n by omega,Nat.mod_self,Nat.sub_self]

private theorem orientationTurn_reverse (P : Input n) (hn : 1 < n) (p : Fin n) :
    orientationTurn (boundaryInput P Fin.revPerm) p.rev = -orientationTurn P p := by
  let C := polygonLabelCycle n
  have hNext : C p.rev = (C.symm p).rev := by
    simpa only [C,Equiv.apply_symm_apply] using labelCycle_rev hn (C.symm p)
  have hPrev : C.symm p.rev = (C p).rev := C.injective (by
    rw [Equiv.apply_symm_apply]
    exact (labelCycle_rev hn p).symm)
  change orient (P.pt (C.symm p.rev).rev) (P.pt p.rev.rev) (P.pt (C p.rev).rev) =
    -orient (P.pt (C.symm p)) (P.pt p) (P.pt (C p))
  rw [hNext,hPrev,Fin.rev_rev,Fin.rev_rev,Fin.rev_rev,
    orient_cycle (P.pt (C p)) (P.pt p) (P.pt (C.symm p)),orient_swap_last (P.pt p),
    ← orient_cycle (P.pt (C.symm p)) (P.pt p) (P.pt (C p))]

theorem coordinateBoundaryOrder_verified {P : Input n} (hn : 3 ≤ n)
    (hGP : Projection.GeneralPosition P) (hSimple : SimpleCoordinateBoundary P) :
    let run := coordinateBoundaryOrder P hn
    Nonempty (LoopRegion (boundaryInput P run.out) (coordinatePolygonRegion P hn)) ∧
      run.steps ≤ 150*(n.log2+2)*(n+1)+24*n+36 := by
  let geometry := CoordinateFastShear.run P
  let left := scanBoundaryLeftmost geometry.out ⟨0,by omega⟩ (List.finRange n)
  let p := left.out
  obtain ⟨_,hScan,hCount⟩ := scanBoundaryLeftmost_verified geometry.out (List.finRange n) ⟨0,by omega⟩
  have hX : Function.Injective fun i => (geometry.out.pt i).1 :=
    (CoordinateFastShear.run_out P).symm ▸ sheared_x_injective P
  have hMin (i : Fin n) (hi : i ≠ p) : (geometry.out.pt p).1 < (geometry.out.pt i).1 :=
    lt_of_le_of_ne (hScan i (List.mem_finRange i)) (fun he => hi (hX he.symm))
  have hNormGP : Projection.GeneralPosition geometry.out :=
    (CoordinateFastShear.run_out P).symm ▸ (generalPosition_sheared_iff P).mpr hGP
  obtain ⟨labels,hLabels,⟨model⟩⟩ := simpleCoordinateBoundary_loopRegion hn hGP hSimple
  have hCoordinates (i : Fin n) : (boundaryInput geometry.out labels).pt i =
      shear (shearCoefficient P) ((boundaryInput P labels).pt i) := by
    rw [boundaryInput_pt,boundaryInput_pt,CoordinateFastShear.run_out]
    rfl
  let normalized := model.mapShear (shearCoefficient P) hCoordinates
  let index := labels.symm p
  have hLocalMin (i : Fin n) (hi : i ≠ index) :
      ((boundaryInput geometry.out labels).pt index).1 < ((boundaryInput geometry.out labels).pt i).1 := by
    simp only [boundaryInput_pt,index,Equiv.apply_symm_apply]
    exact hMin (labels i) fun he => hi (labels.injective (by rw [he,Equiv.apply_symm_apply]))
  have hCCW : 0 < orientationTurn (boundaryInput geometry.out labels) index := by
    have hTurn := normalized.boundary.leftmost_turn normalized.left (boundaryInput_generalPosition hNormGP labels)
      normalized.compact index hLocalMin
    rwa [normalized.next_eq_polygonLabelCycle (by omega)] at hTurn
  have hBound : (coordinateBoundaryOrder P hn).steps ≤ 150*(n.log2+2)*(n+1)+24*n+36 := by
    have hGeo : geometry.steps ≤ 150*(n.log2+2)*(n+1) := CoordinateFastShear.run_steps P
    change geometry.steps+left.steps+8*n+32 ≤ _
    change left.steps = 16*(List.finRange n).length+4 at hCount
    rw [hCount,List.length_finRange]
    omega
  refine ⟨?_,hBound⟩
  have hOrder : (coordinateBoundaryOrder P hn).out = labels := by
    change (if 0 < orientationTurn geometry.out p then Equiv.refl (Fin n) else Fin.revPerm) = labels
    rcases hLabels with rfl | rfl
    · have hPos : 0 < orientationTurn geometry.out p := hCCW
      exact ite_eq_left hPos
    · have hNeg : 0 < -orientationTurn geometry.out p := by
        have h := orientationTurn_reverse geometry.out (by omega) p
        exact h ▸ hCCW
      exact ite_eq_right (by linarith)
  exact hOrder.symm ▸ ⟨model⟩

end
end ConvexLean.PolygonVisibility
