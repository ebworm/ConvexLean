import ConvexLean.PolygonMonotoneReadPiece

/-! Boundary-chain readers charge the vertices they visit, independently
of the larger fuel bound used to rule out malformed cycles. -/

namespace ConvexLean.PolygonVisibility.MonotoneStatus

noncomputable section

variable {n : ℕ}

theorem readRising_steps_length (P : Input n) (next : Equiv.Perm (Fin n)) (fuel : ℕ) (a : Fin n) :
    let result := readRising P next fuel a
    result.steps ≤ 20*result.out.length+12 := by
  induction fuel generalizing a with
  | zero => simp [readRising]
  | succ fuel ih =>
    by_cases hRise : (P.pt a).1 < (P.pt (next a)).1
    · have hTail := ih (next a)
      simp only [readRising,ite_eq_left hRise,List.length_cons,Nat.mul_succ]
      omega
    · simp [readRising,hRise]

theorem prepareMonotonePiece_steps_of_some (P : Input n) (next : Equiv.Perm (Fin n)) (left : Fin n)
    {piece : MonotoneTriangulation.Piece n} (h : (prepareMonotonePiece P next left).out = some piece) :
    (prepareMonotonePiece P next left).steps ≤ 32*piece.mass+100 := by
  let lower := readRising P next n left
  let upper := readRising P next.symm n left
  have hLower := readRising_steps_length P next n left
  have hUpper := readRising_steps_length P next.symm n left
  change (lower.out.getLast?.bind fun right => if upper.out.getLast? = some right then
    some ⟨left,right,lower.out.dropLast,upper.out.dropLast⟩ else none) = some piece at h
  cases hLast : lower.out.getLast? with
  | none => simp [hLast] at h
  | some right =>
    by_cases hSame : upper.out.getLast? = some right
    · simp only [hLast,Option.bind_some,ite_eq_left hSame,Option.some.injEq] at h
      subst piece
      have hLowerPos := List.length_pos_of_mem (List.mem_of_getLast? hLast)
      have hUpperPos := List.length_pos_of_mem (List.mem_of_getLast? hSame)
      change lower.steps ≤ 20*lower.out.length+12 at hLower
      change upper.steps ≤ 20*upper.out.length+12 at hUpper
      change lower.steps+upper.steps+12*(lower.out.length+upper.out.length)+12 ≤
        32*(lower.out.dropLast.length+upper.out.dropLast.length)+100
      rw [List.length_dropLast,List.length_dropLast]
      omega
    · simp [hLast,hSame] at h

end

end ConvexLean.PolygonVisibility.MonotoneStatus
