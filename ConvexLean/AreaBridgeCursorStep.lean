import ConvexLean.AreaBoundaryHit

/-! A merge step seeks both child boundary rows at the current ordinate
and computes their first possible change along the bridge line. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)

structure BridgeCursorStep (n : Nat) where
  rows : Array (List (BoundaryPiece (Fin n)))
  active : Option (BoundaryPiece (Fin n) × BoundaryPiece (Fin n))
  endsAt : Option ℝ

private def finishBridgeCursor {n : Nat} (bridge : AffineLine) (rows : Array (List (BoundaryPiece (Fin n)))) :
    Option (BoundaryPiece (Fin n)) → Option (BoundaryPiece (Fin n)) → Counted (BridgeCursorStep n)
  | some west, some east =>
    let hit := bridgeNextEvent west east bridge
    ⟨⟨rows, some (west, east), hit.out⟩, hit.steps + 24⟩
  | _, _ => ⟨⟨rows, none, none⟩, 24⟩

private theorem finishBridgeCursor_work {n : Nat} (bridge : AffineLine) (rows : Array (List (BoundaryPiece (Fin n))))
    (west east : Option (BoundaryPiece (Fin n))) :
    (finishBridgeCursor bridge rows west east).out.rows = rows ∧
      (finishBridgeCursor bridge rows west east).steps ≤ 136 := by
  cases west <;> cases east <;> simp [finishBridgeCursor, bridgeNextEvent, BoundaryPiece.bridgeExit]

private theorem finishBridgeCursor_active {n : Nat} (bridge : AffineLine) (rows : Array (List (BoundaryPiece (Fin n))))
    (west east : Option (BoundaryPiece (Fin n))) :
    (finishBridgeCursor bridge rows west east).out.active = (west.bind fun p => east.map fun q => (p, q)) := by
  cases west <;> cases east <;> rfl

private theorem finishBridgeCursor_end {n : Nat} (bridge : AffineLine) (rows : Array (List (BoundaryPiece (Fin n))))
    (p q : Option (BoundaryPiece (Fin n))) {west east : BoundaryPiece (Fin n)}
    (hActive : (finishBridgeCursor bridge rows p q).out.active = some (west, east)) :
    (finishBridgeCursor bridge rows p q).out.endsAt = (bridgeNextEvent west east bridge).out := by
  cases p <;> cases q <;> simp only [finishBridgeCursor, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hActive ⊢
  rw [hActive.1, hActive.2]

def advanceBridgeCursor {n : Nat} (y : ℝ) (bridge : AffineLine) (left right : Fin n)
    (rows : Array (List (BoundaryPiece (Fin n)))) : Counted (BridgeCursorStep n) :=
  let a := seekBoundary y left rows
  let b := seekBoundary y right a.out
  let result := finishBridgeCursor bridge b.out (b.out.getD left.val []).head? (b.out.getD right.val []).head?
  ⟨result.out, a.steps + b.steps + result.steps⟩

theorem advanceBridgeCursor_work {n : Nat} (y : ℝ) (bridge : AffineLine) (left right : Fin n)
    (rows : Array (List (BoundaryPiece (Fin n)))) (hSize : rows.size = n) :
    let result := advanceBridgeCursor y bridge left right rows
    result.out.rows.size = n ∧ result.steps + 12 * boundaryWork n result.out.rows ≤ 12 * boundaryWork n rows + 184 := by
  let a := seekBoundary y left rows
  let b := seekBoundary y right a.out
  have hA : a.out.size = n := (seekBoundary_size y left rows).trans hSize
  have hB : b.out.size = n := (seekBoundary_size y right a.out).trans hA
  have hWorkA : a.steps + 12 * boundaryWork n a.out = 12 * boundaryWork n rows + 24 :=
    seekBoundary_work y left rows hSize
  have hWorkB : b.steps + 12 * boundaryWork n b.out = 12 * boundaryWork n a.out + 24 :=
    seekBoundary_work y right a.out hA
  let result := finishBridgeCursor bridge b.out (b.out.getD left.val []).head? (b.out.getD right.val []).head?
  obtain ⟨hRows, hCost⟩ := finishBridgeCursor_work bridge b.out (b.out.getD left.val []).head? (b.out.getD right.val []).head?
  change result.out.rows = b.out at hRows
  change result.steps ≤ 136 at hCost
  change result.out.rows.size = n ∧ a.steps + b.steps + result.steps + 12 * boundaryWork n result.out.rows ≤ _
  rw [hRows]
  exact ⟨hB, by omega⟩

theorem advanceBridgeCursor_active {n : Nat} (y : ℝ) (bridge : AffineLine) (left right : Fin n)
    (rows : Array (List (BoundaryPiece (Fin n)))) (hSize : rows.size = n) (hSides : left ≠ right) :
    (advanceBridgeCursor y bridge left right rows).out.active =
      ((advanceBoundary y (rows.getD left.val [])).out.head?).bind (fun west =>
        ((advanceBoundary y (rows.getD right.val [])).out.head?).map fun east => (west, east)) := by
  let a := seekBoundary y left rows
  let b := seekBoundary y right a.out
  have hA : a.out.size = n := (seekBoundary_size y left rows).trans hSize
  have hWest : b.out.getD left.val [] = (advanceBoundary y (rows.getD left.val [])).out := by
    change (seekBoundary y right a.out).out.getD left.val [] = _
    rw [seekBoundary_lookup y right left a.out hA, ite_eq_right hSides]
    exact (seekBoundary_lookup y left left rows hSize).trans (ite_eq_left rfl)
  have hEast : b.out.getD right.val [] = (advanceBoundary y (rows.getD right.val [])).out := by
    change (seekBoundary y right a.out).out.getD right.val [] = _
    rw [seekBoundary_lookup y right right a.out hA, ite_eq_left rfl]
    rw [show a.out.getD right.val [] = rows.getD right.val [] from
      (seekBoundary_lookup y left right rows hSize).trans (ite_eq_right (Ne.symm hSides))]
  change (finishBridgeCursor bridge b.out (b.out.getD left.val []).head? (b.out.getD right.val []).head?).out.active = _
  rw [finishBridgeCursor_active, hWest, hEast]

theorem advanceBridgeCursor_event {n : Nat} (start : ℝ) (bridge : AffineLine) (left right : Fin n)
    (rows : Array (List (BoundaryPiece (Fin n)))) {west east : BoundaryPiece (Fin n)}
    (hActive : (advanceBridgeCursor start bridge left right rows).out.active = some (west, east))
    (hWest : west.allows start (bridge.eval start)) (hEast : east.allows start (bridge.eval start))
    {y : ℝ} (hy : start ≤ y) :
    WithinEnd (advanceBridgeCursor start bridge left right rows).out.endsAt y ↔
      west.allows y (bridge.eval y) ∧ east.allows y (bridge.eval y) := by
  let a := seekBoundary start left rows
  let b := seekBoundary start right a.out
  have hEnd : (advanceBridgeCursor start bridge left right rows).out.endsAt = (bridgeNextEvent west east bridge).out :=
    finishBridgeCursor_end bridge b.out (b.out.getD left.val []).head? (b.out.getD right.val []).head? hActive
  rw [hEnd]
  exact (bridgeNextEvent_verified west east bridge hWest hEast).1 y hy

end ConvexLean.AreaEnvelope
