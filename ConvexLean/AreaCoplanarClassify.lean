import ConvexLean.AreaCoplanarWrites

/-! Classify planar lift batches using their first three projected sites. -/
namespace ConvexLean.AreaEnvelope

noncomputable section

private theorem plane_unique (first second : LiftPlane) (u v w : Lift)
    (hTurn : orient u.1 v.1 w.1 ≠ 0)
    (hFirst : first.Contains u ∧ first.Contains v ∧ first.Contains w)
    (hSecond : second.Contains u ∧ second.Contains v ∧ second.Contains w) : first = second := by
  obtain ⟨hu, hv, hw⟩ := hFirst
  obtain ⟨gu, gv, gw⟩ := hSecond
  have eU := hu.symm.trans gu
  have eV := hv.symm.trans gv
  have eW := hw.symm.trans gw
  unfold LiftPlane.height at eU eV eW
  have hx : (first.xCoeff - second.xCoeff) * orient u.1 v.1 w.1 = 0 := by
    unfold orient
    linear_combination (w.1.2 - u.1.2) * (eV - eU) - (v.1.2 - u.1.2) * (eW - eU)
  have hy : (first.yCoeff - second.yCoeff) * orient u.1 v.1 w.1 = 0 := by
    unfold orient
    linear_combination (v.1.1 - u.1.1) * (eW - eU) - (w.1.1 - u.1.1) * (eV - eU)
  have heX := sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hTurn)
  have heY := sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_right hTurn)
  have heZ : first.offset = second.offset := by rw [heX, heY] at eU; linarith only [eU]
  cases first
  cases second
  congr

open Cost (Counted)

def classifyPlane (u v w : Lift) (remaining : List Lift) : Counted (Option LiftPlane) :=
  if orient u.1 v.1 w.1 = 0 then ⟨none, 16⟩ else
    let plane := throughLifts u v w
    let checked := testPlane plane remaining
    ⟨if checked.out then some plane else none, checked.steps + 40⟩

theorem classifyPlane_verified (u v w : Lift) (remaining : List Lift) (hTurn : orient u.1 v.1 w.1 ≠ 0) :
    let result := classifyPlane u v w remaining
    (match result.out with
      | none => ¬ ∃ plane : LiftPlane, ∀ z ∈ u :: v :: w :: remaining, plane.Contains z
      | some plane => ∀ z ∈ u :: v :: w :: remaining, plane.Contains z) ∧
    result.steps ≤ 32 * remaining.length + 44 := by
  let plane := throughLifts u v w
  have hAnchors := throughLifts_anchors u v w hTurn
  have h := testPlane_spec plane remaining
  constructor
  · change (match (classifyPlane u v w remaining).out with | none => _ | some p => _)
    simp only [classifyPlane, ite_eq_right hTurn]
    change (match (if (testPlane plane remaining).out then some plane else none) with | none => _ | some p => _)
    by_cases ht : (testPlane plane remaining).out = true
    · rw [ite_eq_left ht]
      simp only [List.forall_mem_cons]
      exact ⟨hAnchors.1, hAnchors.2.1, hAnchors.2.2, h.1.mp ht⟩
    · rw [ite_eq_right ht]
      rintro ⟨other, ho⟩
      simp only [List.forall_mem_cons] at ho
      have he := plane_unique other plane u v w hTurn ⟨ho.1, ho.2.1, ho.2.2.1⟩ hAnchors
      apply ht
      exact h.1.mpr (he ▸ ho.2.2.2)
  · simp only [classifyPlane, ite_eq_right hTurn]
    exact Nat.add_le_add_right h.2 40

end
end ConvexLean.AreaEnvelope
