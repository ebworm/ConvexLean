import ConvexLean.AreaBoundaryHit

/-! A finite stop is an existing ordinate cap or an actual hit on a
labelled lateral boundary. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

private theorem earlierEnd_reason (a b : Option ℝ) (y : ℝ) (h : earlierEnd a b = some y) :
    a = some y ∨ b = some y := by
  cases a with
  | none => exact Or.inr h
  | some lo =>
    cases b with
    | none => exact Or.inl h
    | some hi =>
      change some (min lo hi) = some y at h
      rcases le_total lo hi with hLo | hHi
      · exact Or.inl (by rwa [min_eq_left hLo] at h)
      · exact Or.inr (by rwa [min_eq_right hHi] at h)

private theorem exitTime_hit (a b : AffineLine) (y : ℝ) (h : a.exitTime b = some y) : a.eval y = b.eval y := by
  by_cases hs : b.slope < a.slope
  · have hy : (b.intercept - a.intercept) / (a.slope - b.slope) = y := by
      simpa only [AffineLine.exitTime, ite_eq_left hs, Option.some.injEq] using h
    have hMul := (eq_div_iff (sub_pos.mpr hs).ne').mp hy.symm
    unfold AffineLine.eval
    linear_combination hMul
  · simp [AffineLine.exitTime, hs] at h

def BoundaryPiece.SideHit {V : Type*} (p : BoundaryPiece V) (line : AffineLine) (y : ℝ) : Prop :=
  ∃ bound, (p.west = some bound ∨ p.east = some bound) ∧ bound.line.eval y = line.eval y

private theorem bridgeExit_reason {V : Type*} (p : BoundaryPiece V) (line : AffineLine) (y : ℝ)
    (h : (p.bridgeExit line).out = some y) : p.endsAt = some y ∨ p.SideHit line y := by
  change earlierEnd p.endsAt (earlierEnd (p.west.bind (fun bound => bound.line.exitTime line))
    (p.east.bind (fun bound => line.exitTime bound.line))) = some y at h
  rcases earlierEnd_reason _ _ _ h with hCap | hHit
  · exact Or.inl hCap
  · apply Or.inr
    rcases earlierEnd_reason _ _ _ hHit with hWest | hEast
    · cases he : p.west with
      | none => simp [he] at hWest
      | some bound =>
        have h : bound.line.exitTime line = some y := by simpa only [he, Option.bind_some] using hWest
        exact ⟨bound, Or.inl he, exitTime_hit bound.line line y h⟩
    · cases he : p.east with
      | none => simp [he] at hEast
      | some bound =>
        have h : line.exitTime bound.line = some y := by simpa only [he, Option.bind_some] using hEast
        exact ⟨bound, Or.inr he, (exitTime_hit line bound.line y h).symm⟩

theorem bridgeNextEvent_reason {V : Type*} (a b : BoundaryPiece V) (line : AffineLine) (y : ℝ)
    (h : (bridgeNextEvent a b line).out = some y) :
    (a.endsAt = some y ∨ b.endsAt = some y) ∨ (a.SideHit line y ∨ b.SideHit line y) := by
  rcases earlierEnd_reason _ _ _ h with ha | hb
  · exact (bridgeExit_reason a line y ha).elim (fun he => Or.inl (Or.inl he)) (fun he => Or.inr (Or.inl he))
  · exact (bridgeExit_reason b line y hb).elim (fun he => Or.inl (Or.inr he)) (fun he => Or.inr (Or.inr he))

end ConvexLean.AreaEnvelope
