import ConvexLean.AreaBoundaryClosure

/-! Affine bounds that meet at a domain endpoint represent an empty
slice when extended beyond the active interval. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

theorem affine_lt_before_meeting (a b : AffineLine) {start inside : ℝ}
    (hAfter : start < inside) (hMeet : a.eval start = b.eval start)
    (hWidth : a.eval inside < b.eval inside) : ∀ y < start, b.eval y < a.eval y := by
  have hDelta (y : ℝ) : b.eval y - a.eval y = (b.slope - a.slope) * (y - start) := by
    unfold AffineLine.eval at hMeet ⊢
    linear_combination -hMeet
  have hPositive : 0 < b.slope - a.slope := by
    have hProd : 0 < (b.slope - a.slope) * (inside - start) := by rw [← hDelta]; exact sub_pos.mpr hWidth
    exact pos_of_mul_pos_left hProd (sub_nonneg.mpr hAfter.le)
  intro y hy
  apply sub_neg.mp
  rw [hDelta]
  exact mul_neg_of_pos_of_neg hPositive (sub_neg.mpr hy)

theorem affine_lt_after_meeting (a b : AffineLine) {finish inside : ℝ}
    (hBefore : inside < finish) (hMeet : a.eval finish = b.eval finish)
    (hWidth : a.eval inside < b.eval inside) : ∀ y > finish, b.eval y < a.eval y := by
  have hDelta (y : ℝ) : b.eval y - a.eval y = (a.slope - b.slope) * (finish - y) := by
    unfold AffineLine.eval at hMeet ⊢
    linear_combination -hMeet
  have hPositive : 0 < a.slope - b.slope := by
    have hProd : 0 < (a.slope - b.slope) * (finish - inside) := by rw [← hDelta]; exact sub_pos.mpr hWidth
    exact pos_of_mul_pos_left hProd (sub_nonneg.mpr hBefore.le)
  intro y hy
  apply sub_neg.mp
  rw [hDelta]
  exact mul_neg_of_pos_of_neg hPositive (sub_neg.mpr hy)

theorem boundary_disjoint_bounds {V : Type*} (p : BoundaryPiece V) (west east : BoundaryLimit V)
    (hw : p.west = some west) (he : p.east = some east) (x y : ℝ) (hOutside : east.line.eval y < west.line.eval y) :
    ¬ p.allows y x := by
  intro h
  have hLo : west.line.eval y ≤ x := by simpa [BoundaryPiece.westAllows, hw] using h.2.1
  have hHi : x ≤ east.line.eval y := by simpa [BoundaryPiece.eastAllows, he] using h.2.2
  exact hOutside.not_ge (hLo.trans hHi)

end ConvexLean.AreaEnvelope
