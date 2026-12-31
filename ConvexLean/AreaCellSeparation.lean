import ConvexLean.AreaCellBands

/-! Distinct optimizer cells can share only boundary points. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

theorem HalfPlane.strict_of_mem_interior (h : HalfPlane) (hn : h.x ≠ 0 ∨ h.y ≠ 0) {q : Point}
    (hq : q ∈ interior {p | h.Holds p}) : h.x * q.1 + h.y * q.2 < h.limit := by
  have hLe : h.x * q.1 + h.y * q.2 ≤ h.limit := interior_subset hq
  apply hLe.lt_of_ne
  intro hEq
  obtain ⟨e, he, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior q hq
  let bound := max |h.x| |h.y|
  have hBound : 0 ≤ bound := (abs_nonneg h.x).trans (le_max_left _ _)
  let t := e / (2 * (bound + 1))
  have ht : 0 < t := div_pos he (mul_pos (by norm_num) (by linarith))
  have hScale : t * (bound + 1) = e / 2 := by
    have hNe : bound + 1 ≠ 0 := by linarith
    dsimp only [t]
    field_simp [hNe] <;> ring
  have hDisp (x : ℝ) (hx : |x| ≤ bound) : |t * x| < e := by
    rw [abs_mul, abs_of_pos ht]
    calc
      t * |x| ≤ t * (bound + 1) := mul_le_mul_of_nonneg_left (hx.trans (by linarith)) ht.le
      _ = e / 2 := hScale
      _ < e := half_lt_self he
  let q' : Point := (q.1 + t * h.x, q.2 + t * h.y)
  have hq' : q' ∈ Metric.ball q e := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    change |q.1 + t * h.x - q.1| < e ∧ |q.2 + t * h.y - q.2| < e
    rw [add_sub_cancel_left, add_sub_cancel_left]
    exact ⟨hDisp h.x (le_max_left _ _), hDisp h.y (le_max_right _ _)⟩
  have hCap : h.x * q'.1 + h.y * q'.2 ≤ h.limit := interior_subset (hBall hq')
  have hSquare : 0 < h.x ^ 2 + h.y ^ 2 :=
    hn.elim (fun hx => add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _))
      (fun hy => add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy))
  have hStep : h.x * q'.1 + h.y * q'.2 = h.x * q.1 + h.y * q.2 + t * (h.x ^ 2 + h.y ^ 2) := by
    dsimp only [q']
    ring
  exact (hCap.not_gt (by rw [hStep, hEq]; exact lt_add_of_pos_right _ (mul_pos ht hSquare)))

theorem value_strict_inside_cell {R : Set Point} {S : Set Lift} {u v : Lift}
    (hSlope : u.1 ≠ v.1) (hv : v ∈ S) {q : Point} (hq : q ∈ interior (Cell R S u)) :
    value q v < value q u := by
  let h := neighborHalfPlane u v
  have hNotZero : h.x ≠ 0 ∨ h.y ≠ 0 := by
    by_contra! hZ
    have hx : v.1.1 - u.1.1 = 0 := hZ.1
    have hy : v.1.2 - u.1.2 = 0 := hZ.2
    exact hSlope (Prod.ext (sub_eq_zero.mp hx).symm (sub_eq_zero.mp hy).symm)
  have hSub : Cell R S u ⊆ {p | h.Holds p} :=
    fun p hp => (neighborHalfPlane_holds u v p).mpr (hp.2 v hv)
  have hStrict := h.strict_of_mem_interior hNotZero (interior_mono hSub hq)
  change (v.1.1 - u.1.1) * q.1 + (v.1.2 - u.1.2) * q.2 < u.2 - v.2 at hStrict
  unfold value
  nlinarith only [hStrict]

theorem interior_cell_disjoint_cell {R : Set Point} {S : Set Lift} {u v : Lift}
    (hSlope : u.1 ≠ v.1) (hu : u ∈ S) (hv : v ∈ S) :
    Disjoint (interior (Cell R S u)) (Cell R S v) := by
  rw [Set.disjoint_left]
  intro q hU hV
  exact (value_strict_inside_cell hSlope hv hU).not_ge (hV.2 u hu)

end ConvexLean.AreaEnvelope
