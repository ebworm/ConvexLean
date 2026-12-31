import ConvexLean.PolygonShear

/-! Choose a horizontal projection that exposes a nonterminal point of a polygonal cycle. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped Topology

noncomputable section

private def projectionMap (u v : ℝ) : Point →ₗ[ℝ] Point where
  toFun z := (u*z.1+v*z.2,-v*z.1+u*z.2)
  map_add' a b := by
    apply Prod.ext
    · change u*(a.1+b.1)+v*(a.2+b.2) = u*a.1+v*a.2+(u*b.1+v*b.2)
      ring
    · change -v*(a.1+b.1)+u*(a.2+b.2) = -v*a.1+u*a.2+(-v*b.1+u*b.2)
      ring
  map_smul' r a := by
    apply Prod.ext
    · change u*(r*a.1)+v*(r*a.2) = r*(u*a.1+v*a.2)
      ring
    · change -v*(r*a.1)+u*(r*a.2) = r*(-v*a.1+u*a.2)
      ring

private def projectionInverse (u v : ℝ) (z : Point) : Point :=
  ((u*z.1-v*z.2)/(u^2+v^2),(v*z.1+u*z.2)/(u^2+v^2))

private def projectionHomeomorph (u v : ℝ) (h : u^2+v^2 ≠ 0) : Point ≃ₜ Point where
  toFun := projectionMap u v
  invFun := projectionInverse u v
  left_inv z := by
    apply Prod.ext
    · change (u*(u*z.1+v*z.2)-v*(-v*z.1+u*z.2))/(u^2+v^2) = z.1
      apply (div_eq_iff h).mpr
      ring
    · change (v*(u*z.1+v*z.2)+u*(-v*z.1+u*z.2))/(u^2+v^2) = z.2
      apply (div_eq_iff h).mpr
      ring
  right_inv z := by
    apply Prod.ext
    · change u*((u*z.1-v*z.2)/(u^2+v^2))+v*((v*z.1+u*z.2)/(u^2+v^2)) = z.1
      field_simp [h] <;> ring
    · change -v*((u*z.1-v*z.2)/(u^2+v^2))+u*((v*z.1+u*z.2)/(u^2+v^2)) = z.2
      field_simp [h] <;> ring
  continuous_toFun := by
    change Continuous (fun z : Point => (u*z.1+v*z.2,-v*z.1+u*z.2))
    fun_prop
  continuous_invFun := by
    unfold projectionInverse
    simp only [div_eq_mul_inv]
    fun_prop

structure GeodesicChart where
  point : Point ≃ₜ Point
  linear : Point →ₗ[ℝ] Point
  agrees : ∀ z, linear z = point z

def GeodesicChart.transform {n : ℕ} (T : GeodesicChart) (P : Input n) : Input n where
  pt := T.point ∘ P.pt
  distinct := T.point.injective.comp P.distinct

theorem GeodesicChart.image_segment (T : GeodesicChart) (a b : Point) :
    T.point '' segment ℝ a b = segment ℝ (T.point a) (T.point b) := by
  have he : (T.point : Point → Point) = T.linear.toAffineMap := funext fun z => (T.agrees z).symm
  rw [he]
  exact _root_.image_segment ℝ T.linear.toAffineMap a b

theorem GeodesicChart.image_openSegment (T : GeodesicChart) (a b : Point) :
    T.point '' openSegment ℝ a b = openSegment ℝ (T.point a) (T.point b) := by
  have he : (T.point : Point → Point) = T.linear.toAffineMap := funext fun z => (T.agrees z).symm
  rw [he]
  exact _root_.image_openSegment ℝ T.linear.toAffineMap a b

private theorem small_shear_separates {n : ℕ} (P : Input n) {a b c : Fin n}
    (ha : (P.pt c).1 < (P.pt a).1) (hb : (P.pt c).1 < (P.pt b).1) :
    ∃ k : ℝ, Function.Injective (fun p => (shear k (P.pt p)).1) ∧
      (shear k (P.pt c)).1 < (shear k (P.pt a)).1 ∧
      (shear k (P.pt c)).1 < (shear k (P.pt b)).1 := by
  classical
  let bad := Finset.univ.image fun e : Fin n × Fin n =>
    ((P.pt e.2).1-(P.pt e.1).1)/((P.pt e.1).2-(P.pt e.2).2)
  let U : Set ℝ := {k | (shear k (P.pt c)).1 < (shear k (P.pt a)).1 ∧
      (shear k (P.pt c)).1 < (shear k (P.pt b)).1}
  have hf (v : Fin n) : Continuous (fun k : ℝ => (shear k (P.pt v)).1) := by
    unfold shear
    fun_prop
  have hOpen : IsOpen U := (isOpen_lt (hf c) (hf a)).inter (isOpen_lt (hf c) (hf b))
  have hZero : (0 : ℝ) ∈ U := by simpa [U,shear] using And.intro ha hb
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hZero)
  obtain ⟨k,hk,hGood⟩ := (Set.Ioo_infinite (show -ε < ε from by linarith)).exists_notMem_finset bad
  have hKnear : k ∈ Metric.ball (0 : ℝ) ε := by simpa [Metric.mem_ball,Real.dist_eq,abs_lt] using hk
  refine ⟨k,?_,(hBall hKnear).1,(hBall hKnear).2⟩
  intro i j he
  have hEq : (P.pt i).1+k*(P.pt i).2 = (P.pt j).1+k*(P.pt j).2 := he
  by_cases hY : (P.pt i).2 = (P.pt j).2
  · apply P.distinct
    exact Prod.ext (by linarith [hEq, congrArg (fun y : ℝ => k*y) hY]) hY
  · exfalso
    have he' : k = ((P.pt j).1-(P.pt i).1)/((P.pt i).2-(P.pt j).2) := by
      apply (eq_div_iff (sub_ne_zero.mpr hY)).mpr
      linear_combination hEq
    exact hGood (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,he'.symm⟩)

/-- A point off the terminal line can be put strictly to the left of both terminals. -/
theorem exists_geodesicChart {n : ℕ} (P : Input n) {a b c : Fin n}
    (hNoncollinear : orient (P.pt a) (P.pt b) (P.pt c) ≠ 0) :
    ∃ T : GeodesicChart,
      Function.Injective (fun p => ((T.transform P).pt p).1) ∧
      ((T.transform P).pt c).1 < ((T.transform P).pt a).1 ∧
      ((T.transform P).pt c).1 < ((T.transform P).pt b).1 := by
  let A := P.pt a
  let B := P.pt b
  let C := P.pt c
  let t : ℝ := if 0 < orient A B C then -1 else 1
  let u := -t*(B.2-A.2)
  let v := t*(B.1-A.1)
  have ht : t ≠ 0 := by unfold t; split <;> norm_num
  have hNeg : t*orient A B C < 0 := by
    by_cases h : 0 < orient A B C
    · simpa [t,h] using neg_neg_of_pos h
    · have h' : orient A B C < 0 := lt_of_le_of_ne (le_of_not_gt h) hNoncollinear
      simpa [t,h] using h'
  have hNorm : u^2+v^2 ≠ 0 := by
    intro h
    have hU : u = 0 := by
      by_contra hn
      linarith only [h,sq_pos_of_ne_zero hn,sq_nonneg v]
    have hV : v = 0 := by
      by_contra hn
      linarith only [h,sq_pos_of_ne_zero hn,sq_nonneg u]
    have hDy := (mul_eq_zero.mp hU).resolve_left (neg_ne_zero.mpr ht)
    have hDx := (mul_eq_zero.mp hV).resolve_left ht
    exact hNoncollinear (by change (B.1-A.1)*(C.2-A.2)-(B.2-A.2)*(C.1-A.1) = 0; rw [hDy,hDx]; ring)
  let chart₀ := projectionHomeomorph u v hNorm
  let Q : Input n := ⟨chart₀ ∘ P.pt,chart₀.injective.comp P.distinct⟩
  have ha : (Q.pt c).1 < (Q.pt a).1 := by
    change u*C.1+v*C.2 < u*A.1+v*A.2
    have he : (u*C.1+v*C.2)-(u*A.1+v*A.2) = t*orient A B C := by
      unfold orient u v
      ring
    exact sub_neg.mp (he ▸ hNeg)
  have hb : (Q.pt c).1 < (Q.pt b).1 := by
    change u*C.1+v*C.2 < u*B.1+v*B.2
    change u*C.1+v*C.2 < u*B.1+v*B.2
    have he : u*B.1+v*B.2 = u*A.1+v*A.2 := by dsimp [u,v]; ring
    rw [he]
    exact ha
  obtain ⟨k,hInject,hA,hB⟩ := small_shear_separates Q ha hb
  let chart : GeodesicChart := ⟨chart₀.trans (shearHomeomorph k), (shearMap k).comp (projectionMap u v), fun _ => rfl⟩
  exact ⟨chart,hInject,hA,hB⟩

end
end ConvexLean.PolygonVisibility.ParentJournal
