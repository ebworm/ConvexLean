import ConvexLean.AreaHullIncidence
import ConvexLean.AreaPlane

/-! Determinants certify the four vertices and six exposed edges of a
spatial seed hull. The resulting incidence rows are explicit. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped Classical

private theorem liftDet_coordinates (a b c d : Lift) :
    liftDet a b c d =
      ((b.1.1 - a.1.1) * (c.1.2 - a.1.2) - (c.1.1 - a.1.1) * (b.1.2 - a.1.2)) * (d.2 - a.2) -
      ((b.2 - a.2) * (c.1.2 - a.1.2) - (c.2 - a.2) * (b.1.2 - a.1.2)) * (d.1.1 - a.1.1) -
      ((b.1.1 - a.1.1) * (c.2 - a.2) - (c.1.1 - a.1.1) * (b.2 - a.2)) * (d.1.2 - a.1.2) := rfl

theorem liftDet_swap_last (a b c d : Lift) : liftDet a b d c = - liftDet a b c d := by
  simp only [liftDet_coordinates]
  ring

theorem liftDet_swap_middle (a b c d : Lift) : liftDet a c b d = - liftDet a b c d := by
  simp only [liftDet_coordinates]
  ring

theorem liftDet_rotate (a b c d : Lift) : liftDet b c d a = - liftDet a b c d := by
  simp only [liftDet_coordinates]
  ring

def liftLinearForm (x y z : ℝ) : Lift →ₗ[ℝ] ℝ where
  toFun p := x * p.1.1 + y * p.1.2 + z * p.2
  map_add' := by
    intro p q
    change x * (p.1.1 + q.1.1) + y * (p.1.2 + q.1.2) + z * (p.2 + q.2) = _
    ring
  map_smul' := by
    intro t p
    change x * (t * p.1.1) + y * (t * p.1.2) + z * (t * p.2) =
      t * (x * p.1.1 + y * p.1.2 + z * p.2)
    ring

private theorem liftLinearForm_apply (x y z : ℝ) (p : Lift) :
    liftLinearForm x y z p = x * p.1.1 + y * p.1.2 + z * p.2 := rfl

def facetNormal (a b c : Lift) : Lift →ₗ[ℝ] ℝ :=
  liftLinearForm
    ((c.2 - a.2) * (b.1.2 - a.1.2) - (b.2 - a.2) * (c.1.2 - a.1.2))
    ((c.1.1 - a.1.1) * (b.2 - a.2) - (b.1.1 - a.1.1) * (c.2 - a.2))
    ((b.1.1 - a.1.1) * (c.1.2 - a.1.2) - (c.1.1 - a.1.1) * (b.1.2 - a.1.2))

theorem facetNormal_sub (a b c d : Lift) : facetNormal a b c (d - a) = liftDet a b c d := by
  simp only [facetNormal, liftLinearForm_apply, Prod.fst_sub, Prod.snd_sub, liftDet_coordinates]
  ring

def supportingFacet (a b c d : Lift) : Lift →ₗ[ℝ] ℝ :=
  if liftDet a b c d < 0 then facetNormal a b c else - facetNormal a b c

private theorem supportingFacet_middle (a b c d : Lift) : supportingFacet a b c d (b - a) = 0 := by
  have hZero : liftDet a b c b = 0 := by simp only [liftDet_coordinates]; ring
  by_cases h : liftDet a b c d < 0 <;>
    simp [supportingFacet, h, facetNormal_sub, hZero]

private theorem supportingFacet_right (a b c d : Lift) : supportingFacet a b c d (c - a) = 0 := by
  have hZero : liftDet a b c c = 0 := by simp only [liftDet_coordinates]; ring
  by_cases h : liftDet a b c d < 0 <;>
    simp [supportingFacet, h, facetNormal_sub, hZero]

theorem supportingFacet_interior (a b c d : Lift) (h : liftDet a b c d ≠ 0) :
    supportingFacet a b c d (d - a) < 0 := by
  rcases lt_or_gt_of_ne h with hNeg | hPos
  · simpa [supportingFacet, hNeg, facetNormal_sub] using hNeg
  · have hNeg : ¬ liftDet a b c d < 0 := not_lt_of_gt hPos
    simpa [supportingFacet, hNeg, facetNormal_sub] using (neg_neg_of_pos hPos)

private theorem extreme_of_strict_linear_insert (S : Set Lift) (apex : Lift)
    (f : Lift →ₗ[ℝ] ℝ) (hStrict : ∀ w ∈ S, f w < f apex) :
    apex ∈ (convexHull ℝ (insert apex S)).extremePoints ℝ := by
  let H := convexHull ℝ (insert apex S)
  let B := {w : Lift | f w < f apex}
  let A := {w : Lift | f w < f apex ∨ w = apex}
  have hB : Convex ℝ B := convex_halfSpace_lt f.isLinear _
  have hA : Convex ℝ A := by
    intro x hx y hy a b ha hb hab
    change f x < f apex ∨ x = apex at hx
    change f y < f apex ∨ y = apex at hy
    change f (a • x + b • y) < f apex ∨ a • x + b • y = apex
    by_cases hZeroA : a = 0
    · have hOne : b = 1 := by linarith
      simpa [hZeroA, hOne] using hy
    by_cases hZeroB : b = 0
    · have hOne : a = 1 := by linarith
      simpa [hZeroB, hOne] using hx
    have hScale : a * f apex + b * f apex = f apex := by rw [← add_mul, hab, one_mul]
    rcases hx with hx | hx
    · have hyLe : f y ≤ f apex := hy.elim le_of_lt (fun h => by simp [h])
      left
      simp only [map_add, map_smul, smul_eq_mul]
      rw [← hScale]
      exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx (lt_of_le_of_ne ha (fun h => hZeroA h.symm)))
        (mul_le_mul_of_nonneg_left hyLe hb)
    · rcases hy with hy | hy
      · left
        simp only [map_add, map_smul, smul_eq_mul, hx]
        calc
          a * f apex + b * f y < a * f apex + b * f apex :=
            add_lt_add_of_le_of_lt le_rfl
              (mul_lt_mul_of_pos_left hy (lt_of_le_of_ne hb (fun h => hZeroB h.symm)))
          _ = f apex := hScale
      · right
        rw [hx, hy, ← add_smul, hab, one_smul]
  have hHull : H ⊆ A := by
    apply convexHull_min _ hA
    intro w hw
    exact (Set.mem_insert_iff.mp hw).elim Or.inr (fun h => Or.inl (hStrict w h))
  have hEq : H \ {apex} = H ∩ B := by
    ext w
    constructor
    · intro hw
      exact ⟨hw.1, (hHull hw.1).resolve_right fun he => hw.2 (Set.mem_singleton_iff.mpr he)⟩
    · intro hw
      refine ⟨hw.1, ?_⟩
      intro hOne
      have hLt : f w < f apex := hw.2
      rw [Set.mem_singleton_iff.mp hOne] at hLt
      exact (lt_irrefl _) hLt
  have hH : Convex ℝ H := convex_convexHull _ _
  apply hH.mem_extremePoints_iff_convex_sdiff.mpr
  refine ⟨subset_convexHull ℝ (insert apex S) (Set.mem_insert _ _), ?_⟩
  rw [hEq]
  exact hH.inter hB

theorem tetrahedron_last_extreme (a b c d : Lift) (h : liftDet a b c d ≠ 0) :
    d ∈ (convexHull ℝ ({a, b, c, d} : Set Lift)).extremePoints ℝ := by
  let f := supportingFacet a b c d
  have hD : f d < f a := by
    have hIn := supportingFacet_interior a b c d h
    rw [map_sub, sub_neg] at hIn
    exact hIn
  have hB : f b = f a := by
    have hZero := supportingFacet_middle a b c d
    rw [map_sub, sub_eq_zero] at hZero
    exact hZero
  have hC : f c = f a := by
    have hZero := supportingFacet_right a b c d
    rw [map_sub, sub_eq_zero] at hZero
    exact hZero
  have hExt := extreme_of_strict_linear_insert ({a, b, c} : Set Lift) d
    (-f) (by
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl <;>
        simpa [hB, hC] using (neg_lt_neg hD))
  have hSet : insert d ({a, b, c} : Set Lift) = {a, b, c, d} := by
    ext w
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rwa [hSet] at hExt

theorem tetrahedron_first_edge (a b c d : Lift) (h : liftDet a b c d ≠ 0) :
    ExposedIncident ({a, b, c, d} : Set Lift) a b := by
  have hOpposite : liftDet a b d c ≠ 0 := by rw [liftDet_swap_last]; exact neg_ne_zero.mpr h
  refine ⟨supportingFacet a b c d + supportingFacet a b d c, ?_, ?_⟩
  · simp [supportingFacet_middle]
  · intro w hw ha hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with he | he | he | he
    · exact (ha he).elim
    · exact (hb he).elim
    · rw [he]
      simpa [supportingFacet_right] using supportingFacet_interior a b d c hOpposite
    · rw [he]
      simpa [supportingFacet_right] using supportingFacet_interior a b c d h

end ConvexLean.AreaEnvelope
