import ConvexLean.PolygonFunnelRayEvent
import ConvexLean.PolygonFunnelKineticBudget
import ConvexLean.ProjectionTriangle

/-! A proper transverse intersection with a reached outward ray is an
actual visibility event. This certifies candidates without ray shooting. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped Topology
open Projection (triangle mem_triangle_iff mem_interior_triangle_iff triangle_coordinates)

noncomputable section

private theorem sideParameterPoint_mem_segment (p q : Point) {r : ℝ} (hR : r ∈ Set.Icc (0 : ℝ) 1) :
    sideParameterPoint p q r ∈ segment ℝ p q :=
  ⟨1-r,r,sub_nonneg.mpr hR.2,hR.1,by ring,rfl⟩

private theorem orientation_affine_three (p q a b c : Point) {x y z : ℝ}
    (hSum : x+y+z = 1) : orient p q (x • a+y • b+z • c) =
    x*orient p q a+y*orient p q b+z*orient p q c := by
  unfold orient
  change (q.1-p.1)*(x*a.2+y*b.2+z*c.2-p.2)-(q.2-p.2)*(x*a.1+y*b.1+z*c.1-p.1) = _
  linear_combination ((q.1-p.1)*p.2-(q.2-p.2)*p.1)*hSum

private theorem triangle_interior_of_coefficients {a b c : Point} (h : 0 < orient a b c)
    {x y z : ℝ} (hX : 0 < x) (hY : 0 < y) (hZ : 0 < z) (hSum : x+y+z = 1) :
    x • a+y • b+z • c ∈ interior (triangle a b c) := by
  have hbca : 0 < orient b c a := by rwa [← orient_cycle]
  have hcab : 0 < orient c a b := by rwa [← orient_cycle,← orient_cycle]
  rw [mem_interior_triangle_iff h]
  simp only [orientation_affine_three _ _ _ _ _ hSum]
  have sameLeft (u v : Point) : orient u v u = 0 := by simp [orient]
  have sameRight (u v : Point) : orient u v v = 0 := by unfold orient; ring
  simp only [sameLeft,sameRight,mul_zero,zero_add,add_zero]
  exact ⟨mul_pos hZ h,mul_pos hX hbca,mul_pos hY hcab⟩

private theorem oriented_visibility_triangle {R : Set Point} {v p q : Point}
    (hOrient : 0 < orient v p q) (hVisible : ∀ z ∈ segment ℝ p q, Sees R v z) :
    triangle v p q ⊆ R := by
  intro z hz
  obtain ⟨hL,hB,hR⟩ := (mem_triangle_iff hOrient).mp hz
  let a := orient p q z / orient v p q
  let b := orient q v z / orient v p q
  let c := orient v p z / orient v p q
  have hSum : a+b+c = 1 := (triangle_coordinates (z := z) hOrient).1
  have hPoint : a • v+b • p+c • q = z := (triangle_coordinates (z := z) hOrient).2
  have hA : 0 ≤ a := div_nonneg hB hOrient.le
  have hB' : 0 ≤ b := div_nonneg hR hOrient.le
  have hC : 0 ≤ c := div_nonneg hL hOrient.le
  by_cases hZero : b+c = 0
  · have hBZero : b = 0 := by linarith
    have hCZero : c = 0 := by linarith
    have hAOne : a = 1 := by linarith
    rw [hBZero,hCZero,hAOne,one_smul,zero_smul,zero_smul,add_zero,add_zero] at hPoint
    exact hPoint ▸ hVisible p (left_mem_segment ℝ p q) (left_mem_segment ℝ v p)
  · have hPos : 0 < b+c := lt_of_le_of_ne (add_nonneg hB' hC) (Ne.symm hZero)
    let middle := (b/(b+c)) • p+(c/(b+c)) • q
    have hMiddle : middle ∈ segment ℝ p q :=
      ⟨b/(b+c),c/(b+c),div_nonneg hB' hPos.le,div_nonneg hC hPos.le,
        by rw [← add_div,div_self hZero],rfl⟩
    refine hVisible middle hMiddle ⟨a,b+c,hA,hPos.le,by linarith,?_⟩
    rw [← hPoint,add_assoc]
    congr 1
    dsimp only [middle]
    rw [smul_add,smul_smul,smul_smul,mul_comm (b+c),div_mul_cancel₀ _ hZero,
      mul_comm (b+c),div_mul_cancel₀ _ hZero]

private theorem frontier_blocker_contradicts_visible_triangle {R : Set Point} {v a p q x : Point}
    (hFront : a ∈ frontier R) (hVisible : ∀ z ∈ segment ℝ p q, Sees R v z)
    (hOrient : orient v p q ≠ 0) {s : ℝ} (hS : 0 < s)
    (hRay : x = outwardRay v a s) (hMiddle : x = (1/2 : ℝ) • p+(1/2 : ℝ) • q) : False := by
  have hHull : triangle v p q ⊆ R := by
    rcases lt_or_gt_of_ne hOrient with hNegative | hPositive
    · have hPositive' : 0 < orient v q p := by rw [orient_swap_last]; exact neg_pos.mpr hNegative
      have hVisible' : ∀ z ∈ segment ℝ q p, Sees R v z := by simpa [segment_symm ℝ q p] using hVisible
      have h := oriented_visibility_triangle hPositive' hVisible'
      simpa only [triangle,Set.pair_comm q p] using h
    · exact oriented_visibility_triangle hPositive hVisible
  have hDenom : 0 < 1+s := by linarith
  let α := s/(1+s)
  let β := (1/2 : ℝ)/(1+s)
  have hAlpha : 0 < α := div_pos hS hDenom
  have hBeta : 0 < β := div_pos (by norm_num) hDenom
  have hSum : α+β+β = 1 := by
    dsimp only [α,β]
    field_simp [hDenom.ne']
    ring
  have hPoint : α • v+β • p+β • q = a := by
    calc
      _ = α • v+(1/(1+s)) • x := by
        rw [hMiddle,smul_add,smul_smul,smul_smul,add_assoc]
        congr 3 <;> dsimp only [β] <;> ring
      _ = a := by
        rw [hRay]
        apply Prod.ext
        · change s/(1+s)*v.1+1/(1+s)*(a.1+s*(a.1-v.1)) = a.1
          field_simp [hDenom.ne']
          ring
        · change s/(1+s)*v.2+1/(1+s)*(a.2+s*(a.2-v.2)) = a.2
          field_simp [hDenom.ne']
          ring
  have hInterior : a ∈ interior (triangle v p q) := by
    rcases lt_or_gt_of_ne hOrient with hNegative | hPositive
    · have hPositive' : 0 < orient v q p := by rw [orient_swap_last]; exact neg_pos.mpr hNegative
      have h := triangle_interior_of_coefficients hPositive' hAlpha hBeta hBeta hSum
      rw [add_right_comm,hPoint] at h
      simpa only [triangle,Set.pair_comm q p] using h
    · exact hPoint ▸ triangle_interior_of_coefficients hPositive hAlpha hBeta hBeta hSum
  have hInside := interior_mono hHull hInterior
  exact (mem_frontier_iff_notMem_interior (interior_subset hInside)).mp hFront hInside

variable {n : ℕ} {P : Input n} {R : Set Point}

/-- A transverse ray hit on an open side cannot leave the fixed target
visible on a whole boundary neighborhood, because the intervening vertex
would then lie in an open triangle contained in the region. -/
theorem raySideIntersection_is_visibility_event {v : Fin n} (S : PolygonSides P R) (F : RootPaths P R v)
    {a : Fin n} {e : Fin n × Fin n} (he : e ∈ S.sides)
    (hX : (P.pt a).1 ≠ (P.pt v).1) {r s : ℝ}
    (hHit : (raySideIntersection (P.pt v) (P.pt a) (P.pt e.1) (P.pt e.2)).out = some (r,s))
    (hTarget : Sees R (P.pt v) (P.pt a))
    (hReached : Sees R (P.pt a) (sideParameterPoint (P.pt e.1) (P.pt e.2) r))
    (hGP : Projection.GeneralPosition P) :
    F.BoundaryVisibilityEvent (sideParameterPoint (P.pt e.1) (P.pt e.2) r) := by
  let p := P.pt e.1
  let q := P.pt e.2
  let x := sideParameterPoint p q r
  obtain ⟨hR,hS,hRay,hNoncollinear⟩ := (raySideIntersection_exact hX).mp hHit
  have hSegment := sideParameterPoint_mem_segment p q ⟨hR.1.le,hR.2.le⟩
  have hOpen : x ∈ openSegment ℝ p q := ⟨1-r,r,sub_pos.mpr hR.2,hR.1,by ring,rfl⟩
  have hNonvertex : x ∉ Set.range P.pt := by
    rintro ⟨u,hu⟩
    exact VisibilityTest.openSegment_nonvertex hGP (S.distinctEndpoints e he) hOpen u hu.symm
  have hRayX : x = outwardRay (P.pt v) (P.pt a) s := hRay
  have hSeen : Sees R (P.pt v) x := by
    rw [hRayX]
    refine visible_ray_from_base hTarget ⟨hS.le,?_⟩
    rw [← hRay]
    exact hReached
  refine ⟨hNonvertex,S.onFrontier e he hSegment,hSeen,?_⟩
  intro hNear
  have hContinuous : Continuous (sideParameterPoint p q) := by unfold sideParameterPoint; fun_prop
  have hSide (t₁ t₂ : ℝ) (h₁ : t₁ ∈ Set.Icc (0 : ℝ) 1) (h₂ : t₂ ∈ Set.Icc (0 : ℝ) 1) :
      Sees R (sideParameterPoint p q t₁) (sideParameterPoint p q t₂) := by
    apply Set.Subset.trans ((convex_segment p q).segment_subset
      (sideParameterPoint_mem_segment p q h₁) (sideParameterPoint_mem_segment p q h₂))
    refine (S.onFrontier e he).trans ?_
    simpa only [S.closed.closure_eq] using (frontier_subset_closure : frontier R ⊆ closure R)
  have hLocal : ∀ᶠ t in 𝓝 r, t ∈ Set.Ioo (0 : ℝ) 1 ∧ Sees R (P.pt v) (sideParameterPoint p q t) := by
    have hSideNear := isOpen_Ioo.mem_nhds hR
    have hPull := hContinuous.continuousAt.tendsto.eventually hNear
    filter_upwards [hSideNear,hPull] with t ht hSee
    exact ⟨ht,hSee (hSide r t ⟨hR.1.le,hR.2.le⟩ ⟨ht.1.le,ht.2.le⟩)⟩
  obtain ⟨ε,hE,hBall⟩ := Metric.mem_nhds_iff.mp hLocal
  let low := r-ε/2
  let high := r+ε/2
  have hVisible (z : Point) (hz : z ∈ segment ℝ (sideParameterPoint p q low) (sideParameterPoint p q high)) :
      Sees R (P.pt v) z := by
    obtain ⟨u,w,hu,hw,hSum,rfl⟩ := hz
    let t := u*low+w*high
    have hGap : low ≤ high := by dsimp [low,high]; linarith
    have hLo : low ≤ t := calc
      _ = u*low+w*low := by rw [← add_mul,hSum,one_mul]
      _ ≤ _ := add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hGap hw)
    have hHi : t ≤ high := calc
      _ ≤ u*high+w*high := add_le_add (mul_le_mul_of_nonneg_left hGap hu) (le_refl _)
      _ = _ := by rw [← add_mul,hSum,one_mul]
    have hT : t ∈ Metric.ball r ε := by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      dsimp only [low] at hLo
      dsimp only [high] at hHi
      constructor <;> linarith
    have hEq : u • sideParameterPoint p q low+w • sideParameterPoint p q high = sideParameterPoint p q t := by
      apply Prod.ext
      · change u*((1-low)*p.1+low*q.1)+w*((1-high)*p.1+high*q.1) = (1-t)*p.1+t*q.1
        dsimp only [t]
        linear_combination p.1*hSum
      · change u*((1-low)*p.2+low*q.2)+w*((1-high)*p.2+high*q.2) = (1-t)*p.2+t*q.2
        dsimp only [t]
        linear_combination p.2*hSum
    rw [hEq]
    exact (hBall hT).2
  have hOrient : orient (P.pt v) (sideParameterPoint p q low) (sideParameterPoint p q high) ≠ 0 := by
    intro hZero
    have hScale : orient (P.pt v) (sideParameterPoint p q low) (sideParameterPoint p q high) =
        ε * orient (P.pt v) p q := by
      unfold sideParameterPoint orient
      dsimp only [low,high]
      change ((1-(r-ε/2))*p.1+(r-ε/2)*q.1-(P.pt v).1)*
          ((1-(r+ε/2))*p.2+(r+ε/2)*q.2-(P.pt v).2) -
        ((1-(r-ε/2))*p.2+(r-ε/2)*q.2-(P.pt v).2)*
          ((1-(r+ε/2))*p.1+(r+ε/2)*q.1-(P.pt v).1) = _
      ring
    have hBase := (mul_eq_zero.mp (hScale ▸ hZero)).resolve_left hE.ne'
    have hLine : orient (P.pt v) p x = r*orient (P.pt v) p q := by
      change orient (P.pt v) p ((1-r) • p+r • q) = _
      rw [orientation_combination _ _ _ _ (by ring),show orient (P.pt v) p p = 0 by unfold orient; ring]
      ring
    have ray_zeros (b : Point) (hLine : orient (P.pt v) b x = 0) : orient (P.pt v) (P.pt a) b = 0 := by
      have hScale' : orient (P.pt v) b x = -(1+s)*orient (P.pt v) (P.pt a) b := by
        rw [hRayX]
        unfold orient outwardRay
        change (b.1-(P.pt v).1)*((P.pt a).2+s*((P.pt a).2-(P.pt v).2)-(P.pt v).2)-
          (b.2-(P.pt v).2)*((P.pt a).1+s*((P.pt a).1-(P.pt v).1)-(P.pt v).1) = _
        ring
      exact (mul_eq_zero.mp (hScale' ▸ hLine)).resolve_left (by linarith)
    apply hNoncollinear
    refine ⟨ray_zeros p (by rw [hLine,hBase,mul_zero]),ray_zeros q ?_⟩
    change orient (P.pt v) q ((1-r) • p+r • q) = 0
    rw [orientation_combination _ _ _ _ (by ring),orient_swap_last (P.pt v) q p,hBase]
    unfold orient
    ring
  apply frontier_blocker_contradicts_visible_triangle (S.vertices a) hVisible hOrient hS hRay
  unfold sideParameterPoint
  apply Prod.ext
  · change (1-r)*p.1+r*q.1 = 1/2*((1-low)*p.1+low*q.1)+1/2*((1-high)*p.1+high*q.1)
    dsimp only [low,high]
    ring
  · change (1-r)*p.2+r*q.2 = 1/2*((1-low)*p.2+low*q.2)+1/2*((1-high)*p.2+high*q.2)
    dsimp only [low,high]
    ring

end

end ConvexLean.PolygonVisibility.ParentJournal
