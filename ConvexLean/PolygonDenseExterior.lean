import ConvexLean.PolygonDenseTiling

/-! Rays from a star center join the exterior to a circle enclosing the region. -/

noncomputable section

namespace ConvexLean.PolygonDenseLower

open scoped Topology

private def radial (c p : Point) (s : ℝ) : Point := c+s • (p-c)

private theorem radial_line (c p : Point) {a b s : ℝ} (h : a+b=1) :
    a • p+b • radial c p s = radial c p (a+b*s) := by
  apply Prod.ext
  · change a*p.1+b*(c.1+s*(p.1-c.1))=c.1+(a+b*s)*(p.1-c.1)
    linear_combination c.1*h
  · change a*p.2+b*(c.2+s*(p.2-c.2))=c.2+(a+b*s)*(p.2-c.2)
    linear_combination c.2*h

private theorem radial_contains_initial (c p : Point) {s : ℝ} (hs : 1 ≤ s) :
    p ∈ segment ℝ c (radial c p s) := by
  have hp : 0 < s := by linarith
  have hT : (1-1/s)+(1/s)=1 := by ring
  refine ⟨1-1/s,1/s,?_,one_div_nonneg.mpr hp.le,hT,?_⟩
  · exact sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by simpa using hs))
  · apply Prod.ext
    · change (1-1/s)*c.1+(1/s)*(c.1+s*(p.1-c.1))=p.1
      field_simp [hp.ne'] <;> ring
    · change (1-1/s)*c.2+(1/s)*(c.2+s*(p.2-c.2))=p.2
      field_simp [hp.ne'] <;> ring

private theorem outward_segment {R : Set Point} {c p : Point} (hStar : StarConvex ℝ c R)
    (hp : p ∉ R) {s : ℝ} (hs : 1 ≤ s) : segment ℝ p (radial c p s) ⊆ Rᶜ := by
  rintro z ⟨a,b,ha,hb,hSum,rfl⟩
  rw [radial_line c p hSum]
  have hLe : 1 ≤ a+b*s := by nlinarith [mul_nonneg hb (sub_nonneg.mpr hs)]
  intro hz
  exact hp (hStar.segment_subset hz (radial_contains_initial c p hLe))

private theorem radial_distance (c p : Point) {s : ℝ} (hs : 0 ≤ s) :
    dist (radial c p s) c = s*dist p c := by
  simp only [dist_eq_norm,radial,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs]

private theorem radial_to_outside {R : Set Point} {c p : Point} (hStar : StarConvex ℝ c R)
    (hc : c ∈ R) (hp : p ∉ R) {r : ℝ} (hr : 0 < r) :
    ∃ q, r < dist q c ∧ segment ℝ p q ⊆ Rᶜ := by
  have hNe : p ≠ c := fun h => hp (h.symm ▸ hc)
  have hd : 0 < dist p c := dist_pos.mpr hNe
  let s := (r+dist p c+1)/dist p c
  have hs : 1 ≤ s := (le_div_iff₀ hd).mpr (by linarith)
  let q := radial c p s
  have hDist : dist q c = r+dist p c+1 := by
    rw [radial_distance c p (by linarith),div_mul_cancel₀ _ hd.ne']
  exact ⟨q,by rw [hDist]; linarith,outward_segment hStar hp hs⟩

private theorem segment_preconnected (a b : Point) : IsPreconnected (segment ℝ a b) := by
  rw [segment_eq_image_lineMap]
  exact isPreconnected_Icc.image _ (by fun_prop)

private theorem preconnected_of_convex {U : Set Point} (hConv : Convex ℝ U) : IsPreconnected U := by
  apply isPreconnected_of_forall_pair
  intro a ha b hb
  exact ⟨segment ℝ a b,hConv.segment_subset ha hb,left_mem_segment ℝ a b,right_mem_segment ℝ a b,
    segment_preconnected a b⟩

private theorem outside_box_preconnected (c : Point) (r : ℝ) : IsPreconnected {z | r < dist z c} := by
  let L := {z : Point | z.1 < c.1-r}
  let U := {z : Point | c.2+r < z.2}
  let W := {z : Point | c.1+r < z.1}
  let B := {z : Point | z.2 < c.2-r}
  have hL : IsPreconnected L := preconnected_of_convex (convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ).isLinear _)
  have hU : IsPreconnected U := preconnected_of_convex (convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ).isLinear _)
  have hW : IsPreconnected W := preconnected_of_convex (convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear _)
  have hB : IsPreconnected B := preconnected_of_convex (convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ).isLinear _)
  have hLU : IsPreconnected (L ∪ U) := hL.union (c.1-r-1,c.2+r+1)
    (show c.1-r-1 < c.1-r by linarith) (show c.2+r < c.2+r+1 by linarith) hU
  have hLUW : IsPreconnected ((L ∪ U) ∪ W) := hLU.union (c.1+r+1,c.2+r+1)
    (Or.inr (show c.2+r < c.2+r+1 by linarith)) (show c.1+r < c.1+r+1 by linarith) hW
  have hAll : IsPreconnected (((L ∪ U) ∪ W) ∪ B) := hLUW.union (c.1+r+1,c.2-r-1)
    (Or.inr (show c.1+r < c.1+r+1 by linarith)) (show c.2-r-1 < c.2-r by linarith) hB
  have hEq : {z : Point | r < dist z c} = ((L ∪ U) ∪ W) ∪ B := by
    ext z
    change r < dist z c ↔ ((z.1 < c.1-r ∨ c.2+r < z.2) ∨ c.1+r < z.1) ∨ z.2 < c.2-r
    rw [dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,Real.norm_eq_abs,lt_max_iff,
      lt_abs,lt_abs]
    constructor
    · rintro ((hx | hx) | (hy | hy))
      · exact Or.inl (Or.inr (by linarith))
      · exact Or.inl (Or.inl (Or.inl (by linarith)))
      · exact Or.inl (Or.inl (Or.inr (by linarith)))
      · exact Or.inr (by linarith)
    · rintro (((hx | hy) | hx) | hy)
      · exact Or.inl (Or.inr (by linarith))
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inl (Or.inl (by linarith))
      · exact Or.inr (Or.inr (by linarith))
  rw [hEq]
  exact hAll

theorem star_exterior_connected {R : Set Point} {c : Point} (hBound : Bornology.IsBounded R)
    (hStar : StarConvex ℝ c R) (hc : c ∈ R) : IsPreconnected Rᶜ := by
  obtain ⟨r,hr,hBall⟩ := hBound.subset_ball_lt 0 c
  let U := {z : Point | r < dist z c}
  have hOut : U ⊆ Rᶜ := fun z hz hw => (lt_asymm hz (Metric.mem_ball.mp (hBall hw)))
  have hU : IsPreconnected U := outside_box_preconnected c r
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  obtain ⟨u,hu,hxU⟩ := radial_to_outside hStar hc hx hr
  obtain ⟨v,hv,hyV⟩ := radial_to_outside hStar hc hy hr
  have hX := hU.union u hu (right_mem_segment ℝ x u) (segment_preconnected x u)
  have hXY := hX.union v (Or.inl hv) (right_mem_segment ℝ y v) (segment_preconnected y v)
  exact ⟨_,Set.union_subset (Set.union_subset hOut hxU) hyV,Or.inl (Or.inr (left_mem_segment ℝ x u)),
    Or.inr (left_mem_segment ℝ y v),hXY⟩

private theorem orient_radial (p q x : Point) (s : ℝ) :
    orient p q (radial p x s) = s*orient p q x := by
  simp only [radial,orient,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

private theorem off_diagonal_to_outside {L U : Set Point} {p q x c : Point}
    (hL : StarConvex ℝ p L) (hp : p ∈ L) (hSide : ∀ y ∈ U, 0 ≤ orient p q y)
    (hxL : x ∉ L) (hxNeg : orient p q x < 0) {r : ℝ} (hr : 0 < r) :
    ∃ y, r < dist y c ∧ segment ℝ x y ⊆ {z | z ∉ L ∪ U ∧ orient p q z < 0} := by
  have hNe : x ≠ p := fun h => hxL (h.symm ▸ hp)
  have hd : 0 < dist x p := dist_pos.mpr hNe
  let s := (r+dist p c+dist x p+1)/dist x p
  have hs : 1 ≤ s := (le_div_iff₀ hd).mpr (by linarith [dist_nonneg (x := p) (y := c)])
  let y := radial p x s
  have hDist : dist y p = r+dist p c+dist x p+1 := by
    rw [radial_distance p x (by linarith),div_mul_cancel₀ _ hd.ne']
  have hTri := dist_triangle y c p
  rw [dist_comm c p] at hTri
  refine ⟨y,by linarith,?_⟩
  intro z hz
  have hzL := outward_segment hL hxL hs hz
  have hzNeg : orient p q z < 0 := by
    obtain ⟨a,b,ha,hb,hSum,rfl⟩ := hz
    change orient p q (a • x+b • radial p x s) < 0
    rw [radial_line p x hSum,orient_radial]
    have hLe : 1 ≤ a+b*s := by nlinarith [mul_nonneg hb (sub_nonneg.mpr hs)]
    exact mul_neg_of_pos_of_neg (by linarith) hxNeg
  exact ⟨fun hz => hz.elim hzL (fun h => hzNeg.not_ge (hSide z h)),hzNeg⟩

private theorem closure_off_line {R : Set Point} (hClosed : IsClosed R) {p q x : Point}
    (hpq : p ≠ q) (hx : x ∉ R) (h0 : orient p q x = 0) :
    x ∈ closure {z | z ∉ R ∧ orient p q z ≠ 0} := by
  let u : Point := (p.2-q.2,q.1-p.1)
  have hCoeff : 0 < (q.1-p.1)^2+(q.2-p.2)^2 := by
    by_contra! h
    have hX : q.1=p.1 := by nlinarith [sq_nonneg (q.2-p.2)]
    have hY : q.2=p.2 := by nlinarith [sq_nonneg (q.1-p.1)]
    exact hpq (Prod.ext hX.symm hY.symm)
  have hOrient (t : ℝ) : orient p q (x+t • u) = t*((q.1-p.1)^2+(q.2-p.2)^2) := by
    unfold orient at h0 ⊢
    simp only [u,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linear_combination h0
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hCont : ContinuousAt (fun t : ℝ => x+t • u) 0 := by fun_prop
  have hNear : Metric.ball x ε ∩ Rᶜ ∈ 𝓝 (x+(0 : ℝ) • u) := by
    simpa using Filter.inter_mem (Metric.ball_mem_nhds x hε) (hClosed.isOpen_compl.mem_nhds hx)
  obtain ⟨t,ht,hB,hR⟩ := exists_positive_of_eventually_zero (hCont hNear)
  refine ⟨x+t • u,⟨hR,?_⟩,?_⟩
  · rw [hOrient]
    exact (mul_pos ht hCoeff).ne'
  · simpa [Metric.mem_ball,dist_comm] using hB

theorem two_fan_exterior_connected {L U : Set Point} {p q : Point} (hpq : p ≠ q)
    (hL : StarConvex ℝ p L) (hU : StarConvex ℝ q U) (hp : p ∈ L) (hq : q ∈ U)
    (hClosed : IsClosed (L ∪ U)) (hBound : Bornology.IsBounded (L ∪ U))
    (hSideL : ∀ z ∈ L, orient p q z ≤ 0) (hSideU : ∀ z ∈ U, 0 ≤ orient p q z) :
    IsPreconnected (L ∪ U)ᶜ := by
  obtain ⟨r,hr,hBall⟩ := hBound.subset_ball_lt 0 p
  let G := {z : Point | r < dist z p}
  let Off := {z : Point | z ∉ L ∪ U ∧ orient p q z ≠ 0}
  have hG : G ⊆ (L ∪ U)ᶜ := fun z hz hz' =>
    lt_asymm (show r < dist z p from hz) (Metric.mem_ball.mp (hBall hz'))
  have hPre : IsPreconnected G := outside_box_preconnected p r
  have hRange : ∀ x ∈ Off, ∃ y ∈ G, segment ℝ x y ⊆ Off := by
    rintro x ⟨hx,hNonzero⟩
    rcases lt_or_gt_of_ne hNonzero with hNeg | hPos
    · obtain ⟨y,hy,hLine⟩ := off_diagonal_to_outside hL hp hSideU (fun h => hx (Or.inl h)) hNeg hr
      exact ⟨y,hy,fun z hz => ⟨(hLine hz).1,(hLine hz).2.ne⟩⟩
    · have hFlip : orient q p x < 0 := by rw [orient_swap]; exact neg_neg_of_pos hPos
      have hSide : ∀ z ∈ L, 0 ≤ orient q p z := by
        intro z hz
        rw [orient_swap]
        exact neg_nonneg.mpr (hSideL z hz)
      obtain ⟨y,hy,hLine⟩ := off_diagonal_to_outside hU hq hSide (fun h => hx (Or.inr h)) hFlip hr
      refine ⟨y,hy,fun z hz => ⟨fun h => (hLine hz).1 (Set.union_comm L U ▸ h),?_⟩⟩
      rw [orient_swap]
      exact neg_ne_zero.mpr (hLine hz).2.ne
  have hBoth : IsPreconnected (Off ∪ G) := by
    have get (x : Point) (hx : x ∈ Off ∪ G) :
        ∃ S : Set Point, x ∈ S ∧ G ⊆ S ∧ S ⊆ Off ∪ G ∧ IsPreconnected S := by
      rcases hx with hx | hx
      · obtain ⟨y,hy,hSeg⟩ := hRange x hx
        exact ⟨G ∪ segment ℝ x y,Or.inr (left_mem_segment ℝ x y),Set.subset_union_left,
          Set.union_subset Set.subset_union_right (hSeg.trans Set.subset_union_left),
          hPre.union y hy (right_mem_segment ℝ x y) (segment_preconnected x y)⟩
      · exact ⟨G,hx,Set.Subset.rfl,Set.subset_union_right,hPre⟩
    apply isPreconnected_of_forall_pair
    intro x hx y hy
    obtain ⟨S,hx',hGS,hSU,hS⟩ := get x hx
    obtain ⟨T,hy',hGT,hTU,hT⟩ := get y hy
    have hGpoint : (p.1+r+1,p.2) ∈ G := by
      change r < dist (p.1+r+1,p.2) p
      rw [dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,lt_max_iff]
      exact Or.inl (by rw [show p.1+r+1-p.1=r+1 by ring,abs_of_pos (by linarith)]; linarith)
    exact ⟨S ∪ T,Set.union_subset hSU hTU,Or.inl hx',Or.inr hy',hS.union _ (hGS hGpoint) (hGT hGpoint) hT⟩
  apply hBoth.subset_closure
  · exact Set.union_subset (fun x hx => hx.1) hG
  · intro x hx
    by_cases hz : orient p q x = 0
    · exact closure_mono Set.subset_union_left (closure_off_line hClosed hpq hx hz)
    · exact subset_closure (Or.inl ⟨hx,hz⟩)

end ConvexLean.PolygonDenseLower
