import ConvexLean.PolygonFunnelMapAnchor

/-! A directed tree edge determines an outward visibility window using
only its geometry. On that ray the parent and child anchor scores coincide. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped Topology

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {root : Fin n}

def outwardRay (a b : Point) (s : ℝ) : Point := b+s • (b-a)

def VisibleRayTimes (R : Set Point) (a b : Point) : Set ℝ :=
  {s | 0 ≤ s ∧ Sees R b (outwardRay a b s)}

private theorem outwardRay_continuous (a b : Point) : Continuous (outwardRay a b) := by
  unfold outwardRay
  fun_prop

/-- A visible outward ray in a compact region has a maximal admissible
parameter. It is determined by the directed edge and the polygon only. -/
theorem visible_ray_has_maximum {a b : Point} (hNe : a ≠ b) (hR : IsCompact R) (hb : b ∈ R) :
    ∃ s ∈ VisibleRayTimes R a b, ∀ t ∈ VisibleRayTimes R a b, t ≤ s := by
  let times := VisibleRayTimes R a b
  have hClosed : IsClosed times := isClosed_Ici.inter
    ((sees_from_closed hR.isClosed b).preimage (outwardRay_continuous a b))
  obtain ⟨D,hD⟩ := Metric.isBounded_iff.mp hR.isBounded
  have hDirection : 0 < ‖b-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hNe.symm)
  have hSubset : times ⊆ Set.Icc 0 (D/‖b-a‖) := by
    intro s hs
    have hPoint : outwardRay a b s ∈ R := hs.2 (right_mem_segment ℝ _ _)
    have hDistance : dist (outwardRay a b s) b = s*‖b-a‖ := by
      rw [dist_eq_norm,show outwardRay a b s-b = s • (b-a) by unfold outwardRay; abel,
        norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact ⟨hs.1,(le_div_iff₀ hDirection).mpr (hDistance ▸ hD hPoint hb)⟩
  have hCompact := isCompact_Icc.of_isClosed_subset hClosed hSubset
  have hNonempty : times.Nonempty := ⟨0,le_rfl,by simpa [outwardRay,Sees] using hb⟩
  obtain ⟨s,hs,hMax⟩ := hCompact.exists_isMaxOn hNonempty continuous_id.continuousOn
  exact ⟨s,hs,fun _ ht => hMax ht⟩

theorem ray_base_between {a b : Point} {s : ℝ} (hs : 0 ≤ s) :
    b ∈ segment ℝ a (outwardRay a b s) := by
  have hDenom : 0 < 1+s := by linarith
  let p := s/(1+s)
  let q := 1/(1+s)
  have hSum : p+q=1 := by unfold p q; rw [← add_div,add_comm,div_self hDenom.ne']
  refine ⟨p,q,div_nonneg hs hDenom.le,div_nonneg zero_le_one hDenom.le,hSum,?_⟩
  apply Prod.ext
  · change p*a.1+q*(b.1+s*(b.1-a.1)) = b.1
    dsimp [p,q]
    field_simp
    ring
  · change p*a.2+q*(b.2+s*(b.2-a.2)) = b.2
    dsimp [p,q]
    field_simp
    ring

theorem visible_ray_from_base {a b : Point} (hAB : Sees R a b) {s : ℝ}
    (hs : s ∈ VisibleRayTimes R a b) : Sees R a (outwardRay a b s) := by
  apply sees_through_line_point _ hAB hs.2
  have hB := ray_base_between (a := a) (b := b) hs.1
  rw [segment_eq_image_lineMap] at hB
  obtain ⟨u,_,hu⟩ := hB
  exact ⟨u,hu⟩

private theorem scaled_sqrt_sq_sum (s h k : ℝ) (hs : 0 ≤ s) :
    Real.sqrt ((s*h)^2+(s*k)^2) = s*Real.sqrt (h^2+k^2) := by
  rw [show (s*h)^2+(s*k)^2 = s^2*(h^2+k^2) by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs]

private theorem outwardRay_prefix_mem (a b : Point) {s u : ℝ} (hs : 0 ≤ s) (hu : s ≤ u) :
    outwardRay a b s ∈ segment ℝ b (outwardRay a b u) := by
  by_cases he : u = 0
  · have hz : s = 0 := le_antisymm (he ▸ hu) hs
    rw [he,hz]
    simp [outwardRay]
  · have hp : 0 < u := lt_of_le_of_ne (hs.trans hu) (fun h => he h.symm)
    let q := s/u
    have hq : 0 ≤ q := div_nonneg hs hp.le
    have hr : 0 ≤ 1-q := sub_nonneg.mpr ((div_le_one hp).mpr hu)
    refine ⟨1-q,q,hr,hq,by ring,?_⟩
    have hqu : q*u = s := div_mul_cancel₀ _ he
    rw [outwardRay,smul_add,smul_smul,hqu,← add_assoc,← add_smul,sub_add_cancel,one_smul]
    rfl

/-- The maximal extension ends on the polygon frontier. An endpoint in
the interior would admit a still longer visible extension. -/
theorem maximal_ray_finishes_on_frontier {a b : Point} (hNe : a ≠ b)
    {s : ℝ} (hs : s ∈ VisibleRayTimes R a b) (hMax : ∀ u ∈ VisibleRayTimes R a b, u ≤ s) :
    outwardRay a b s ∈ frontier R := by
  let y := outwardRay a b s
  have hy : y ∈ R := hs.2 (right_mem_segment ℝ _ _)
  change y ∈ closure R ∧ y ∉ interior R
  refine ⟨subset_closure hy,?_⟩
  intro hInterior
  obtain ⟨ε,hε,hBall⟩ := Metric.isOpen_iff.mp isOpen_interior y hInterior
  have hDir : 0 < ‖b-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hNe.symm)
  let d := ε/(2*‖b-a‖)
  have hd : 0 < d := div_pos hε (mul_pos (by norm_num) hDir)
  let z := outwardRay a b (s+d)
  have hE : dist z y = ε/2 := by
    have hEq : z-y = d • (b-a) := by
      dsimp only [z,y,outwardRay]
      rw [add_smul]
      abel
    rw [dist_eq_norm,hEq,norm_smul,Real.norm_eq_abs,abs_of_nonneg hd.le]
    dsimp [d]
    field_simp
  have hz : z ∈ Metric.ball y ε := by rw [Metric.mem_ball,hE]; linarith
  have hLeg : Sees R y z := by
    intro w hw
    obtain ⟨a,c,ha,hc,hSum,rfl⟩ := hw
    have hVec : a • y+c • z-y = c • (z-y) := by
      rw [show a = 1-c by linarith,sub_smul,one_smul,smul_sub]
      abel
    have hDist : dist (a • y+c • z) y = c*dist z y := by
      rw [dist_eq_norm,hVec,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc,dist_eq_norm]
    have hC : c ≤ 1 := by linarith
    have hClose : a • y+c • z ∈ Metric.ball y ε := by
      rw [Metric.mem_ball,hDist,hE]
      nlinarith only [hC,hε,mul_nonneg (sub_nonneg.mpr hC) hε.le]
    exact interior_subset (hBall hClose)
  have hOn : y ∈ segment ℝ b z := outwardRay_prefix_mem a b hs.1 (le_add_of_nonneg_right hd.le)
  have hSeen : Sees R b z := by
    apply sees_through_line_point _ hs.2 hLeg
    rw [segment_eq_image_lineMap] at hOn
    obtain ⟨u,_,hu⟩ := hOn
    exact ⟨u,hu⟩
  exact (not_lt_of_ge (hMax _ ⟨add_nonneg hs.1 hd.le,hSeen⟩)) (lt_add_of_pos_right _ hd)

theorem euclideanDistance_ray_add (a b : Point) {s : ℝ} (hs : 0 ≤ s) :
    euclideanDistance a (outwardRay a b s) = euclideanDistance a b+euclideanDistance b (outwardRay a b s) := by
  have ha : euclideanDistance a (outwardRay a b s) = (1+s)*euclideanDistance a b := by
    unfold euclideanDistance
    change Real.sqrt ((b.1+s*(b.1-a.1)-a.1)^2+(b.2+s*(b.2-a.2)-a.2)^2) = _
    rw [show b.1+s*(b.1-a.1)-a.1 = (1+s)*(b.1-a.1) by ring,
      show b.2+s*(b.2-a.2)-a.2 = (1+s)*(b.2-a.2) by ring]
    exact scaled_sqrt_sq_sum _ _ _ (by linarith)
  have hb : euclideanDistance b (outwardRay a b s) = s*euclideanDistance a b := by
    unfold euclideanDistance
    change Real.sqrt ((b.1+s*(b.1-a.1)-b.1)^2+(b.2+s*(b.2-a.2)-b.2)^2) = _
    rw [show b.1+s*(b.1-a.1)-b.1 = s*(b.1-a.1) by ring,
      show b.2+s*(b.2-a.2)-b.2 = s*(b.2-a.2) by ring]
    exact scaled_sqrt_sq_sum _ _ _ hs
  rw [ha,hb]
  ring

/-- At any point of the visible outward window, the two tree-edge
endpoints have the same candidate geodesic distance. -/
theorem RootPaths.parent_ray_scores_tie (F : RootPaths P R root) {a b : Fin n}
    (hParent : F.paths b = F.paths a ++ [b]) {s : ℝ} (hs : 0 ≤ s) :
    F.anchorScore a (outwardRay (P.pt a) (P.pt b) s) =
      F.anchorScore b (outwardRay (P.pt a) (P.pt b) s) := by
  unfold RootPaths.anchorScore
  rw [hParent,walkDistance_append (F.feasible a),euclideanDistance_ray_add _ _ hs]
  simp [walkDistance,add_assoc]

/-- If either endpoint owns a point of this window in the shortest-path
map, the other endpoint is an equally short visible anchor. -/
theorem RootPaths.parent_window_anchor_iff (F : RootPaths P R root) {a b : Fin n}
    (hParent : F.paths b = F.paths a ++ [b]) {s : ℝ}
    (hs : s ∈ VisibleRayTimes R (P.pt a) (P.pt b)) :
    F.IsAnchor a (outwardRay (P.pt a) (P.pt b) s) ↔
      F.IsAnchor b (outwardRay (P.pt a) (P.pt b) s) := by
  have hAB := F.treeEdge_visible (F.tree_edge_from_last_parent hParent)
  have hA := visible_ray_from_base hAB hs
  have hTie := F.parent_ray_scores_tie hParent hs.1
  exact ⟨fun h => ⟨hs.2,fun u hu => hTie.symm.trans_le (h.2 u hu)⟩,
    fun h => ⟨hA,fun u hu => hTie.trans_le (h.2 u hu)⟩⟩

end

end ConvexLean.PolygonVisibility.ParentJournal
