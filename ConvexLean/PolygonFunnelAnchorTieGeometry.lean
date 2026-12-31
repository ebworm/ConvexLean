import ConvexLean.PolygonFunnelMapWalk

/-! A fork between two continuous minimum routes cannot have an interior
vertex off its terminal line, even when the query point creates collinear
triples in the enlarged alphabet. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped List

noncomputable section

variable {m : ℕ} {Q : Input m} {R : Set Point}

theorem affine_parameter_of_collinear {a b z : Point} (hNe : a ≠ b)
    (hCol : orient a b z = 0) : ∃ k : ℝ, z = (1-k) • a+k • b := by
  by_cases hX : b.1 = a.1
  · have hY : b.2 ≠ a.2 := fun h => hNe (Prod.ext hX h).symm
    have hZ : z.1 = a.1 := by
      unfold orient at hCol
      rw [hX,sub_self,zero_mul,zero_sub,neg_eq_zero,mul_eq_zero] at hCol
      exact sub_eq_zero.mp (hCol.resolve_left (sub_ne_zero.mpr hY))
    let k := (z.2-a.2)/(b.2-a.2)
    have hMul : k*(b.2-a.2) = z.2-a.2 := div_mul_cancel₀ _ (sub_ne_zero.mpr hY)
    exact ⟨k,Prod.ext (by change z.1 = (1-k)*a.1+k*b.1; rw [hX,hZ]; ring)
      (by change z.2 = (1-k)*a.2+k*b.2; nlinarith only [hMul])⟩
  · let k := (z.1-a.1)/(b.1-a.1)
    have hMul : k*(b.1-a.1) = z.1-a.1 := div_mul_cancel₀ _ (sub_ne_zero.mpr hX)
    have hY : (b.1-a.1)*(z.2-a.2-k*(b.2-a.2)) = 0 := by
      unfold orient at hCol
      linear_combination hCol-(b.2-a.2)*hMul
    have hMulY := (mul_eq_zero.mp hY).resolve_left (sub_ne_zero.mpr hX)
    exact ⟨k,Prod.ext (by change z.1 = (1-k)*a.1+k*b.1; nlinarith only [hMul])
      (by change z.2 = (1-k)*a.2+k*b.2; nlinarith only [hMulY])⟩

theorem distance_pos_of_points_ne {a b : Point} (hNe : a ≠ b) :
    0 < euclideanDistance a b := by
  unfold euclideanDistance
  apply Real.sqrt_pos_of_pos
  by_cases hx : a.1 = b.1
  · have hy : a.2 ≠ b.2 := fun he => hNe (Prod.ext hx he)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hy.symm))
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr (fun h => hx h.symm))) (sq_nonneg _)

/-- An exposed horizontal shortcut is strictly shorter even if its two
endpoints coincide. This avoids an assumption of general position for
the augmented alphabet. -/
theorem horizontal_shortcut_strict (T : GeodesicChart) {u v w : Point}
    (hEqual : (T.point u).1 = (T.point w).1) (hLower : (T.point v).1 < (T.point u).1) :
    euclideanDistance u w < euclideanDistance u v+euclideanDistance v w := by
  by_cases he : u = w
  · subst w
    have hNe : u ≠ v := fun he => hLower.ne (congrArg (fun x => (T.point x).1) he.symm)
    have hPos := distance_pos_of_points_ne hNe
    have hSelf : euclideanDistance u u = 0 := by simp [euclideanDistance]
    rw [hSelf,euclideanDistance_comm v u]
    linarith only [hPos]
  · apply strict_triangle_of_noncollinear
    intro hCol
    obtain ⟨k,hParam⟩ := affine_parameter_of_collinear he hCol
    have hImg : T.point v = (1-k) • T.point u+k • T.point w := by
      rw [← T.agrees v,← T.agrees u,← T.agrees w,hParam,map_add,map_smul,map_smul]
    have hProj := congrArg Prod.fst hImg
    change (T.point v).1 = (1-k)*(T.point u).1+k*(T.point w).1 at hProj
    rw [← hEqual] at hProj
    nlinarith only [hLower,hProj]

/-- If both sides of a fork minimize among continuous polygonal walks,
every interior vertex lies on the line joining the two ends. -/
theorem GeodesicFork.point_minimum_middle_collinear (F : GeodesicFork Q R)
    (hCompact : IsCompact R) (hExterior : IsPreconnected Rᶜ) (hIn : ∀ i, Q.pt i ∈ R)
    (hFirst : MinimizesPointWalk Q R F.start F.finish (F.first ++ [F.finish]))
    (hSecond : MinimizesPointWalk Q R F.start F.finish (F.second ++ [F.finish])) :
    ∀ c, c ∈ F.first ∨ c ∈ F.second → orient (Q.pt F.start) (Q.pt F.finish) (Q.pt c) = 0 := by
  classical
  intro c hc
  by_contra hTurn
  obtain ⟨T,hX,hStart,hFinish⟩ := exists_geodesicChart Q hTurn
  let points := F.loopVertices.toFinset
  have hNonempty : points.Nonempty := ⟨F.start,by simp [points,GeodesicFork.loopVertices]⟩
  obtain ⟨v,hV,hMin⟩ := points.exists_min_image (fun i => ((T.transform Q).pt i).1) hNonempty
  have hcMem : c ∈ points := by
    apply List.mem_toFinset.mpr
    rcases hc with h | h
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ h))
    · exact List.mem_append_right _ (List.mem_reverse.mpr h)
  have hvC := hMin c hcMem
  have hNeStart : v ≠ F.start :=
    fun he => (hvC.trans_lt hStart).ne (congrArg (fun i => ((T.transform Q).pt i).1) he)
  have hNeFinish : v ≠ F.finish :=
    fun he => (hvC.trans_lt hFinish).ne (congrArg (fun i => ((T.transform Q).pt i).1) he)
  have hvInterior : v ∈ F.first ∨ v ∈ F.second := by
    change v ∈ F.loopVertices.toFinset at hV
    simpa [GeodesicFork.loopVertices,hNeStart,hNeFinish] using hV
  have hMinTrace (e : Fin m × Fin m) (he : e ∈ F.loopTrace.edges) (p : Fin m) (hp : p = e.1 ∨ p = e.2) :
      ((T.transform Q).pt v).1 ≤ ((T.transform Q).pt p).1 := by
    apply hMin
    obtain ⟨i,rfl⟩ := F.loopTrace_edge.mp he
    rcases hp with rfl | rfl
    · exact List.mem_toFinset.mpr (List.mem_iff_getElem.mpr ⟨i.val,i.isLt,rfl⟩)
    · exact List.mem_toFinset.mpr (List.mem_iff_getElem.mpr ⟨(advance i).val,(advance i).isLt,rfl⟩)
  rcases hvInterior with hv | hv
  · obtain ⟨a,b,hTrip,ha,hb⟩ := F.left_middle_edges hv
    obtain ⟨u,hu,w,hw,hSee,hEqual,hLower⟩ := Trace.exposed_vertex_horizontal_shortcut
      F.loopTrace T hX hIn hCompact hExterior F.loopTrace_subset_region ha hb hMinTrace
    obtain ⟨path,hPath,hShort⟩ := shorter_pointWalk_of_metric_shortcut F.first_walk hTrip hu hw hSee
      (horizontal_shortcut_strict T hEqual hLower)
    exact (not_lt_of_ge (hFirst path hPath)) hShort
  · obtain ⟨a,b,hTrip,hb,ha⟩ := F.right_middle_edges hv
    obtain ⟨w,hw,u,hu,hSee,hEqual,hLower⟩ := Trace.exposed_vertex_horizontal_shortcut
      F.loopTrace T hX hIn hCompact hExterior F.loopTrace_subset_region hb ha hMinTrace
    have hU : u ∈ openSegment ℝ (Q.pt a) (Q.pt v) := by rwa [openSegment_symm]
    have hW : w ∈ openSegment ℝ (Q.pt v) (Q.pt b) := by rwa [openSegment_symm]
    have hVis : Sees R u w := by rwa [Sees,segment_symm]
    have hStrict := horizontal_shortcut_strict T hEqual hLower
    rw [euclideanDistance_comm w u,euclideanDistance_comm w (Q.pt v),
      euclideanDistance_comm (Q.pt v) u,add_comm] at hStrict
    obtain ⟨path,hPath,hShort⟩ := shorter_pointWalk_of_metric_shortcut F.second_walk hTrip hU hW hVis hStrict
    exact (not_lt_of_ge (hSecond path hPath)) hShort

end

end ConvexLean.PolygonVisibility.ParentJournal
