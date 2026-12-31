import ConvexLean.PolygonTriangleIntersections

/-! Every actual shared face edge is a strict interior portal, and an
original boundary edge cannot be a portal. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal

open Projection (triangle)
open scoped Topology

noncomputable section

variable {n faces : ℕ} {P : Input n} {R : Set Point}

theorem RawTriangles.shared_edge_open_subset_interior (T : RawTriangles n faces)
    (hClockwise : ∀ i, T.faceTurn P i < 0) (hMesh : T.Conforming P)
    (hCover : (⋃ i, T.faceRegion P i) = R) (hClosed : IsClosed R)
    {e f : Entry faces} (hNe : e.face ≠ f.face) (hShared : T.sharedEdge e f) :
    openSegment ℝ (P.pt (T.occurrence e).first) (P.pt (T.occurrence e).second) ⊆ interior R := by
  let a := P.pt (T.occurrence e).first
  let b := P.pt (T.occurrence e).second
  let c := P.pt (T.opposite e)
  let d := P.pt (T.opposite f)
  obtain ⟨hFirst,hSecond⟩ := T.clockwise_shared_reversed hClockwise hMesh hNe hShared
  have hTurnE : 0 < orient b a c := by
    rw [orient_swap b a]
    exact neg_pos.mpr ((T.occurrence_turn P e).trans_lt (hClockwise e.face))
  have hTurnF : 0 < orient a b d := by
    change 0 < orient (P.pt (T.occurrence e).first) (P.pt (T.occurrence e).second) _
    rw [hFirst,hSecond,orient_swap]
    exact neg_pos.mpr ((T.occurrence_turn P f).trans_lt (hClockwise f.face))
  have hRegionE : triangle b a c = T.faceRegion P e.face :=
    (triangle_swap_first a b c).trans (T.occurrence_region P e)
  have hRegionF : triangle a b d = T.faceRegion P f.face := by
    change triangle (P.pt (T.occurrence e).first) (P.pt (T.occurrence e).second) d = _
    rw [hFirst,hSecond,triangle_swap_first,T.occurrence_region]
  have hIn (g : Entry faces) : T.faceRegion P g.face ⊆ R := fun _ hx =>
    hCover ▸ Set.mem_iUnion.mpr ⟨g.face,hx⟩
  intro z hz
  have hz' : z ∈ openSegment ℝ b a := by rwa [openSegment_symm]
  obtain ⟨r,hr,hNearE⟩ := triangle_interior_near_open_base hTurnE hz'
  obtain ⟨s,hs,hNearF⟩ := triangle_interior_near_open_base hTurnF hz
  let δ := min r s
  have hδ : 0 < δ := lt_min hr hs
  have hPos (y : Point) (hy : y ∈ Metric.ball z δ) (h : 0 < orient a b y) : y ∈ R :=
    hIn f (hRegionF ▸ interior_subset (hNearF y (Metric.ball_subset_ball (min_le_right _ _) hy) h))
  have hNeg (y : Point) (hy : y ∈ Metric.ball z δ) (h : orient a b y < 0) : y ∈ R := by
    have h' : 0 < orient b a y := by rw [orient_swap b a]; exact neg_pos.mpr h
    exact hIn e (hRegionE ▸ interior_subset (hNearE y (Metric.ball_subset_ball (min_le_left _ _) hy) h'))
  apply mem_interior_iff_mem_nhds.mpr
  refine Filter.mem_of_superset (Metric.ball_mem_nhds z hδ) (fun y hy => ?_)
  rcases lt_trichotomy (orient a b y) 0 with h | h | h
  · exact hNeg y hy h
  · let A := Metric.ball z δ ∩ {w : Point | 0 < orient a b w}
    have hA : A ⊆ R := fun w hw => hPos w hw.1 hw.2
    have hLim : y ∈ closure A := by
      apply mem_closure_iff_nhds.mpr
      intro U hU
      obtain ⟨w,hw,hWP⟩ := PolygonWinding.left_halfball_reaches h hTurnF
        (Filter.inter_mem hU (Metric.isOpen_ball.mem_nhds hy))
      exact ⟨w,hw.1,hw.2,hWP⟩
    exact closure_minimal hA hClosed hLim
  · exact hPos y hy h

private theorem rotate_zero : finRotate 3 (0 : Fin 3) = 1 := by decide
private theorem rotate_one : finRotate 3 (1 : Fin 3) = 2 := by decide
private theorem rotate_two : finRotate 3 (2 : Fin 3) = 0 := by decide

theorem RawTriangles.same_face_shared_eq (T : RawTriangles n faces) (hMesh : T.Conforming P)
    {e f : Entry faces} (hFace : e.face = f.face) (hShared : T.sharedEdge e f) : e = f := by
  rcases e with ⟨i,k⟩
  rcases f with ⟨j,l⟩
  change i = j at hFace
  subst j
  let a := (T.get i).get 0
  let b := (T.get i).get 1
  let c := (T.get i).get 2
  have hTurn : orient (P.pt a) (P.pt b) (P.pt c) ≠ 0 := hMesh.nondegenerate i
  have hab : a ≠ b := fun h => hTurn (by rw [h]; simp [orient])
  have hac : a ≠ c := fun h => hTurn (by rw [h]; simp [orient])
  have hbc : b ≠ c := fun h => hTurn (by rw [h]; simp [orient,mul_comm])
  dsimp only [a,b,c] at hab hac hbc
  have hKeys := (EdgeOccurrence.key_eq_iff _ _).mp hShared
  fin_cases k <;> fin_cases l <;>
    simp [RawTriangles.occurrence,rotate_zero,rotate_one,rotate_two,
      hab,hac,hbc,Ne.symm hab,Ne.symm hac,Ne.symm hbc] at hKeys ⊢

theorem RawTriangles.boundary_entry_has_no_neighbor (T : RawTriangles n faces)
    (S : PolygonSides P R) (hCover : (⋃ i, T.faceRegion P i) = R)
    (hClockwise : ∀ i, T.faceTurn P i < 0) (hMesh : T.Conforming P)
    {a b : Fin n} (hSide : (a,b) ∈ S.sides)
    {e : Entry faces} (ha : (T.occurrence e).first = b) (hb : (T.occurrence e).second = a) :
    (buildLinks T).get e.address = none := by
  cases h : (buildLinks T).get e.address with
  | none => rfl
  | some f =>
    obtain ⟨hNe,hShared⟩ := (T.conforming_buildLinks_get hMesh e f).mp h
    have hDifferent : e.face ≠ f.face := fun hf => hNe (T.same_face_shared_eq hMesh hf hShared).symm
    have hPortal := T.shared_edge_open_subset_interior hClockwise hMesh hCover S.closed hDifferent hShared
    rw [ha,hb] at hPortal
    let z := (1/2 : ℝ) • P.pt b+(1/2 : ℝ) • P.pt a
    have hz : z ∈ openSegment ℝ (P.pt b) (P.pt a) := ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
    have hSeg : z ∈ segment ℝ (P.pt a) (P.pt b) := by
      rw [segment_symm]
      exact openSegment_subset_segment ℝ _ _ hz
    have hInside := hPortal hz
    exact ((mem_frontier_iff_notMem_interior (interior_subset hInside)).mp (S.onFrontier (a,b) hSide hSeg) hInside).elim

end

end ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal
