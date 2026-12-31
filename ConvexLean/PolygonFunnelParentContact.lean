import ConvexLean.PolygonFunnelCuspParent
import ConvexLean.PolygonFunnelCandidate

/-! The actual parent belongs to one of the five candidate positions:
the portal endpoints, the cusp, or an internal corner of either arm. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped List
open PolygonWinding

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {root p q t : Fin n}

theorem FunnelFace.target_not_near (G : FunnelFace P R root p q t) :
    P.pt t ∉ G.split.near := by
  intro ht
  have hFar : P.pt t ∈ G.split.far := G.triangleInFar (subset_convexHull ℝ _ (by simp))
  exact G.negativeSide.ne (segment_collinear (G.split.shared ▸
    (show P.pt t ∈ G.split.near ∩ G.split.far from ⟨ht,hFar⟩)))

theorem FunnelFace.portal_vertex_ne_target (G : FunnelFace P R root p q t) :
    p ≠ t ∧ q ≠ t := by
  constructor <;> intro h <;> apply G.target_not_near <;> rw [← congrArg P.pt h]
  · exact (show P.pt p ∈ G.split.near ∩ G.split.far from G.split.shared.symm ▸ left_mem_segment ℝ _ _).1
  · exact (show P.pt q ∈ G.split.near ∩ G.split.far from G.split.shared.symm ▸ right_mem_segment ℝ _ _).1

theorem FunnelFace.parent_mem_cycle (G : FunnelFace P R root p q t)
    {F : RootPaths P R root} (B : FunnelBoundary F p q) {v : Fin n}
    (hv : v ≠ t) (hParent : F.paths t = F.paths v ++ [t]) : v ∈ B.cycleVertices := by
  obtain ⟨e,he,hEnd⟩ := B.chosen_predecessor_on_trace G.sides G.generalPosition
    G.distinctAbscissae G.leftNeighborhood G.compact G.exteriorConnected G.exteriorFarLeft
    G.split G.rootNear G.farConnected G.anchor hv hParent G.triangleInFar G.negativeSide.ne
  obtain ⟨i,rfl⟩ := (Trace.mem_ofCycle_edges B.cycleVertices_nodup _).mp he
  rcases hEnd with rfl | rfl <;> exact List.getElem_mem _

/-- A visible chord from a near-side vertex distinct from the portal
endpoints to the new vertex crosses the relative interior of the portal. -/
theorem FunnelFace.near_chord_crosses (G : FunnelFace P R root p q t)
    {v : Fin n} (hNear : P.pt v ∈ G.split.near)
    (hvp : v ≠ p) (hvq : v ≠ q) (hVisible : Sees R (P.pt v) (P.pt t)) :
    VisibilityTest.Crosses (P.pt v) (P.pt t) (P.pt p) (P.pt q) := by
  have hVT : v ≠ t := by
    intro h
    apply G.target_not_near
    rwa [← congrArg P.pt h]
  have hFar : P.pt t ∈ G.split.far := G.triangleInFar (subset_convexHull ℝ _ (by simp))
  have hCover : segment ℝ (P.pt v) (P.pt t) ⊆ G.split.near ∪ G.split.far := by
    rw [G.split.cover]
    exact hVisible
  obtain ⟨w,hw,hBoth⟩ := isPreconnected_closed_iff.mp (convex_segment (𝕜 := ℝ) (P.pt v) (P.pt t)).isPreconnected
    G.split.near G.split.far G.split.near_closed G.split.far_closed hCover
    ⟨P.pt v,left_mem_segment ℝ _ _,hNear⟩ ⟨P.pt t,right_mem_segment ℝ _ _,hFar⟩
  have hOnPortal : w ∈ segment ℝ (P.pt p) (P.pt q) := G.split.shared ▸ hBoth
  have hpq : p ≠ q := by
    intro he
    have hNeg := G.negativeSide
    rw [he] at hNeg
    simp [orient] at hNeg
  have hwV : P.pt v ≠ w := fun h =>
    G.generalPosition p q v hpq hvp.symm hvq.symm (segment_collinear (h.symm ▸ hOnPortal))
  have hwT : P.pt t ≠ w := fun h => G.target_not_near (h.symm ▸ hBoth.1)
  have hwOpen := mem_openSegment_of_ne_left_right hwV hwT hw
  have hVerts := VisibilityTest.openSegment_nonvertex G.generalPosition hVT hwOpen
  have hPortal := mem_openSegment_of_ne_left_right (hVerts p).symm (hVerts q).symm hOnPortal
  exact VisibilityTest.crosses_of_intersection hwOpen hPortal
    (fun h => G.generalPosition v t p hVT hvp G.portal_vertex_ne_target.1.symm h.1)
    (fun h => G.negativeSide.ne h.2)

theorem FunnelFace.chosen_parent_crosses (G : FunnelFace P R root p q t)
    {F : RootPaths P R root} (B : FunnelBoundary F p q) {v : Fin n}
    (hvt : v ≠ t) (hvp : v ≠ p) (hvq : v ≠ q)
    (hParent : F.paths t = F.paths v ++ [t]) :
    VisibilityTest.Crosses (P.pt v) (P.pt t) (P.pt p) (P.pt q) :=
  G.near_chord_crosses
    (B.trace_stays_near G.sides G.leftNeighborhood G.compact G.split G.rootNear
      (B.trace_support_of_mem_cycle (G.parent_mem_cycle B hvt hParent)))
    hvp hvq (F.treeEdge_visible (F.tree_edge_from_last_parent hParent))

private theorem interior_member_has_corner {V : Type*} {xs : List V} {c v s : V}
    (hHead : xs.head? = some c) (hLast : xs.getLast? = some s)
    (hv : v ∈ xs) (hvc : v ≠ c) (hvs : v ≠ s) :
    ∃ a b, [a,v,b] <:+: xs := by
  obtain ⟨pre,post,hSplit⟩ := List.mem_iff_append.mp hv
  have hPre : pre ≠ [] := by
    intro he
    exact hvc (Option.some.inj (by simpa [hSplit,he] using hHead))
  have hPost : post ≠ [] := by
    intro he
    exact hvs (Option.some.inj (by simpa [hSplit,he] using hLast))
  obtain ⟨front,a,hFront⟩ : ∃ front a, pre = front ++ [a] := by
    cases he : pre.reverse with
    | nil =>
      have hNil : pre = [] := by simpa only [List.reverse_reverse,List.reverse_nil] using congrArg List.reverse he
      exact (hPre hNil).elim
    | cons a rev =>
      exact ⟨rev.reverse,a,by simpa only [List.reverse_reverse,List.reverse_cons] using congrArg List.reverse he⟩
  cases post with
  | nil => exact (hPost rfl).elim
  | cons b rest =>
    exact ⟨a,b,front,rest,by rw [hSplit,hFront]; simp [List.append_assoc]⟩

theorem FunnelBoundary.parent_position_of_mem {F : RootPaths P R root}
    (B : FunnelBoundary F p q) {v : Fin n}
    (hv : v ∈ B.cycleVertices) (hvp : v ≠ p) (hvq : v ≠ q) :
    v = B.cusp ∨ (∃ a b, [a,v,b] <:+: B.leftArm) ∨ (∃ a b, [a,v,b] <:+: B.rightArm) := by
  by_cases hvc : v = B.cusp
  · exact Or.inl hvc
  have hRightTip : B.rightArm.getLast? = some q := B.reflectedSwapped.leftArm_tip
  rcases List.mem_append.mp hv with hl | hr
  · exact Or.inr (Or.inl (interior_member_has_corner rfl B.leftArm_tip hl hvc hvp))
  · exact Or.inr (Or.inr (interior_member_has_corner rfl hRightTip
      (List.mem_cons_of_mem _ (List.mem_reverse.mp hr)) hvc hvq))

end

end ConvexLean.PolygonVisibility.ParentJournal
