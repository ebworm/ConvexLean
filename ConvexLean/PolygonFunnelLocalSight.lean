import ConvexLean.PolygonFunnelVisibleArm

/-! The geometry of the entering portal supplies both convex arm caps
and certifies the constant-size test for either internal candidate. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped List
open PolygonWinding

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {root p q t : Fin n}

/-- Geometric information about a face reached through a directed portal.
The opposite vertex of the face is strictly to the right of the portal. -/
structure FunnelFace (P : Input n) (R : Set Point) (root p q t : Fin n) where
  sides : PolygonSides P R
  leftNeighborhood : sides.LeftNeighborhood
  generalPosition : Projection.GeneralPosition P
  distinctAbscissae : Function.Injective fun u => (P.pt u).1
  compact : IsCompact R
  exteriorConnected : IsPreconnected Rᶜ
  exteriorFarLeft : ∃ x ∉ R, ∀ u, x.1 < (P.pt u).1
  split : PortalSplit R (P.pt p) (P.pt q)
  rootNear : P.pt root ∈ split.near
  farConnected : IsPreconnected (split.far \ segment ℝ (P.pt p) (P.pt q))
  triangleInFar : Projection.triangle (P.pt p) (P.pt q) (P.pt t) ⊆ split.far
  negativeSide : orient (P.pt p) (P.pt q) (P.pt t) < 0

private theorem reflect_cell (a b c : Point) :
    reflect '' Projection.triangle a b c = Projection.triangle (reflect b) (reflect a) (reflect c) := by
  change reflectMap '' convexHull ℝ ({a,b,c} : Set Point) =
    convexHull ℝ ({reflect b,reflect a,reflect c} : Set Point)
  rw [reflectMap.image_convexHull]
  simp only [Set.image_insert_eq,Set.image_singleton]
  exact congrArg (convexHull ℝ) (Set.insert_comm _ _ _)

/-- The same face geometry in reflected coordinates, with its portal
direction reversed. -/
def FunnelFace.reflected (G : FunnelFace P R root p q t) :
    FunnelFace (reflectedInput P) (reflect '' R) root q p t where
  sides := G.sides.reflected
  leftNeighborhood := G.sides.leftNeighborhood_reflected G.leftNeighborhood
  generalPosition := by
    intro i j k hij hik hjk
    change orient (reflect (P.pt i)) (reflect (P.pt j)) (reflect (P.pt k)) ≠ 0
    rw [orient_reflect]
    exact neg_ne_zero.mpr (G.generalPosition i j k hij hik hjk)
  distinctAbscissae := G.distinctAbscissae
  compact := G.compact.image reflectionHomeomorph.continuous
  exteriorConnected := by
    change IsPreconnected (reflectionHomeomorph '' R)ᶜ
    rw [← Set.image_compl_eq reflectionHomeomorph.bijective]
    exact reflectionHomeomorph.isPreconnected_image.mpr G.exteriorConnected
  exteriorFarLeft := by
    obtain ⟨x,hx,hFar⟩ := G.exteriorFarLeft
    refine ⟨reflect x,?_,hFar⟩
    rintro ⟨y,hy,hEq⟩
    exact hx (reflect_injective hEq ▸ hy)
  split := G.split.reflectedSwapped
  rootNear := ⟨P.pt root,G.rootNear,rfl⟩
  farConnected := by
    change IsPreconnected (G.split.reflectedSwapped.far \ segment ℝ (reflect (P.pt q)) (reflect (P.pt p)))
    rw [← G.split.reflectedSwapped_far_off_portal]
    exact reflectionHomeomorph.isPreconnected_image.mpr G.farConnected
  triangleInFar := by
    change Projection.triangle (reflect (P.pt q)) (reflect (P.pt p)) (reflect (P.pt t)) ⊆ reflect '' G.split.far
    rw [← reflect_cell]
    exact Set.image_mono G.triangleInFar
  negativeSide := by
    change orient (reflect (P.pt q)) (reflect (P.pt p)) (reflect (P.pt t)) < 0
    rw [orient_reflect,orient_swap (P.pt q),neg_neg]
    exact G.negativeSide

theorem FunnelFace.anchor (G : FunnelFace P R root p q t) :
    ∃ x ∈ G.split.far \ segment ℝ (P.pt p) (P.pt q), x ∈ frontier R := by
  refine ⟨P.pt t,⟨G.triangleInFar (subset_convexHull ℝ _ (by simp)),?_⟩,G.sides.vertices t⟩
  exact fun hz => G.negativeSide.ne (segment_collinear hz)

theorem FunnelFace.winding_geometry (G : FunnelFace P R root p q t)
    {F : RootPaths P R root} (B : FunnelBoundary F p q) :
    ∃ value : ℤ, value ≠ 0 ∧ (∀ e ∈ B.trace.edges, B.trace.LeftEdgeWinding P e value) ∧
      0 < orient (P.pt B.cusp) (P.pt p) (P.pt q) := by
  obtain ⟨value,hNZ,hWind⟩ := B.left_winding_of_right_triangle G.sides G.generalPosition
    G.distinctAbscissae G.leftNeighborhood G.compact G.exteriorConnected G.exteriorFarLeft
    G.split G.rootNear G.farConnected G.anchor G.triangleInFar G.negativeSide
  have hPQ : p ≠ q := by
    intro h
    have hNeg := G.negativeSide
    rw [h] at hNeg
    simp [orient] at hNeg
  have hCP : B.cusp ≠ p := (B.leftCap B.leftArm_length_ge_two).distinct _
    (B.leftCap_has_closing B.leftArm_length_ge_two)
  have hCQ : B.cusp ≠ q := (B.right_tail_disjoint_leftArm B.right_tip_mem
    (b := B.cusp) (by simp [FunnelBoundary.leftArm])).symm
  have hTurn := B.terminal_turn_positive G.sides G.generalPosition G.distinctAbscissae
    G.leftNeighborhood G.compact G.exteriorConnected G.exteriorFarLeft hWind hNZ
    (G.generalPosition _ _ _ hCP hCQ hPQ)
  exact ⟨value,hNZ,hWind,hTurn⟩

private theorem convex_reflect {A : Set Point} (h : Convex ℝ A) : Convex ℝ (reflect '' A) := by
  intro x hx y hy a b ha hb hSum
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  refine ⟨a • u+b • v,h hu hv ha hb hSum,Prod.ext rfl ?_⟩
  change -(a*u.2+b*v.2) = a*(-u.2)+b*(-v.2)
  ring

/-- An internal left-arm candidate accepted by the signed tangent and portal
tests is a valid predecessor candidate. Both caps are justified by the face. -/
theorem FunnelFace.visible_left (G : FunnelFace P R root p q t)
    {F : RootPaths P R root} (B : FunnelBoundary F p q) {a v b : Fin n}
    (hTrip : [a,v,b] <:+: B.leftArm)
    (hIncoming : orient (P.pt a) (P.pt v) (P.pt t) < 0)
    (hOutgoing : 0 < orient (P.pt v) (P.pt b) (P.pt t))
    (hCross : VisibilityTest.Crosses (P.pt v) (P.pt t) (P.pt p) (P.pt q)) :
    Sees R (P.pt v) (P.pt t) := by
  obtain ⟨value,hNZ,hWind,hTurn⟩ := G.winding_geometry B
  let H := G.reflected
  let C := B.reflectedSwapped
  obtain ⟨other,hOtherNZ,hOtherWind,hOtherTurn⟩ := H.winding_geometry C
  have hConvex : Convex ℝ B.rightSightCap := convex_reflect
    (C.leftSightCap_convex H.sides H.generalPosition H.distinctAbscissae H.leftNeighborhood H.compact
      H.exteriorConnected H.exteriorFarLeft hOtherWind hOtherNZ hOtherTurn)
  have hAway : P.pt v ∉ B.rightSightCap := by
    rintro ⟨w,hw,hEq⟩
    have hSame : w = reflect (P.pt v) := reflect_injective (by simpa [reflect] using hEq)
    subst w
    exact C.right_tail_outside_leftCap H.sides H.generalPosition H.distinctAbscissae
      H.leftNeighborhood H.compact H.exteriorConnected H.exteriorFarLeft hOtherWind hOtherNZ hOtherTurn
      (middle_vertex_mem_tail hTrip) (C.leftSightCap_subset_filled hw)
  exact B.left_tangent_candidate_visible G.sides G.generalPosition G.distinctAbscissae
    G.leftNeighborhood G.compact G.exteriorConnected G.exteriorFarLeft G.split G.rootNear
    G.triangleInFar G.negativeSide hWind hNZ hTurn hConvex hAway hTrip hIncoming hOutgoing hCross

/-- The mirrored signs certify a visible internal right-arm candidate. -/
theorem FunnelFace.visible_right (G : FunnelFace P R root p q t)
    {F : RootPaths P R root} (B : FunnelBoundary F p q) {a v b : Fin n}
    (hTrip : [a,v,b] <:+: B.rightArm)
    (hIncoming : 0 < orient (P.pt a) (P.pt v) (P.pt t))
    (hOutgoing : orient (P.pt v) (P.pt b) (P.pt t) < 0)
    (hCross : VisibilityTest.Crosses (P.pt v) (P.pt t) (P.pt p) (P.pt q)) :
    Sees R (P.pt v) (P.pt t) := by
  apply (sees_reflected_iff _ _).mp
  apply G.reflected.visible_left B.reflectedSwapped hTrip
  · change orient (reflect (P.pt a)) (reflect (P.pt v)) (reflect (P.pt t)) < 0
    rw [orient_reflect]
    exact neg_neg_of_pos hIncoming
  · change 0 < orient (reflect (P.pt v)) (reflect (P.pt b)) (reflect (P.pt t))
    rw [orient_reflect]
    exact neg_pos.mpr hOutgoing
  · change VisibilityTest.Crosses (reflect (P.pt v)) (reflect (P.pt t)) (reflect (P.pt q)) (reflect (P.pt p))
    rcases hCross with ⟨hFirst,hSecond⟩
    constructor
    · rw [orient_reflect,orient_reflect,neg_mul_neg,mul_comm]
      exact hFirst
    · rw [orient_reflect,orient_reflect,orient_swap (P.pt q),orient_swap (P.pt q),neg_neg,neg_neg]
      exact hSecond

end

end ConvexLean.PolygonVisibility.ParentJournal
