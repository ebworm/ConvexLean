import ConvexLean.PolygonCorner
import ConvexLean.PolygonCliqueGeometry
import ConvexLean.PolygonFanWords
import ConvexLean.EmptyCoordinates

/-! Closed polygon sides and visibility are preserved by horizontal shear. -/
namespace ConvexLean.PolygonVisibility

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

private theorem shear_segment (k : ℝ) (a b : Point) :
    shear k '' segment ℝ a b = segment ℝ (shear k a) (shear k b) :=
  image_segment ℝ (shearMap k).toAffineMap a b

private theorem shear_openSegment (k : ℝ) (a b : Point) :
    shear k '' openSegment ℝ a b = openSegment ℝ (shear k a) (shear k b) :=
  image_openSegment ℝ (shearMap k).toAffineMap a b

theorem sees_shear_iff (k : ℝ) (a b : Point) :
    Sees (shear k '' R) (shear k a) (shear k b) ↔ Sees R a b := by
  unfold Sees
  rw [← shear_segment, Set.image_subset_image_iff (shear_injective k)]

theorem visibleClique_sheared_iff (s : Finset (Fin n)) :
    VisibleClique (shear (shearCoefficient P) '' R) (sheared P) s ↔ VisibleClique R P s := by
  unfold VisibleClique
  simp only [sheared, sees_shear_iff]

def PolygonSides.sheared (S : PolygonSides P R) : PolygonSides (ConvexLean.sheared P) (shear (shearCoefficient P) '' R) := by
  let k := shearCoefficient P
  let f := shearHomeomorph k
  have hFront : shear k '' frontier R = frontier (shear k '' R) := f.image_frontier R
  refine ⟨S.sides, f.isClosed_image.mpr S.closed, ?_, S.distinctEndpoints, ?_, ?_, ?_⟩
  · intro i
    rw [← hFront]
    exact ⟨P.pt i, S.vertices i, rfl⟩
  · intro side he
    change segment ℝ (shear k (P.pt side.1)) (shear k (P.pt side.2)) ⊆ frontier (shear k '' R)
    rw [← hFront, ← shear_segment]
    exact Set.image_mono (S.onFrontier side he)
  · intro x hx
    rw [← hFront] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨side, he, hs⟩ := S.cover y hy
    refine ⟨side, he, ?_⟩
    change shear k y ∈ segment ℝ (shear k (P.pt side.1)) (shear k (P.pt side.2))
    rw [← shear_segment]
    exact ⟨y, hs, rfl⟩
  · intro s hs t ht x hNot hsX htX
    obtain ⟨y, rfl⟩ := f.surjective x
    apply S.uniqueSide s hs t ht y (fun i hi => hNot i (congrArg (shear k) hi))
    · change shear k y ∈ segment ℝ (shear k (P.pt s.1)) (shear k (P.pt s.2)) at hsX
      rw [← shear_segment] at hsX
      obtain ⟨w, hw, hEq⟩ := hsX
      exact (shear_injective k hEq) ▸ hw
    · change shear k y ∈ segment ℝ (shear k (P.pt t.1)) (shear k (P.pt t.2)) at htX
      rw [← shear_segment] at htX
      obtain ⟨w, hw, hEq⟩ := htX
      exact (shear_injective k hEq) ▸ hw

theorem PolygonSides.leftNeighborhood_sheared (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) :
    S.sheared.LeftNeighborhood := by
  let k := shearCoefficient P
  let f := shearHomeomorph k
  intro side hSide y hy
  change y ∈ openSegment ℝ (shear k (P.pt side.1)) (shear k (P.pt side.2)) at hy
  rw [← shear_openSegment] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  obtain ⟨δ, hδ, hLocal⟩ := hLeft side hSide x hx
  have hPre : f.symm ⁻¹' Metric.ball x δ ∈ nhds (f x) := by
    apply f.symm.continuous.continuousAt.preimage_mem_nhds
    rw [f.symm_apply_apply]
    exact Metric.ball_mem_nhds _ hδ
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp hPre
  refine ⟨r, hr, fun z hz => ?_⟩
  change z ∈ Metric.ball (f x) r at hz
  let w := f.symm z
  have hwBall : w ∈ Metric.ball x δ := hBall hz
  have hzEq : shear k w = z := f.apply_symm_apply z
  have hSideOrient : orient ((ConvexLean.sheared P).pt side.1) ((ConvexLean.sheared P).pt side.2) z =
      orient (P.pt side.1) (P.pt side.2) w := by
    change orient (shear k (P.pt side.1)) (shear k (P.pt side.2)) z = _
    rw [← hzEq, orient_shear]
  rw [hSideOrient]
  exact ⟨fun hzPos => ⟨w, (hLocal w hwBall).1 hzPos, hzEq⟩,
    fun hzNeg ⟨v, hv, hvEq⟩ => (hLocal w hwBall).2 hzNeg ((shear_injective k (hvEq.trans hzEq.symm)) ▸ hv)⟩

theorem PolygonSides.farLeft_of_compact (S : PolygonSides P R) (hR : IsCompact R) :
    ∃ z ∉ R, ∀ v, z.1 < (P.pt v).1 := by
  obtain ⟨b, hb⟩ := (hR.image continuous_fst).bddBelow
  have hLower {x : Point} (hx : x ∈ R) : b ≤ x.1 := hb ⟨x, hx, rfl⟩
  refine ⟨(b - 1, 0), fun h => ?_, fun v => ?_⟩
  · have hh := hLower h
    dsimp only at hh
    linarith
  · have hv : P.pt v ∈ R := S.closed.closure_eq ▸ frontier_subset_closure (S.vertices v)
    exact (sub_lt_self b (by norm_num)).trans_le (hLower hv)

theorem PolygonSides.exterior_sheared (hOutside : IsPreconnected Rᶜ) :
    IsPreconnected (shear (shearCoefficient P) '' R)ᶜ := by
  let f := shearHomeomorph (shearCoefficient P)
  change IsPreconnected (f '' R)ᶜ
  rw [← Set.image_compl_eq f.bijective]
  exact f.isPreconnected_image.mpr hOutside

structure PolygonSides.CyclicBoundary (S : PolygonSides P R) where
  next : Equiv.Perm (Fin n)
  incoming : ∀ p, (next.symm p, p) ∈ S.sides
  outgoing : ∀ p, (p, next p) ∈ S.sides
  distinctNeighbors : ∀ p, next.symm p ≠ next p
  incident : ∀ p e, e ∈ S.sides → (e.1 = p ∨ e.2 = p) → e = (next.symm p, p) ∨ e = (p, next p)

def PolygonSides.CyclicBoundary.sheared {S : PolygonSides P R} (B : S.CyclicBoundary) :
    S.sheared.CyclicBoundary := ⟨B.next, B.incoming, B.outgoing, B.distinctNeighbors, B.incident⟩

def PolygonSides.CyclicBoundary.fanModel {S : PolygonSides P R} (B : S.CyclicBoundary)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun v => (P.pt v).1)
    (hClosed : IsCompact R) (hOutside : IsPreconnected Rᶜ) (hLeft : S.LeftNeighborhood) : FanModel P R where
  boundary := S.toEmbeddedBoundary hGP
  horizontal := hX
  generalPosition := hGP
  exterior := hOutside
  farLeft := S.farLeft_of_compact hClosed
  angle p := S.localAngle hLeft hGP (B.incoming p) (B.outgoing p) (B.distinctNeighbors p) (B.incident p)

def PolygonSides.CyclicBoundary.shearedFanModel {S : PolygonSides P R} (B : S.CyclicBoundary)
    (hGP : Projection.GeneralPosition P) (hClosed : IsCompact R) (hOutside : IsPreconnected Rᶜ)
    (hLeft : S.LeftNeighborhood) : FanModel (ConvexLean.sheared P) (shear (shearCoefficient P) '' R) :=
  B.sheared.fanModel ((generalPosition_sheared_iff P).mpr hGP) (sheared_x_injective P)
    ((shearHomeomorph (shearCoefficient P)).isCompact_image.mpr hClosed)
    (PolygonSides.exterior_sheared hOutside) (S.leftNeighborhood_sheared hLeft)

end
end ConvexLean.PolygonVisibility
