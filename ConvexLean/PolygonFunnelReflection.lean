import ConvexLean.PolygonFunnelLeftBinary

/-! Reflecting the polygon and reversing its directed sides exchanges the
two funnel arms while preserving the chosen shortest paths. -/

namespace ConvexLean.PolygonVisibility

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

def reflectionHomeomorph : Point ≃ₜ Point where
  toFun := reflect
  invFun := reflect
  left_inv := fun p => by simp [reflect]
  right_inv := fun p => by simp [reflect]
  continuous_toFun := by unfold reflect; fun_prop
  continuous_invFun := by unfold reflect; fun_prop

def reflectedInput (P : Input n) : Input n := ⟨reflect ∘ P.pt,reflect_injective.comp P.distinct⟩

theorem reflect_segment (a b : Point) : reflect '' segment ℝ a b = segment ℝ (reflect a) (reflect b) :=
  image_segment ℝ reflectMap.toAffineMap a b

theorem reflect_openSegment (a b : Point) :
    reflect '' openSegment ℝ a b = openSegment ℝ (reflect a) (reflect b) :=
  image_openSegment ℝ reflectMap.toAffineMap a b

theorem sees_reflected_iff (a b : Point) :
    Sees (reflect '' R) (reflect a) (reflect b) ↔ Sees R a b := by
  unfold Sees
  rw [← reflect_segment,Set.image_subset_image_iff reflect_injective]

private def flip : (Fin n × Fin n) ↪ (Fin n × Fin n) := (Equiv.prodComm (Fin n) (Fin n)).toEmbedding

/-- Reflection reverses the direction of each boundary side. -/
def PolygonSides.reflected (S : PolygonSides P R) : PolygonSides (reflectedInput P) (reflect '' R) := by
  have hFront : reflect '' frontier R = frontier (reflect '' R) := reflectionHomeomorph.image_frontier R
  refine ⟨S.sides.map flip,reflectionHomeomorph.isClosed_image.mpr S.closed,?_,?_,?_,?_,?_⟩
  · intro v
    rw [← hFront]
    exact ⟨P.pt v,S.vertices v,rfl⟩
  · intro e he
    obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp he
    exact (S.distinctEndpoints f hf).symm
  · intro e he
    obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp he
    change segment ℝ (reflect (P.pt f.2)) (reflect (P.pt f.1)) ⊆ frontier (reflect '' R)
    rw [← hFront,← reflect_segment,segment_symm]
    exact Set.image_mono (S.onFrontier f hf)
  · intro x hx
    rw [← hFront] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    obtain ⟨f,hf,hSeg⟩ := S.cover y hy
    refine ⟨flip f,Finset.mem_map.mpr ⟨f,hf,rfl⟩,?_⟩
    change reflect y ∈ segment ℝ (reflect (P.pt f.2)) (reflect (P.pt f.1))
    rw [← reflect_segment,segment_symm]
    exact ⟨y,hSeg,rfl⟩
  · intro e he f hf x hNot hOnE hOnF
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp he
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hf
    obtain ⟨y,rfl⟩ := reflectionHomeomorph.surjective x
    change reflect y ∈ segment ℝ (reflect (P.pt a.2)) (reflect (P.pt a.1)) at hOnE
    change reflect y ∈ segment ℝ (reflect (P.pt b.2)) (reflect (P.pt b.1)) at hOnF
    rw [← reflect_segment,segment_symm] at hOnE hOnF
    obtain ⟨u,hu,hU⟩ := hOnE
    obtain ⟨v,hv,hV⟩ := hOnF
    exact congrArg flip (S.uniqueSide a ha b hb y (fun i hi => hNot i (congrArg reflect hi))
      (reflect_injective hU ▸ hu) (reflect_injective hV ▸ hv))

theorem PolygonSides.leftNeighborhood_reflected (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) :
    S.reflected.LeftNeighborhood := by
  intro edge hEdge y hy
  have hMember : edge ∈ S.sides.map flip := hEdge
  obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hMember
  change y ∈ openSegment ℝ (reflect (P.pt e.2)) (reflect (P.pt e.1)) at hy
  rw [← reflect_openSegment,openSegment_symm] at hy
  obtain ⟨x,hx,rfl⟩ := hy
  obtain ⟨δ,hδ,hNeighborhood⟩ := hLeft e he x hx
  let f := reflectionHomeomorph
  have hPre : f.symm ⁻¹' Metric.ball x δ ∈ nhds (f x) := by
    apply f.symm.continuous.continuousAt.preimage_mem_nhds
    rw [f.symm_apply_apply]
    exact Metric.ball_mem_nhds x hδ
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp hPre
  refine ⟨r,hr,fun z hz => ?_⟩
  let y := f.symm z
  have hyBall : y ∈ Metric.ball x δ := hBall hz
  have hyEq : reflect y = z := f.apply_symm_apply z
  have hOrient : orient (reflect (P.pt e.2)) (reflect (P.pt e.1)) z =
      orient (P.pt e.1) (P.pt e.2) y := by
    rw [← hyEq,orient_reflect,orient_swap (P.pt e.2),neg_neg]
  change (0 < orient (reflect (P.pt e.2)) (reflect (P.pt e.1)) z → _) ∧
    (orient (reflect (P.pt e.2)) (reflect (P.pt e.1)) z < 0 → _)
  rw [hOrient]
  exact ⟨fun hyPos => ⟨y,(hNeighborhood y hyBall).1 hyPos,hyEq⟩,
    fun hyNeg ⟨w,hw,hwEq⟩ => (hNeighborhood y hyBall).2 hyNeg ((reflect_injective (hwEq.trans hyEq.symm)) ▸ hw)⟩

end

end ConvexLean.PolygonVisibility

namespace ConvexLean.PolygonVisibility.ParentJournal

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {root : Fin n}

private theorem reflected_walk_iff {a b : Fin n} {path : List (Fin n)} :
    VertexWalk (reflectedInput P) (reflect '' R) a b path ↔ VertexWalk P R a b path := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil _
    | cons hEdge _ ih => exact .cons ((sees_reflected_iff _ _).mp hEdge) ih
  · intro h
    induction h with
    | nil => exact .nil _
    | cons hEdge _ ih => exact .cons ((sees_reflected_iff _ _).mpr hEdge) ih

private theorem euclideanDistance_reflect (a b : Point) :
    euclideanDistance (reflect a) (reflect b) = euclideanDistance a b := by
  unfold euclideanDistance reflect
  congr 1
  ring

private theorem walkDistance_reflected (P : Input n) (a : Fin n) (path : List (Fin n)) :
    walkDistance (reflectedInput P) a path = walkDistance P a path := by
  induction path generalizing a with
  | nil => rfl
  | cons b rest ih =>
    simp only [walkDistance,ih]
    exact congrArg (· + walkDistance P b rest) (euclideanDistance_reflect (P.pt a) (P.pt b))

/-- Isometric reflection preserves every chosen shortest vertex list. -/
def RootPaths.reflected (F : RootPaths P R root) : RootPaths (reflectedInput P) (reflect '' R) root where
  paths := F.paths
  feasible := fun v => reflected_walk_iff.mpr (F.feasible v)
  nodup := F.nodup
  shortest := fun v xs h => by
    simpa only [walkDistance_reflected] using F.shortest v xs (reflected_walk_iff.mp h)
  unique := fun v xs h hSimple hMin =>
    F.unique v xs (reflected_walk_iff.mp h) hSimple
      (fun ys hy => by simpa only [walkDistance_reflected] using hMin ys (reflected_walk_iff.mpr hy))

/-- Reflection exchanges the arms and reverses the portal order. -/
def FunnelBoundary.reflectedSwapped {F : RootPaths P R root} {p q : Fin n} (B : FunnelBoundary F p q) :
    FunnelBoundary F.reflected q p where
  cusp := B.cusp
  u := B.v
  v := B.u
  left := B.right
  right := B.left
  different := B.different.symm
  left_path := B.right_path
  right_path := B.left_path
  portal := (sees_reflected_iff _ _).mpr (by rw [Sees,segment_symm]; exact B.portal)

end

end ConvexLean.PolygonVisibility.ParentJournal
