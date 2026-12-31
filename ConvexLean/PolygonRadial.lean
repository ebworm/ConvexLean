import ConvexLean.PolygonBlockers
import ConvexLean.PolygonCliqueGeometry
import Mathlib.Analysis.Convex.Topology

/-! A visible segment can touch a polygon boundary edge away from its
endpoints only by sharing its line. -/

namespace ConvexLean.PolygonVisibility

theorem orientation_combination (a b u v : Point) {r s : ℝ} (h : r + s = 1) :
    orient a b (r • u + s • v) = r * orient a b u + s * orient a b v := by
  unfold orient
  change (b.1 - a.1) * (r * u.2 + s * v.2 - a.2) -
      (b.2 - a.2) * (r * u.1 + s * v.1 - a.1) = _
  linear_combination ((b.1 - a.1) * a.2 - (b.2 - a.2) * a.1) * h

theorem closed_edge_segment (a b : Point) : IsClosed (segment ℝ a b) := by
  rw [← convexHull_pair]
  exact (show ({a, b} : Set Point).Finite by simp).isClosed_convexHull ℝ

theorem point_ball_convex (x : Point) (ε : ℝ) : Convex ℝ (Metric.ball x ε) := by
  intro u hu v hv r s hr hs hSum
  rw [Metric.mem_ball, dist_eq_norm] at hu hv ⊢
  have he : (r • u + s • v) - x = r • (u - x) + s • (v - x) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hSum, one_smul]
  rw [he]
  calc
    _ ≤ ‖r • (u - x)‖ + ‖s • (v - x)‖ := norm_add_le _ _
    _ = r * ‖u - x‖ + s * ‖v - x‖ := by rw [norm_smul, norm_smul, Real.norm_of_nonneg hr, Real.norm_of_nonneg hs]
    _ ≤ r * max ‖u - x‖ ‖v - x‖ + s * max ‖u - x‖ ‖v - x‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hr)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hs)
    _ < ε := by rw [← add_mul, hSum, one_mul]; exact max_lt_iff.mpr ⟨hu, hv⟩

private theorem closed_side_of_frontier_line {R : Set Point} (hR : IsClosed R)
    {a b x y : Point} {ε : ℝ}
    (hLine : ∀ z ∈ Metric.ball x ε, z ∈ frontier R → orient a b z = 0)
    (hy : y ∈ Metric.ball x ε) (hyR : y ∈ R) (hySide : 0 < orient a b y) :
    Metric.ball x ε ∩ {z | 0 < orient a b z} ⊆ R := by
  intro z hz
  by_contra hzR
  have hyIn := (mem_interior_iff_notMem_frontier hyR).mpr (fun h => hySide.ne' (hLine y hy h))
  obtain ⟨w, hw, hwR⟩ := segment_meets_frontier hR hyIn (fun h => hzR (interior_subset h))
  have hwBall := (point_ball_convex x ε).segment_subset hy hz.1 hw
  obtain ⟨r, s, hr, hs, hSum, rfl⟩ := hw
  obtain ⟨_, hzSide⟩ := hz
  change 0 < orient a b z at hzSide
  let L := min (orient a b y) (orient a b z)
  have hL : 0 < L := lt_min hySide hzSide
  have hEval : L ≤ orient a b (r • y + s • z) := calc
    L = r * L + s * L := by rw [← add_mul, hSum, one_mul]
    _ ≤ r * orient a b y + s * orient a b z :=
      add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hr)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hs)
    _ = _ := (orientation_combination a b y z hSum).symm
  exact hL.not_ge (hEval.trans_eq (hLine _ hwBall hwR))

theorem locally_collinear_frontier {ι : Type*} [Finite ι] {R : Set Point} {a b x : Point}
    {boundary : ι → Set Point} (hClosed : ∀ i, IsClosed (boundary i))
    (hCover : frontier R ⊆ ⋃ i, boundary i)
    (hIncident : ∀ i, x ∈ boundary i → ∀ y ∈ boundary i, orient a b y = 0) :
    ∃ ε > 0, ∀ y ∈ Metric.ball x ε, y ∈ frontier R → orient a b y = 0 := by
  let isolated := ⋃ i : {i : ι // x ∉ boundary i}, boundary i.val
  have hIsoClosed : IsClosed isolated := isClosed_iUnion_of_finite (fun i => hClosed i.val)
  have hx : x ∈ isolatedᶜ := by
    intro h
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    exact i.property hi
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hIsoClosed.isOpen_compl.mem_nhds hx)
  refine ⟨ε, hε, fun y hy hyFrontier => ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hCover hyFrontier)
  by_cases h : x ∈ boundary i
  · exact hIncident i h y hi
  · exact (hball hy (Set.mem_iUnion.mpr ⟨⟨i, h⟩, hi⟩)).elim

private theorem side_point_near_on_segment {a b x u : Point} {ε : ℝ}
    (hε : 0 < ε) (hx : orient a b x = 0) (hu : 0 < orient a b u) :
    ∃ y, y ∈ Metric.ball x ε ∧ y ∈ segment ℝ x u ∧ 0 < orient a b y := by
  have hClosure : x ∈ closure (openSegment ℝ x u) :=
    segment_subset_closure_openSegment (left_mem_segment ℝ x u)
  obtain ⟨y, hyBall, hy⟩ := mem_closure_iff_nhds.mp hClosure _
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))
  refine ⟨y, hyBall, openSegment_subset_segment ℝ x u hy, ?_⟩
  obtain ⟨r, s, _, hs, hSum, rfl⟩ := hy
  rw [orientation_combination _ _ _ _ hSum, hx, mul_zero, zero_add]
  exact mul_pos hs hu

theorem visible_no_transverse_contact {R : Set Point} (hR : IsClosed R)
    {a b x u v : Point} {ε : ℝ} (hε : 0 < ε)
    (hx : x ∈ frontier R) (hxOn : orient a b x = 0) (hxSeg : x ∈ segment ℝ u v)
    (hLine : ∀ y ∈ Metric.ball x ε, y ∈ frontier R → orient a b y = 0)
    (hSee : Sees R u v) (hu : 0 < orient a b u) (hv : orient a b v < 0) : False := by
  have hxOn' : orient b a x = 0 := by rw [orient_swap b a, hxOn, neg_zero]
  have hv' : 0 < orient b a v := by rw [orient_swap b a]; exact neg_pos.mpr hv
  obtain ⟨l, hlBall, hl, hlPos⟩ := side_point_near_on_segment hε hxOn hu
  obtain ⟨r, hrBall, hr, hrPos⟩ := side_point_near_on_segment hε hxOn' hv'
  have hL : l ∈ R := hSee ((convex_segment u v).segment_subset hxSeg (left_mem_segment ℝ u v) hl)
  have hR' : r ∈ R := hSee ((convex_segment u v).segment_subset hxSeg (right_mem_segment ℝ u v) hr)
  have hLeft := closed_side_of_frontier_line hR hLine hlBall hL hlPos
  have hLine' : ∀ y ∈ Metric.ball x ε, y ∈ frontier R → orient b a y = 0 := by
    intro y hy hFront
    rw [orient_swap b a, hLine y hy hFront, neg_zero]
  have hRight := closed_side_of_frontier_line hR hLine' hrBall hR' hrPos
  have hBall : Metric.ball x ε ⊆ R := by
    intro z hz
    rcases lt_trichotomy 0 (orient a b z) with hPos | hZero | hNeg
    · exact hLeft ⟨hz, hPos⟩
    · have hSubset : openSegment ℝ z l ⊆ R := by
        intro w hw
        refine hLeft ⟨(point_ball_convex x ε).segment_subset hz hlBall (openSegment_subset_segment ℝ z l hw), ?_⟩
        change 0 < orient a b w
        obtain ⟨s, t, _, ht, hSum, rfl⟩ := hw
        rw [orientation_combination _ _ _ _ hSum, ← hZero, mul_zero, zero_add]
        exact mul_pos ht hlPos
      have hzClosure : z ∈ closure (openSegment ℝ z l) :=
        segment_subset_closure_openSegment (left_mem_segment ℝ z l)
      exact closure_minimal hSubset hR hzClosure
    · apply hRight
      refine ⟨hz, ?_⟩
      change 0 < orient b a z
      rw [orient_swap b a]
      exact neg_pos.mpr hNeg
  have hxInt := mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)) hBall)
  exact ((mem_frontier_iff_notMem_interior (interior_subset hxInt)).mp hx) hxInt

variable {n : Nat}

/-- For an embedded polygonal boundary, two edges meeting away from
vertices have a common supporting line. -/
structure EmbeddedBoundary (P : Input n) (R : Set Point) extends BoundaryModel P R where
  sameLine (a b u v : Fin n) (x : Point) (hxNonvertex : ∀ w, x ≠ P.pt w)
    (hx : x ∈ segment ℝ (P.pt a) (P.pt b)) (hx' : x ∈ segment ℝ (P.pt u) (P.pt v))
    (hFront : segment ℝ (P.pt a) (P.pt b) ⊆ frontier R)
    (hFront' : segment ℝ (P.pt u) (P.pt v) ⊆ frontier R) :
    ∀ y ∈ segment ℝ (P.pt u) (P.pt v), orient (P.pt a) (P.pt b) y = 0

theorem EmbeddedBoundary.localLine {P : Input n} {R : Set Point} (B : EmbeddedBoundary P R)
    {a b : Fin n} {x : Point} (hxNonvertex : ∀ w, x ≠ P.pt w)
    (hx : x ∈ segment ℝ (P.pt a) (P.pt b)) (hFront : segment ℝ (P.pt a) (P.pt b) ⊆ frontier R) :
    ∃ ε > 0, ∀ y ∈ Metric.ball x ε, y ∈ frontier R → orient (P.pt a) (P.pt b) y = 0 := by
  let I := {e : Fin n × Fin n // segment ℝ (P.pt e.1) (P.pt e.2) ⊆ frontier R}
  let edge : I → Set Point := fun i => segment ℝ (P.pt i.val.1) (P.pt i.val.2)
  apply locally_collinear_frontier (boundary := edge)
  · exact fun i => closed_edge_segment (P.pt i.val.1) (P.pt i.val.2)
  · intro y hy
    obtain ⟨u, v, hyEdge, hEdge⟩ := B.edgeCover y hy
    exact Set.mem_iUnion.mpr ⟨⟨(u, v), hEdge⟩, hyEdge⟩
  · intro i hi
    exact B.sameLine a b i.val.1 i.val.2 x hxNonvertex hx hi hFront i.property

theorem vertex_or_endpoint {P : Input n} (hGP : Projection.GeneralPosition P)
    {u v w : Fin n} (hUV : u ≠ v) (hz : orient (P.pt u) (P.pt v) (P.pt w) = 0) : w = u ∨ w = v := by
  by_contra! h
  exact hGP u v w hUV h.1.symm h.2.symm hz

private theorem collinear_of_same_frontier_segment {R : Set Point} {a b x y : Point} {ε : ℝ}
    (hε : 0 < ε) (hx : orient a b x = 0)
    (hLine : ∀ w ∈ Metric.ball x ε, w ∈ frontier R → orient a b w = 0)
    (hSeg : segment ℝ x y ⊆ frontier R) : orient a b y = 0 := by
  rcases lt_trichotomy (orient a b y) 0 with h | h | h
  · have hx' : orient b a x = 0 := by rw [orient_swap b a, hx, neg_zero]
    have hy' : 0 < orient b a y := by rw [orient_swap b a]; exact neg_pos.mpr h
    obtain ⟨w, hwBall, hw, hPos⟩ := side_point_near_on_segment hε hx' hy'
    rw [orient_swap b a, hLine w hwBall (hSeg hw), neg_zero] at hPos
    exact (lt_irrefl _ hPos).elim
  · exact h
  · obtain ⟨w, hwBall, hw, hPos⟩ := side_point_near_on_segment hε hx h
    exact (hPos.ne' (hLine w hwBall (hSeg hw))).elim

/-- A closed polygonal boundary described by its sides and their intersection
condition away from vertices. The side list may use either orientation. -/
structure PolygonSides (P : Input n) (R : Set Point) where
  sides : Finset (Fin n × Fin n)
  closed : IsClosed R
  vertices : ∀ u, P.pt u ∈ frontier R
  distinctEndpoints : ∀ e ∈ sides, e.1 ≠ e.2
  onFrontier : ∀ e ∈ sides, segment ℝ (P.pt e.1) (P.pt e.2) ⊆ frontier R
  cover : ∀ x ∈ frontier R, ∃ e ∈ sides, x ∈ segment ℝ (P.pt e.1) (P.pt e.2)
  uniqueSide : ∀ e ∈ sides, ∀ f ∈ sides, ∀ x,
    (∀ w, x ≠ P.pt w) → x ∈ segment ℝ (P.pt e.1) (P.pt e.2) →
      x ∈ segment ℝ (P.pt f.1) (P.pt f.2) → e = f

theorem PolygonSides.toBoundaryModel {P : Input n} {R : Set Point} (S : PolygonSides P R) : BoundaryModel P R where
  closed := S.closed
  vertices := S.vertices
  edgeCover x hx := by
    obtain ⟨e, he, hxEdge⟩ := S.cover x hx
    exact ⟨e.1, e.2, hxEdge, S.onFrontier e he⟩

theorem PolygonSides.localLine {P : Input n} {R : Set Point} (S : PolygonSides P R)
    {e : Fin n × Fin n} (he : e ∈ S.sides) {x : Point} (hNonvertex : ∀ w, x ≠ P.pt w)
    (hx : x ∈ segment ℝ (P.pt e.1) (P.pt e.2)) :
    ∃ ε > 0, ∀ y ∈ Metric.ball x ε, y ∈ frontier R → orient (P.pt e.1) (P.pt e.2) y = 0 := by
  let pieces := fun i : {i : Fin n × Fin n // i ∈ S.sides} => segment ℝ (P.pt i.val.1) (P.pt i.val.2)
  apply locally_collinear_frontier (boundary := pieces)
  · exact fun i => closed_edge_segment (P.pt i.val.1) (P.pt i.val.2)
  · intro y hy
    obtain ⟨f, hf, hyEdge⟩ := S.cover y hy
    exact Set.mem_iUnion.mpr ⟨⟨f, hf⟩, hyEdge⟩
  · intro i hi y hy
    have hEq := S.uniqueSide e he i.val i.property x hNonvertex hx hi
    change y ∈ segment ℝ (P.pt i.val.1) (P.pt i.val.2) at hy
    rw [← hEq] at hy
    exact segment_collinear hy

theorem PolygonSides.toEmbeddedBoundary {P : Input n} {R : Set Point}
    (S : PolygonSides P R) (hGP : Projection.GeneralPosition P) : EmbeddedBoundary P R where
  toBoundaryModel := S.toBoundaryModel
  sameLine a b u v x hNonvertex hx hx' hFront hFront' y hy := by
    obtain ⟨e, he, hxSide⟩ := S.cover x (hFront hx)
    obtain ⟨ε, hε, hLine⟩ := S.localLine he hNonvertex hxSide
    have hxOn := segment_collinear hxSide
    have haSeg := (convex_segment (P.pt a) (P.pt b)).segment_subset hx (left_mem_segment ℝ (P.pt a) (P.pt b))
    have hbSeg := (convex_segment (P.pt a) (P.pt b)).segment_subset hx (right_mem_segment ℝ (P.pt a) (P.pt b))
    have hySeg := (convex_segment (P.pt u) (P.pt v)).segment_subset hx' hy
    have ha := collinear_of_same_frontier_segment hε hxOn hLine (haSeg.trans hFront)
    have hb := collinear_of_same_frontier_segment hε hxOn hLine (hbSeg.trans hFront)
    have hyOn := collinear_of_same_frontier_segment hε hxOn hLine (hySeg.trans hFront')
    have hab : a ≠ b := fun h => hNonvertex b (by simpa [h, segment_same] using hx)
    rcases vertex_or_endpoint hGP (S.distinctEndpoints e he) ha with hA | hA <;>
      rcases vertex_or_endpoint hGP (S.distinctEndpoints e he) hb with hB | hB
    · exact (hab (hA.trans hB.symm)).elim
    · simpa only [hA, hB] using hyOn
    · rw [hA, hB, orient_swap, hyOn, neg_zero]
    · exact (hab (hA.trans hB.symm)).elim

private theorem endpoint_weights_pos {a b x : Point} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hSum : r + s = 1) (hEq : r • a + s • b = x) (hxa : x ≠ a) (hxb : x ≠ b) : 0 < r ∧ 0 < s := by
  constructor
  · rcases hr.eq_or_lt with h | h
    · have hsOne : s = 1 := by linarith
      simp [← h, hsOne] at hEq
      exact (hxb hEq.symm).elim
    · exact h
  · rcases hs.eq_or_lt with h | h
    · have hrOne : r = 1 := by linarith
      simp [← h, hrOne] at hEq
      exact (hxa hEq.symm).elim
    · exact h

private theorem radial_no_nonendpoint_contact {P : Input n} {R : Set Point} (B : EmbeddedBoundary P R)
    (hGP : Projection.GeneralPosition P) {p a u v : Fin n} {x z : Point}
    (hSee : Sees R (P.pt p) (P.pt a))
    (hEdge : segment ℝ (P.pt u) (P.pt v) ⊆ frontier R)
    (hxEdge : x ∈ segment ℝ (P.pt u) (P.pt v)) (hzEdge : z ∈ segment ℝ (P.pt u) (P.pt v))
    (hxSeg : x ∈ segment ℝ (P.pt p) (P.pt a)) (hxp : x ≠ P.pt p) (hxa : x ≠ P.pt a)
    (hzOff : orient (P.pt p) (P.pt a) z ≠ 0) : False := by
  have hpa : p ≠ a := fun h => hxp (by simpa [h, segment_same] using hxSeg)
  have hxNonvertex (w : Fin n) : x ≠ P.pt w := by
    intro he
    have hCol := segment_collinear hxSeg
    rw [he] at hCol
    rcases vertex_or_endpoint hGP hpa hCol with h | h
    · exact hxp (h ▸ he)
    · exact hxa (h ▸ he)
  have hUV : u ≠ v := fun h => hxNonvertex v (by simpa [h, segment_same] using hxEdge)
  have hOneOff : ¬ (orient (P.pt u) (P.pt v) (P.pt p) = 0 ∧ orient (P.pt u) (P.pt v) (P.pt a) = 0) := by
    rintro ⟨hp, ha⟩
    rcases vertex_or_endpoint hGP hUV hp with rfl | rfl <;>
      rcases vertex_or_endpoint hGP hUV ha with rfl | rfl
    · exact hpa rfl
    · exact hzOff (segment_collinear hzEdge)
    · apply hzOff
      rw [orient_swap, segment_collinear hzEdge, neg_zero]
    · exact hpa rfl
  obtain ⟨ε, hε, hLine⟩ := B.localLine hxNonvertex hxEdge hEdge
  have hxOn := segment_collinear hxEdge
  have hSigns : (0 < orient (P.pt u) (P.pt v) (P.pt p) ∧ orient (P.pt u) (P.pt v) (P.pt a) < 0) ∨
      (0 < orient (P.pt u) (P.pt v) (P.pt a) ∧ orient (P.pt u) (P.pt v) (P.pt p) < 0) := by
    obtain ⟨r, s, hr, hs, hSum, hEq⟩ := hxSeg
    obtain ⟨hrPos, hsPos⟩ := endpoint_weights_pos hr hs hSum hEq hxp hxa
    have hEval := orientation_combination (P.pt u) (P.pt v) (P.pt p) (P.pt a) hSum
    rw [hEq, hxOn] at hEval
    rcases lt_trichotomy (orient (P.pt u) (P.pt v) (P.pt p)) 0 with hp | hp | hp
    · refine Or.inr ⟨?_, hp⟩
      by_contra! ha
      linarith only [hEval, mul_neg_of_pos_of_neg hrPos hp, mul_nonpos_of_nonneg_of_nonpos hs ha]
    · rw [hp, mul_zero, zero_add, eq_comm, mul_eq_zero] at hEval
      exact (hOneOff ⟨hp, hEval.resolve_left hsPos.ne'⟩).elim
    · refine Or.inl ⟨hp, ?_⟩
      by_contra! ha
      linarith only [hEval, mul_pos hrPos hp, mul_nonneg hs ha]
  rcases hSigns with ⟨hp, ha⟩ | ⟨ha, hp⟩
  · exact visible_no_transverse_contact B.closed hε (hEdge hxEdge) hxOn hxSeg hLine hSee hp ha
  · rw [segment_symm] at hxSeg
    rw [Sees, segment_symm] at hSee
    exact visible_no_transverse_contact B.closed hε (hEdge hxEdge) hxOn hxSeg hLine hSee ha hp

private theorem radial_intersection_other_endpoint {P : Input n} {R : Set Point} (B : EmbeddedBoundary P R)
    (hGP : Projection.GeneralPosition P) {p a u v : Fin n} {x z : Point}
    (hSee : Sees R (P.pt p) (P.pt a)) (hEdge : segment ℝ (P.pt u) (P.pt v) ⊆ frontier R)
    (hxEdge : x ∈ segment ℝ (P.pt u) (P.pt v)) (hzEdge : z ∈ segment ℝ (P.pt u) (P.pt v))
    (hxSeg : x ∈ segment ℝ (P.pt p) (P.pt a)) (hzOff : orient (P.pt p) (P.pt a) z ≠ 0)
    (hNear : ∃ y ∈ segment ℝ (P.pt p) z, y ∈ interior R) : x = P.pt a := by
  by_contra hxOther
  by_cases hxAnchor : x = P.pt p
  · have hpEdge : P.pt p ∈ segment ℝ (P.pt u) (P.pt v) := hxAnchor ▸ hxEdge
    obtain ⟨y, hy, hyIn⟩ := hNear
    have hyFront := hEdge ((convex_segment _ _).segment_subset hpEdge hzEdge hy)
    exact ((mem_frontier_iff_notMem_interior (interior_subset hyIn)).mp hyFront) hyIn
  · exact radial_no_nonendpoint_contact B hGP hSee hEdge hxEdge hzEdge hxSeg hxAnchor hxOther hzOff

theorem EmbeddedBoundary.radialSafe {P : Input n} {R : Set Point} (B : EmbeddedBoundary P R)
    (hGP : Projection.GeneralPosition P) {p a b : Fin n}
    (hTurn : 0 < orient (P.pt p) (P.pt a) (P.pt b))
    (hA : Sees R (P.pt p) (P.pt a)) (hB : Sees R (P.pt p) (P.pt b))
    (hNear : ∀ z ∈ interior (Projection.triangle (P.pt p) (P.pt a) (P.pt b)),
      ∃ y ∈ segment ℝ (P.pt p) z, y ∈ interior R) : RadialSafe P R p a b where
  near := hNear
  noCross u v z hz hzEdge hFront := by
    obtain ⟨ha, _, hb⟩ := (Projection.mem_interior_triangle_iff hTurn).mp hz
    constructor
    · intro x hx hxSeg
      rw [radial_intersection_other_endpoint B hGP hA hFront hx hzEdge hxSeg ha.ne' (hNear z hz)]
      simp [orient]
    · intro x hx hxSeg
      rw [segment_symm] at hxSeg
      have hNonzero : orient (P.pt p) (P.pt b) z ≠ 0 := by rw [orient_swap]; exact neg_ne_zero.mpr hb.ne'
      rw [radial_intersection_other_endpoint B hGP hB hFront hx hzEdge hxSeg hNonzero (hNear z hz)]
      simp [orient, mul_comm]

theorem EmbeddedBoundary.fan_pair_visibility {P : Input n} {R : Set Point} (B : EmbeddedBoundary P R)
    (hGP : Projection.GeneralPosition P) (hConnected : IsPreconnected Rᶜ) {p : Fin n}
    {a b : Projection.RightVertex P p} {part : Set (Projection.RightVertex P p)}
    (hab : (Projection.terrainPoint P p a).1 < (Projection.terrainPoint P p b).1)
    (hA : Sees R (P.pt p) (P.pt a.val)) (hB : Sees R (P.pt p) (P.pt b.val))
    (hOutside : ∃ z, z ∉ R ∧ z ∉ Projection.triangle (P.pt p) (P.pt a.val) (P.pt b.val))
    (hNear : ∀ z ∈ interior (Projection.triangle (P.pt p) (P.pt a.val) (P.pt b.val)),
      ∃ y ∈ segment ℝ (P.pt p) z, y ∈ interior R)
    (hPart : ∀ w : Projection.RightVertex P p,
      P.pt w.val ∈ interior (Projection.triangle (P.pt p) (P.pt a.val) (P.pt b.val)) →
      Sees R (P.pt p) (P.pt w.val) → w ∈ part) :
    Sees R (P.pt a.val) (P.pt b.val) ↔ VisibleIn P p part a b :=
  PolygonVisibility.fan_pair_visibility B.toBoundaryModel hGP hConnected
    (B.radialSafe hGP ((Projection.orient_anchor_pos_iff a.property b.property).mpr hab) hA hB hNear)
    hab hA hB hOutside hPart

end ConvexLean.PolygonVisibility
