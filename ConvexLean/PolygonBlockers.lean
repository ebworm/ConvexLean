import ConvexLean.PolygonVisibility
import Mathlib.Analysis.Convex.PathConnected

/-! The boundary-descent argument for a blocker in a polygon fan. -/

noncomputable section

namespace ConvexLean.PolygonVisibility

open Projection (GeneralPosition triangle mem_triangle_iff mem_interior_triangle_iff triangle_coordinates)

variable {n : Nat}

theorem segment_meets_frontier {S : Set Point} (hS : IsClosed S) {u v : Point}
    (hu : u ∈ interior S) (hv : v ∉ interior S) :
    ∃ z ∈ segment ℝ u v, z ∈ frontier S := by
  by_contra! hNo
  have hSplit : segment ℝ u v ⊆ interior S ∪ Sᶜ := by
    intro z hz
    by_cases hzS : z ∈ S
    · exact Or.inl ((mem_interior_iff_notMem_frontier hzS).mpr (hNo z hz))
    · exact Or.inr hzS
  have hDisj : Disjoint (interior S) Sᶜ := Set.disjoint_left.mpr fun _ hz hz' => hz' (interior_subset hz)
  have hConnected : IsPreconnected (segment ℝ u v) := (convex_segment u v).isPreconnected
  have hIn := hConnected.subset_left_of_subset_union isOpen_interior hS.isOpen_compl hDisj hSplit
    ⟨u, left_mem_segment ℝ u v, hu⟩
  exact hv (hIn (right_mem_segment ℝ u v))

private theorem orient_affine (a b u v : Point) {r s : ℝ} (hs : r + s = 1) :
    orient a b (r • u + s • v) = r * orient a b u + s * orient a b v := by
  unfold orient
  change (b.1 - a.1) * (r * u.2 + s * v.2 - a.2) -
      (b.2 - a.2) * (r * u.1 + s * v.1 - a.1) = _
  linear_combination ((b.1 - a.1) * a.2 - (b.2 - a.2) * a.1) * hs

private theorem orient_le_on_segment {a b u v z : Point} {L : ℝ}
    (hz : z ∈ segment ℝ u v) (hu : L ≤ orient a b u) (hv : L ≤ orient a b v) : L ≤ orient a b z := by
  obtain ⟨r, s, hr, hs, hSum, rfl⟩ := hz
  rw [orient_affine a b u v hSum]
  calc
    L = r * L + s * L := by rw [← add_mul, hSum, one_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hu hr) (mul_le_mul_of_nonneg_left hv hs)

private theorem orient_le_endpoint {a b u v z : Point} (hz : z ∈ segment ℝ u v) :
    orient a b z ≤ orient a b u ∨ orient a b z ≤ orient a b v := by
  obtain ⟨r, s, hr, hs, hSum, rfl⟩ := hz
  rw [orient_affine a b u v hSum]
  rcases le_total (orient a b u) (orient a b v) with h | h
  · right
    calc
      _ ≤ r * orient a b v + s * orient a b v := by gcongr
      _ = _ := by rw [← add_mul, hSum, one_mul]
  · left
    calc
      _ ≤ r * orient a b u + s * orient a b u := by gcongr
      _ = _ := by rw [← add_mul, hSum, one_mul]

theorem descending_boundary_endpoint {p a b u v z : Point} (hOrient : 0 < orient p a b)
    (hz : z ∈ interior (triangle p a b)) (hEdge : z ∈ segment ℝ u v)
    (hRadialA : ∀ x ∈ segment ℝ u v, x ∈ segment ℝ p a → orient a b x ≤ 0)
    (hRadialB : ∀ x ∈ segment ℝ u v, x ∈ segment ℝ b p → orient a b x ≤ 0) :
    ∃ w, (w = u ∨ w = v) ∧ w ∈ interior (triangle p a b) ∧ orient a b z ≤ orient a b w := by
  have hBase := ((mem_interior_triangle_iff hOrient).mp hz).2.1
  have reach (w : Point) (hw : w ∈ segment ℝ u v) (h : orient a b z ≤ orient a b w) :
      w ∈ interior (triangle p a b) := by
    by_contra hOut
    obtain ⟨x, hxSeg, hx⟩ := segment_meets_frontier (closed_triangle p a b) hz hOut
    have hxEdge := (convex_segment u v).segment_subset hEdge hw hxSeg
    have hxBase := hBase.trans_le (orient_le_on_segment hxSeg le_rfl h)
    rcases frontier_triangle hOrient hx with (hxRadial | hxBottom) | hxRadial
    · exact hxBase.not_ge (hRadialA x hxEdge hxRadial)
    · obtain ⟨r, s, _, _, hSum, rfl⟩ := hxBottom
      rw [orient_affine a b a b hSum] at hxBase
      simp [orient, mul_comm] at hxBase
    · exact hxBase.not_ge (hRadialB x hxEdge hxRadial)
  rcases orient_le_endpoint (a := a) (b := b) hEdge with h | h
  · exact ⟨u, Or.inl rfl, reach u (left_mem_segment ℝ u v) h, h⟩
  · exact ⟨v, Or.inr rfl, reach v (right_mem_segment ℝ u v) h, h⟩

structure BoundaryModel (P : Input n) (R : Set Point) where
  closed : IsClosed R
  vertices : ∀ u, P.pt u ∈ frontier R
  edgeCover : ∀ z ∈ frontier R, ∃ u v : Fin n, z ∈ segment ℝ (P.pt u) (P.pt v) ∧
    segment ℝ (P.pt u) (P.pt v) ⊆ frontier R

structure RadialSafe (P : Input n) (R : Set Point) (p a b : Fin n) : Prop where
  noCross (u v : Fin n) (z : Point)
    (hz : z ∈ interior (triangle (P.pt p) (P.pt a) (P.pt b)))
    (he : z ∈ segment ℝ (P.pt u) (P.pt v))
    (hEdge : segment ℝ (P.pt u) (P.pt v) ⊆ frontier R) :
    (∀ x ∈ segment ℝ (P.pt u) (P.pt v), x ∈ segment ℝ (P.pt p) (P.pt a) →
        orient (P.pt a) (P.pt b) x ≤ 0) ∧
      (∀ x ∈ segment ℝ (P.pt u) (P.pt v), x ∈ segment ℝ (P.pt b) (P.pt p) →
        orient (P.pt a) (P.pt b) x ≤ 0)
  near (z : Point) (hz : z ∈ interior (triangle (P.pt p) (P.pt a) (P.pt b))) :
    ∃ y ∈ segment ℝ (P.pt p) z, y ∈ interior R

theorem boundary_vertex_descends {P : Input n} {R : Set Point} (hB : BoundaryModel P R)
    {p a b : Fin n} (hSafe : RadialSafe P R p a b) (hPos : 0 < orient (P.pt p) (P.pt a) (P.pt b))
    {z : Point} (hz : z ∈ interior (triangle (P.pt p) (P.pt a) (P.pt b))) (hzR : z ∈ frontier R) :
    ∃ w : Fin n, P.pt w ∈ interior (triangle (P.pt p) (P.pt a) (P.pt b)) ∧
      orient (P.pt a) (P.pt b) z ≤ orient (P.pt a) (P.pt b) (P.pt w) := by
  obtain ⟨u, v, hzSeg, hSide⟩ := hB.edgeCover z hzR
  obtain ⟨ha, hb⟩ := hSafe.noCross u v z hz hzSeg hSide
  obtain ⟨w, hw, hInt, hLe⟩ := descending_boundary_endpoint hPos hz hzSeg ha hb
  rcases hw with rfl | rfl
  · exact ⟨u, hInt, hLe⟩
  · exact ⟨v, hInt, hLe⟩

private theorem radial_open_triangle {p a b w z : Point} (hPos : 0 < orient p a b)
    (hw : w ∈ interior (triangle p a b)) (hz : z ∈ segment ℝ p w)
    (hzP : z ≠ p) (hzW : z ≠ w) :
    z ∈ interior (triangle p a b) ∧ orient a b w < orient a b z := by
  obtain ⟨hPA, hAB, hBP⟩ := (mem_interior_triangle_iff hPos).mp hw
  have hP : orient a b p = orient p a b := (orient_cycle p a b).symm
  have hW : orient a b w < orient a b p := by
    obtain ⟨hSum, _⟩ := triangle_coordinates (z := w) hPos
    have hOne : orient a b w / orient p a b < 1 := by linarith [div_pos hBP hPos, div_pos hPA hPos]
    rw [hP]
    simpa using (div_lt_iff₀ hPos).mp hOne
  obtain ⟨r, s, hr, hs, hSum, rfl⟩ := hz
  have hrPos : 0 < r := by
    rcases hr.eq_or_lt with he | ht
    · have hOne : s = 1 := by linarith
      exact (hzW (by simp [← he, hOne])).elim
    · exact ht
  have hsPos : 0 < s := by
    rcases hs.eq_or_lt with he | ht
    · have hOne : r = 1 := by linarith
      exact (hzP (by simp [← he, hOne])).elim
    · exact ht
  have hZeros : orient p a p = 0 ∧ orient b p p = 0 := by simp [orient, mul_comm]
  have hBaseStrict : orient a b w < orient a b (r • p + s • w) := by
    rw [orient_affine _ _ _ _ hSum]
    have hp := mul_pos hrPos (sub_pos.mpr hW)
    linarith only [hp, congrArg (· * orient a b w) hSum]
  refine ⟨(mem_interior_triangle_iff hPos).mpr ⟨?_, hAB.trans hBaseStrict, ?_⟩, hBaseStrict⟩
  · rw [orient_affine _ _ _ _ hSum, hZeros.1, mul_zero, zero_add]
    exact mul_pos hsPos hPA
  · rw [orient_affine _ _ _ _ hSum, hZeros.2, mul_zero, zero_add]
    exact mul_pos hsPos hBP

theorem visible_max_interior_vertex {P : Input n} {R : Set Point} (hB : BoundaryModel P R)
    {p a b : Fin n} (hSafe : RadialSafe P R p a b) (hPos : 0 < orient (P.pt p) (P.pt a) (P.pt b))
    {w : Fin n} (hwTri : P.pt w ∈ interior (triangle (P.pt p) (P.pt a) (P.pt b)))
    (hMax : ∀ v : Fin n, P.pt v ∈ interior (triangle (P.pt p) (P.pt a) (P.pt b)) →
      orient (P.pt a) (P.pt b) (P.pt v) ≤ orient (P.pt a) (P.pt b) (P.pt w)) : Sees R (P.pt p) (P.pt w) := by
  let tri := triangle (P.pt p) (P.pt a) (P.pt b)
  let base := fun z : Point => orient (P.pt a) (P.pt b) z
  by_contra hNot
  obtain ⟨z, hz, hzOut⟩ := Set.not_subset.mp hNot
  obtain ⟨y, hy, hyIn⟩ := hSafe.near (P.pt w) hwTri
  have hEnd (v : Fin n) : P.pt v ∈ R := by
    rw [← hB.closed.closure_eq]
    exact frontier_subset_closure (hB.vertices v)
  have hEndInt (v : Fin n) : P.pt v ∉ interior R :=
    (mem_frontier_iff_notMem_interior (hEnd v)).mp (hB.vertices v)
  have hYp : y ≠ P.pt p := fun he => hEndInt p (he ▸ hyIn)
  have hYw : y ≠ P.pt w := fun he => hEndInt w (he ▸ hyIn)
  have hZp : z ≠ P.pt p := fun he => hzOut (he.symm ▸ hEnd p)
  have hZw : z ≠ P.pt w := fun he => hzOut (he.symm ▸ hEnd w)
  have ⟨hyTri, hYBase⟩ := radial_open_triangle hPos hwTri hy hYp hYw
  have ⟨hzTri, hZBase⟩ := radial_open_triangle hPos hwTri hz hZp hZw
  obtain ⟨x, hx, hxR⟩ := segment_meets_frontier hB.closed hyIn (fun h => hzOut (interior_subset h))
  have hConvex : Convex ℝ tri := convex_convexHull _ _
  have hxTri := hConvex.interior.segment_subset hyTri hzTri hx
  have hXBase : base (P.pt w) < base x :=
    (lt_min hYBase hZBase).trans_le (orient_le_on_segment hx (min_le_left _ _) (min_le_right _ _))
  obtain ⟨v, hv, hvBase⟩ := boundary_vertex_descends hB hSafe hPos hxTri hxR
  exact (hXBase.trans_le hvBase).not_ge (hMax v hv)

theorem visible_vertex_blocker {P : Input n} {R : Set Point} (hB : BoundaryModel P R)
    {p a b : Fin n} (hSafe : RadialSafe P R p a b) (hPos : 0 < orient (P.pt p) (P.pt a) (P.pt b))
    (hBoundary : ∃ z ∈ interior (triangle (P.pt p) (P.pt a) (P.pt b)), z ∈ frontier R) :
    ∃ w : Fin n, P.pt w ∈ interior (triangle (P.pt p) (P.pt a) (P.pt b)) ∧ Sees R (P.pt p) (P.pt w) := by
  classical
  let candidates := Finset.univ.filter fun w => P.pt w ∈ interior (triangle (P.pt p) (P.pt a) (P.pt b))
  obtain ⟨z, hz, hzR⟩ := hBoundary
  obtain ⟨inside, hInside, _⟩ := boundary_vertex_descends hB hSafe hPos hz hzR
  have hSome : candidates.Nonempty := ⟨inside, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hInside⟩⟩
  obtain ⟨w, hw, hMax⟩ := candidates.exists_max_image (fun v => orient (P.pt a) (P.pt b) (P.pt v)) hSome
  have hTri := (Finset.mem_filter.mp hw).2
  exact ⟨w, hTri, visible_max_interior_vertex hB hSafe hPos hTri
    (fun v hv => hMax v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩))⟩

def VisibleIn (P : Input n) (p : Fin n) (part : Set (Projection.RightVertex P p))
    (a b : Projection.RightVertex P p) : Prop :=
  let u := Projection.terrainPoint P p a
  let v := Projection.terrainPoint P p b
  u.1 < v.1 ∧ ∀ z ∈ part, let w := Projection.terrainPoint P p z
    u.1 < w.1 → w.1 < v.1 → w.2 < height u v w.1

theorem outside_triangle_of_outside_chord {R : Set Point} (hClosed : IsClosed R) {p a b : Point}
    (hPos : 0 < orient p a b) (ha : a ∈ R) (hb : b ∈ R) (hNot : ¬ Sees R a b) :
    ∃ z ∈ interior (triangle p a b), z ∉ R := by
  obtain ⟨z, hz, hzR⟩ := Set.not_subset.mp hNot
  obtain ⟨r, s, hr, hs, hSum, he⟩ := hz
  have hrPos : 0 < r := by
    rcases hr.eq_or_lt with hr | hr
    · have hs : s = 1 := by linarith
      exact (hzR (by rw [← he]; simpa [← hr, hs] using hb)).elim
    · exact hr
  have hsPos : 0 < s := by
    rcases hs.eq_or_lt with hs | hs
    · have hr : r = 1 := by linarith
      exact (hzR (by rw [← he]; simpa [hr, ← hs] using ha)).elim
    · exact hs
  have hTurn : 0 < orient b p a := by rwa [orient_cycle b p a]
  have hPAB : 0 < orient a b p := by rwa [← orient_cycle p a b]
  have hRadialA : 0 < orient p a z := by
    rw [← he, orient_affine _ _ _ _ hSum]
    have hZero : orient p a a = 0 := by simp [orient, mul_comm]
    rw [hZero, mul_zero, zero_add]
    exact mul_pos hsPos hPos
  have hRadialB : 0 < orient b p z := by
    rw [← he, orient_affine _ _ _ _ hSum]
    have hZero : orient b p b = 0 := by simp [orient]
    rw [hZero, mul_zero, add_zero]
    exact mul_pos hrPos hTurn
  have hBase : orient a b z = 0 := by
    rw [← he, orient_affine _ _ _ _ hSum]
    simp [orient, mul_comm]
  let line : ℝ → Point := fun t => (1 - t) • z + t • p
  have hCont : Continuous line := by unfold line; fun_prop
  have hO : IsOpen (line ⁻¹' Rᶜ) := hClosed.isOpen_compl.preimage hCont
  have hZero : (0 : ℝ) ∈ line ⁻¹' Rᶜ := by simpa [line] using hzR
  obtain ⟨δ, hδ, hbδ⟩ := Metric.isOpen_iff.mp hO 0 hZero
  let t := min δ 1 / 2
  have ht : 0 < t := half_pos (lt_min hδ zero_lt_one)
  have htSmall := half_lt_self (lt_min hδ zero_lt_one)
  have htOne : t < 1 := htSmall.trans_le (min_le_right _ _)
  have htδ : t ∈ Metric.ball (0 : ℝ) δ := by
    simpa [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos ht] using htSmall.trans_le (min_le_left _ _)
  refine ⟨line t, (mem_interior_triangle_iff hPos).mpr ⟨?_, ?_, ?_⟩, hbδ htδ⟩
  all_goals unfold line
  all_goals rw [orient_affine _ _ _ _ (sub_add_cancel 1 t)]
  · have hZeroP : orient p a p = 0 := by simp [orient]
    rw [hZeroP, mul_zero, add_zero]
    exact mul_pos (sub_pos.mpr htOne) hRadialA
  · rw [hBase, mul_zero, zero_add]
    exact mul_pos ht hPAB
  · have hZeroP : orient b p p = 0 := by simp [orient, mul_comm]
    rw [hZeroP, mul_zero, add_zero]
    exact mul_pos (sub_pos.mpr htOne) hRadialB

theorem fan_pair_visibility {P : Input n} {R : Set Point} (hB : BoundaryModel P R)
    (hGP : GeneralPosition P) (hConnected : IsPreconnected Rᶜ) {p : Fin n}
    {a b : Projection.RightVertex P p} {part : Set (Projection.RightVertex P p)}
    (hSafe : RadialSafe P R p a.val b.val)
    (hab : (Projection.terrainPoint P p a).1 < (Projection.terrainPoint P p b).1)
    (hA : Sees R (P.pt p) (P.pt a.val)) (hBside : Sees R (P.pt p) (P.pt b.val))
    (hUnbounded : ∃ z, z ∉ R ∧ z ∉ triangle (P.pt p) (P.pt a.val) (P.pt b.val))
    (hPart : ∀ w : Projection.RightVertex P p,
      P.pt w.val ∈ interior (triangle (P.pt p) (P.pt a.val) (P.pt b.val)) →
      Sees R (P.pt p) (P.pt w.val) → w ∈ part) :
    Sees R (P.pt a.val) (P.pt b.val) ↔ VisibleIn P p part a b := by
  let tri := triangle (P.pt p) (P.pt a.val) (P.pt b.val)
  have hPos : 0 < orient (P.pt p) (P.pt a.val) (P.pt b.val) :=
    (Projection.orient_anchor_pos_iff a.property b.property).mpr hab
  constructor
  · intro hChord
    have hReverse : Sees R (P.pt b.val) (P.pt p) := by rwa [Sees, segment_symm]
    have hTri := visible_triangle hPos hConnected hUnbounded hA hChord hReverse
    have hEmpty : Projection.EmptyTriangle P p a.val b.val :=
      fun z => boundary_vertex_not_in_triangle hTri (hB.vertices z)
    have hVisible := (Projection.visible_iff_emptyTriangle hGP hab).mpr hEmpty
    exact ⟨hab, fun z _ => hVisible.2 z⟩
  · intro hVisible
    by_contra hNot
    obtain ⟨z, hzInt, hzOut⟩ := outside_triangle_of_outside_chord hB.closed hPos
      (hA (right_mem_segment _ _ _)) (hBside (right_mem_segment _ _ _)) hNot
    obtain ⟨y, hy, hyIn⟩ := hSafe.near z hzInt
    have hyP : y ≠ P.pt p := by
      intro he
      rw [he] at hyIn
      exact ((mem_frontier_iff_notMem_interior (interior_subset hyIn)).mp (hB.vertices p)) hyIn
    have hyZ : y ≠ z := fun he => hzOut (he ▸ interior_subset hyIn)
    have hyInt := (radial_open_triangle hPos hzInt hy hyP hyZ).1
    obtain ⟨x, hx, hxR⟩ := segment_meets_frontier hB.closed hyIn (fun h => hzOut (interior_subset h))
    have hConvex : Convex ℝ tri := convex_convexHull _ _
    have hxInt := hConvex.interior.segment_subset hyInt hzInt hx
    obtain ⟨w, hwInt, hwSeen⟩ := visible_vertex_blocker hB hSafe hPos ⟨x, hxInt, hxR⟩
    have hwRight := Projection.right_of_mem_interior_triangle a.property b.property hPos hwInt
    let w' : Projection.RightVertex P p := ⟨w, hwRight⟩
    obtain ⟨hAW, hWB, hWAbove⟩ :=
      (Projection.mem_interior_triangle_iff_above a.property b.property hwRight hab).mp hwInt
    exact hWAbove.not_gt (hVisible.2 w' (hPart w' hwInt hwSeen) hAW hWB)

end ConvexLean.PolygonVisibility
