import ConvexLean.AreaSlabOverlay
import ConvexLean.AreaSlabTriangulation
import ConvexLean.AreaMeshInterior

/-! Assemble positive triangles for each optimizer cell. A cell with
nonempty interior is covered exactly, including its boundary. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open AreaPointLocation (Triangle interior_union_list_eq isClosed_union_list)
open Cost (Counted)
open scoped Classical

def triangulateFragment : List Point → Counted (List Triangle)
  | [a, b, c, d] => triangulateQuad a b c d
  | _ => ⟨[], 4⟩

theorem triangulateFragment_subset (vertices : List Point) :
    triangleUnion (triangulateFragment vertices).out ⊆ convexHull ℝ {q | q ∈ vertices} := by
  match vertices with
  | [a, b, c, d] => exact triangulateQuad_subset a b c d
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [triangulateFragment, triangleUnion]

theorem triangulateFragment_budget (vertices : List Point) :
    (triangulateFragment vertices).out.length ≤ 2 ∧ (triangulateFragment vertices).steps ≤ 44 := by
  match vertices with
  | [a, b, c, d] => exact ⟨triangulateQuad_size a b c d, le_rfl⟩
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [triangulateFragment]

private theorem triangulateBandFragment_interior (lo hi : ℝ) (lower upper : AffineLine) :
    let vertices := (prepareBandSlab lo hi lower upper).out
    interior (triangleUnion (triangulateFragment vertices).out) =
      interior (convexHull ℝ {q | q ∈ vertices}) := by
  cases hClip : clipBandInterval lo hi lower upper with
  | none => simp [prepareBandSlab, hClip, triangulateFragment, triangleUnion]
  | some bounds =>
    obtain ⟨l, r⟩ := bounds
    let vertices := (prepareBandSlab lo hi lower upper).out
    have hVertices : vertices = [(l, lower.eval l), (r, lower.eval r), (r, upper.eval r), (l, upper.eval l)] := by
      simp only [vertices, prepareBandSlab, hClip, Option.elim_some] <;> rfl
    have hLowerLeft : (l, lower.eval l) ∈ boundedBand lo hi lower upper := by
      rw [← prepareBandSlab_correct]
      apply subset_convexHull
      change (l, lower.eval l) ∈ vertices
      simp [hVertices]
    have hLowerRight : (r, lower.eval r) ∈ boundedBand lo hi lower upper := by
      rw [← prepareBandSlab_correct]
      apply subset_convexHull
      change (r, lower.eval r) ∈ vertices
      simp [hVertices]
    have hAt (x : ℝ) : l ≤ x ∧ x ≤ r ↔ lo ≤ x ∧ x ≤ hi ∧ lower.eval x ≤ upper.eval x := by
      simpa only [hClip, intervalHolds] using clipBandInterval_holds lo hi lower upper x
    have hRange : l ≤ r := ((hAt l).mpr ⟨hLowerLeft.1, hLowerLeft.2.1, hLowerLeft.2.2.2⟩).2
    have hBand : boundedBand l r lower upper = boundedBand lo hi lower upper := by
      ext q
      constructor
      · rintro ⟨hL, hR, hBottom, hTop⟩
        obtain ⟨hLo, hHi, _⟩ := (hAt q.1).mp ⟨hL, hR⟩
        exact ⟨hLo, hHi, hBottom, hTop⟩
      · rintro ⟨hLo, hHi, hBottom, hTop⟩
        obtain ⟨hL, hR⟩ := (hAt q.1).mpr ⟨hLo, hHi, hBottom.trans hTop⟩
        exact ⟨hL, hR, hBottom, hTop⟩
    have hData : (triangulateFragment vertices).out = (prepareBandTriangles l r lower upper).out := by
      rw [hVertices]
      rfl
    change interior (triangleUnion (triangulateFragment vertices).out) = _
    rw [hData, prepareBandTriangles_interior l r lower upper hRange hLowerLeft.2.2.2 hLowerRight.2.2.2,
      hBand, prepareBandSlab_correct]

private theorem overlaySlab_origin {below above : List AffineLine} (lower : PreparedAffineLines below)
    (upper : PreparedAffineLines (above.map AffineLine.neg)) (mark : ℝ × ℝ) :
    let vertices := (overlaySlab lower upper mark).out
    vertices = [] ∨ ∃ l r bottom top, vertices = (prepareBandSlab l r bottom top).out := by
  cases hL : (envelopeSlabWinner lower.directory mark.1 mark.2).out with
  | none => exact Or.inl (by simp [overlaySlab, hL])
  | some i =>
    cases hU : (envelopeSlabWinner upper.directory mark.1 mark.2).out with
    | none => exact Or.inl (by simp [overlaySlab, hL, hU])
    | some j => exact Or.inr ⟨-mark.2, -mark.1, lower.ranked.line i, (upper.ranked.line j).neg,
        by simp [overlaySlab, hL, hU]⟩

private theorem slabOverlay_origin (bands : CellBands) (vertices : List Point)
    (hv : vertices ∈ (prepareSlabOverlay bands).out) :
    vertices = [] ∨ ∃ l r bottom top, vertices = (prepareBandSlab l r bottom top).out := by
  by_cases hOK : (bands.possible && decide (bands.minX < bands.maxX)) = true
  · simp only [prepareSlabOverlay, ite_eq_left hOK, overlayFragments_out, List.mem_map] at hv
    obtain ⟨mark, _, rfl⟩ := hv
    exact overlaySlab_origin _ _ mark
  · simp [prepareSlabOverlay, hOK] at hv

private theorem closed_fragment (vertices : List Point) : IsClosed (convexHull ℝ {q | q ∈ vertices}) := by
  have he : {q | q ∈ vertices} = (vertices.toFinset : Set Point) := by ext q; simp
  rw [he]
  exact (Finset.finite_toSet _).isClosed_convexHull (𝕜 := ℝ)

private theorem closed_triangle_union (triangles : List Triangle) : IsClosed (triangleUnion triangles) := by
  change IsClosed (⋃ t ∈ triangles, t.closed)
  apply isClosed_union_list
  intro t _
  change IsClosed (convexHull ℝ ({t.a, t.b, t.c} : Set Point))
  have he : ({t.a, t.b, t.c} : Set Point) = {q | q ∈ [t.a, t.b, t.c]} := by ext q; simp
  rw [he]
  exact closed_fragment _

private def triangulateFragments : List (List Point) → Counted (List Triangle)
  | [] => ⟨[], 4⟩
  | vertices :: rest =>
    let here := triangulateFragment vertices
    let tail := triangulateFragments rest
    ⟨here.out ++ tail.out, here.steps + tail.steps + 4 * here.out.length + 8⟩

private theorem triangulateFragments_budget (parts : List (List Point)) :
    (triangulateFragments parts).out.length ≤ 2 * parts.length ∧
      (triangulateFragments parts).steps ≤ 60 * parts.length + 4 := by
  induction parts with
  | nil => simp [triangulateFragments]
  | cons vertices parts ih =>
    have hHere := triangulateFragment_budget vertices
    simp only [triangulateFragments, List.length_append, List.length_cons, Nat.mul_succ]
    omega

private theorem triangulateFragments_region (parts : List (List Point)) :
    triangleUnion (triangulateFragments parts).out = ⋃ vertices ∈ parts, triangleUnion (triangulateFragment vertices).out := by
  have hOut : (triangulateFragments parts).out = parts.flatMap fun v => (triangulateFragment v).out := by
    induction parts with
    | nil => rfl
    | cons vertices parts ih => simp only [triangulateFragments, ih, List.flatMap_cons]
  rw [hOut]
  ext q
  simp only [triangleUnion, Set.mem_iUnion, exists_prop, List.mem_flatMap]
  constructor
  · rintro ⟨t, ⟨v, hv, ht⟩, hq⟩
    exact ⟨v, hv, t, ht, hq⟩
  · rintro ⟨v, hv, t, ht, hq⟩
    exact ⟨t, ⟨v, hv, ht⟩, hq⟩

def prepareHullCellTriangles (r : ℝ) (w : Lift) (neighbors : List Lift) : Counted (List Triangle) :=
  let parts := prepareHullCellSlabs r w neighbors
  let triangles := triangulateFragments parts.out
  ⟨triangles.out, parts.steps + triangles.steps + 8⟩

private theorem prepareHullCellSlabs_size (r : ℝ) (w : Lift) (neighbors : List Lift) :
    (prepareHullCellSlabs r w neighbors).out.length ≤ 2 * neighbors.length + 10 := by
  let bands := (prepareCellBands r w neighbors).out
  have hCount : bands.lower.length + bands.upper.length ≤ neighbors.length + 2 :=
    (prepareCellBands_counts r w neighbors).1
  have hSize := prepareSlabOverlay_size bands
  change (prepareSlabOverlay bands).out.length ≤ _
  omega

theorem prepareHullCellTriangles_budget (r : ℝ) (w : Lift) (neighbors : List Lift) :
    (prepareHullCellTriangles r w neighbors).out.length ≤ 4 * neighbors.length + 20 ∧
      (prepareHullCellTriangles r w neighbors).steps ≤
        1664 * ((neighbors.length + 7) * ((neighbors.length + 2).log2 + 5)) + 96 := by
  let parts := prepareHullCellSlabs r w neighbors
  let capacity := (neighbors.length + 7) * ((neighbors.length + 2).log2 + 5)
  have hCount := prepareHullCellSlabs_size r w neighbors
  have hSlabs := prepareHullCellSlabs_steps r w neighbors
  have hTri := triangulateFragments_budget parts.out
  have hCap : neighbors.length + 7 ≤ capacity := Nat.le_mul_of_pos_right _ (by omega)
  change (triangulateFragments parts.out).out.length ≤ 4 * neighbors.length + 20 ∧
    parts.steps + (triangulateFragments parts.out).steps + 8 ≤ 1664 * capacity + 96
  change parts.out.length ≤ 2 * neighbors.length + 10 at hCount
  change parts.steps ≤ 1544 * capacity + 84 at hSlabs
  constructor <;> omega

theorem prepareHullCellTriangles_interior (r : ℝ) {S : Set Lift} {w : Lift} (neighbors : List Lift)
    (hSubset : ∀ v ∈ neighbors, v ∈ S) (hCone : ConeGenerated S w neighbors.toFinset) :
    interior (triangleUnion (prepareHullCellTriangles r w neighbors).out) = interior (Cell (queryRectangle r) S w) := by
  let parts := (prepareHullCellSlabs r w neighbors).out
  change interior (triangleUnion (triangulateFragments parts).out) = _
  rw [triangulateFragments_region, ← prepareHullCellSlabs_interior r neighbors hSubset hCone]
  symm
  apply interior_union_list_eq parts _ _
  · exact fun v _ => closed_fragment v
  · exact fun v _ => closed_triangle_union (triangulateFragment v).out
  · exact fun v _ => triangulateFragment_subset v
  · intro v hv
    change v ∈ (prepareSlabOverlay (prepareCellBands r w neighbors).out).out at hv
    rcases slabOverlay_origin (prepareCellBands r w neighbors).out v hv with rfl | ⟨l, hi, bottom, top, rfl⟩
    · simp [triangulateFragment, triangleUnion]
    · exact (triangulateBandFragment_interior l hi bottom top).symm

theorem prepareHullCellTriangles_cover (r : ℝ) {S : Set Lift} {w : Lift} (neighbors : List Lift)
    (hSubset : ∀ v ∈ neighbors, v ∈ S) (hCone : ConeGenerated S w neighbors.toFinset)
    (hPositive : (interior (Cell (queryRectangle r) S w)).Nonempty) :
    triangleUnion (prepareHullCellTriangles r w neighbors).out = Cell (queryRectangle r) S w := by
  let bands := (prepareCellBands r w neighbors).out
  have hCell : {q | bands.Holds q} = Cell (queryRectangle r) S w :=
    prepareCellBands_correct r neighbors hSubset hCone
  have hWidth : bands.minX < bands.maxX := by
    by_contra h
    have hE := bands.emptyInterior_of_nonpositive_width h
    rw [hCell] at hE
    exact hPositive.ne_empty hE
  obtain ⟨_, hLo, hHi⟩ := prepareCellBands_counts r w neighbors
  have hInterior := prepareHullCellTriangles_interior r neighbors hSubset hCone
  have hClosed := cell_closed (queryRectangle_compact r).isClosed S w
  have hConvex := cell_convex (queryRectangle_convex r) S w
  have hClosure := hConvex.closure_interior_eq_closure_of_nonempty_interior hPositive
  rw [hClosed.closure_eq] at hClosure
  apply Set.Subset.antisymm
  · change triangleUnion (triangulateFragments (prepareSlabOverlay bands).out).out ⊆ _
    rw [triangulateFragments_region, ← hCell, ← prepareSlabOverlay_correct bands hLo hHi hWidth]
    intro q hq
    obtain ⟨v, hv, hQ⟩ := Set.mem_iUnion₂.mp hq
    exact Set.mem_iUnion₂.mpr ⟨v, hv, triangulateFragment_subset v hQ⟩
  · rw [← hClosure, ← hInterior]
    exact closure_minimal interior_subset (closed_triangle_union (prepareHullCellTriangles r w neighbors).out)

end ConvexLean.AreaEnvelope
