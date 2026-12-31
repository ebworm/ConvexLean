import ConvexLean.AreaCellSlab
import ConvexLean.AreaPointLocation

/-! A bounded affine fragment is split by its lower-left to upper-right
diagonal into two triangles with disjoint interiors. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Projection (triangle mem_interior_triangle_iff)
open AreaPointLocation (Triangle)
open Cost (Counted)
open scoped Classical

private theorem vertical_segment (x y lo hi : ℝ) (hLo : lo ≤ y) (hHi : y ≤ hi) :
    (x, y) ∈ segment ℝ ((x, lo) : Point) (x, hi) := by
  have hy : y ∈ segment ℝ lo hi := by
    rw [segment_eq_Icc (hLo.trans hHi)]
    exact ⟨hLo, hHi⟩
  obtain ⟨a, b, ha, hb, hSum, hVal⟩ := hy
  refine ⟨a, b, ha, hb, hSum, Prod.ext ?_ hVal⟩
  change a * x + b * x = x
  rw [← add_mul, hSum, one_mul]

private theorem eval_mix (line : AffineLine) {a b lo hi : ℝ} (hSum : a + b = 1) :
    line.eval (a * lo + b * hi) = a * line.eval lo + b * line.eval hi := by
  unfold AffineLine.eval
  linear_combination -line.intercept * hSum

theorem boundedBand_split (lo hi : ℝ) (lower upper : AffineLine) (hInterval : lo ≤ hi)
    (hLeft : lower.eval lo ≤ upper.eval lo) (hRight : lower.eval hi ≤ upper.eval hi) :
    let a : Point := (lo, lower.eval lo)
    let b : Point := (hi, lower.eval hi)
    let c : Point := (hi, upper.eval hi)
    let d : Point := (lo, upper.eval lo)
    boundedBand lo hi lower upper = triangle a b c ∪ triangle a c d := by
  let a : Point := (lo, lower.eval lo)
  let b : Point := (hi, lower.eval hi)
  let c : Point := (hi, upper.eval hi)
  let d : Point := (lo, upper.eval lo)
  change boundedBand lo hi lower upper = triangle a b c ∪ triangle a c d
  have hA : a ∈ boundedBand lo hi lower upper := ⟨le_rfl, hInterval, le_rfl, hLeft⟩
  have hB : b ∈ boundedBand lo hi lower upper := ⟨hInterval, le_rfl, le_rfl, hRight⟩
  have hC : c ∈ boundedBand lo hi lower upper := ⟨hInterval, le_rfl, hRight, le_rfl⟩
  have hD : d ∈ boundedBand lo hi lower upper := ⟨le_rfl, hInterval, hLeft, le_rfl⟩
  have hConvex : Convex ℝ (boundedBand lo hi lower upper) := by
    rw [← prepareBandSlab_correct lo hi lower upper]
    exact convex_convexHull _ _
  have triangle_sub {u v w : Point} (hu : u ∈ boundedBand lo hi lower upper)
      (hv : v ∈ boundedBand lo hi lower upper) (hw : w ∈ boundedBand lo hi lower upper) :
      triangle u v w ⊆ boundedBand lo hi lower upper :=
    convexHull_min (by
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · exact hu
      · exact hv
      · exact hw) hConvex
  refine Set.Subset.antisymm ?_ (Set.union_subset (triangle_sub hA hB hC) (triangle_sub hA hC hD))
  intro q hq
  obtain ⟨hLo, hHi, hBottom, hTop⟩ := hq
  have hx : q.1 ∈ segment ℝ lo hi := by
    rw [segment_eq_Icc hInterval]
    exact ⟨hLo, hHi⟩
  obtain ⟨s, t, hs, ht, hSum, hX⟩ := hx
  change s * lo + t * hi = q.1 at hX
  let middle := s * lower.eval lo + t * upper.eval hi
  have hMid : (q.1, middle) ∈ segment ℝ a c := ⟨s, t, hs, ht, hSum, Prod.ext hX rfl⟩
  have hLow : (q.1, lower.eval q.1) ∈ segment ℝ a b := by
    refine ⟨s, t, hs, ht, hSum, Prod.ext hX ?_⟩
    change s * lower.eval lo + t * lower.eval hi = lower.eval q.1
    rw [← eval_mix lower hSum, hX]
  have hUp : (q.1, upper.eval q.1) ∈ segment ℝ d c := by
    refine ⟨s, t, hs, ht, hSum, Prod.ext hX ?_⟩
    change s * upper.eval lo + t * upper.eval hi = upper.eval q.1
    rw [← eval_mix upper hSum, hX]
  by_cases hBelow : q.2 ≤ middle
  · apply Or.inl
    have hA' : a ∈ ({a, b, c} : Set Point) := by simp
    have hB' : b ∈ ({a, b, c} : Set Point) := by simp
    have hC' : c ∈ ({a, b, c} : Set Point) := by simp
    have hm := segment_subset_convexHull hA' hC' hMid
    have hl := segment_subset_convexHull hA' hB' hLow
    exact (convex_convexHull ℝ ({a, b, c} : Set Point)).segment_subset hl hm
      (vertical_segment _ _ _ _ hBottom hBelow)
  · apply Or.inr
    have hA' : a ∈ ({a, c, d} : Set Point) := by simp
    have hC' : c ∈ ({a, c, d} : Set Point) := by simp
    have hD' : d ∈ ({a, c, d} : Set Point) := by simp
    have hm := segment_subset_convexHull hA' hC' hMid
    have hu := segment_subset_convexHull hD' hC' hUp
    exact (convex_convexHull ℝ ({a, c, d} : Set Point)).segment_subset hm hu
      (vertical_segment _ _ _ _ (le_of_not_ge hBelow) hTop)

theorem bandTriangle_orientation (lo hi : ℝ) (lower upper : AffineLine) :
    let a : Point := (lo, lower.eval lo)
    let b : Point := (hi, lower.eval hi)
    let c : Point := (hi, upper.eval hi)
    let d : Point := (lo, upper.eval lo)
    orient a b c = (hi - lo) * (upper.eval hi - lower.eval hi) ∧
    orient a c d = (hi - lo) * (upper.eval lo - lower.eval lo) := by
  unfold orient
  dsimp only
  constructor <;> ring

theorem bandTriangle_disjoint_interior {a b c d : Point} (hP : 0 < orient a b c) (hQ : 0 < orient a c d) :
    Disjoint (interior (triangle a b c)) (interior (triangle a c d)) := by
  rw [Set.disjoint_left]
  intro q hLeft hRight
  have hA := ((mem_interior_triangle_iff hP).mp hLeft).2.2
  have hB := ((mem_interior_triangle_iff hQ).mp hRight).1
  rw [orient_swap] at hA
  linarith

private def positiveTriangle (a b c : Point) : List Triangle :=
  if h : 0 < orient a b c then [⟨a, b, c, h⟩] else []

def triangleUnion (ts : List Triangle) : Set Point := ⋃ t ∈ ts, t.closed

private theorem triangleUnion_append (as bs : List Triangle) :
    triangleUnion (as ++ bs) = triangleUnion as ∪ triangleUnion bs := by
  ext q
  simp only [triangleUnion, Set.mem_iUnion, exists_prop, List.mem_append, Set.mem_union]
  constructor
  · rintro ⟨t, ht | ht, hq⟩
    · exact Or.inl ⟨t, ht, hq⟩
    · exact Or.inr ⟨t, ht, hq⟩
  · rintro (⟨t, ht, hq⟩ | ⟨t, ht, hq⟩)
    · exact ⟨t, Or.inl ht, hq⟩
    · exact ⟨t, Or.inr ht, hq⟩

private theorem positiveTriangle_union (a b c : Point) (h : 0 < orient a b c) :
    triangleUnion (positiveTriangle a b c) = triangle a b c := by
  simp [positiveTriangle, h, triangleUnion, Triangle.closed]

def triangulateQuad (a b c d : Point) : Counted (List Triangle) :=
  ⟨positiveTriangle a b c ++ positiveTriangle a c d, 44⟩

theorem triangulateQuad_size (a b c d : Point) : (triangulateQuad a b c d).out.length ≤ 2 := by
  have hLen (p q r : Point) : (positiveTriangle p q r).length ≤ 1 := by unfold positiveTriangle; split <;> simp
  simp only [triangulateQuad, List.length_append]
  exact Nat.add_le_add (hLen _ _ _) (hLen _ _ _)

theorem triangulateQuad_subset (a b c d : Point) :
    triangleUnion (triangulateQuad a b c d).out ⊆ convexHull ℝ {q | q ∈ [a, b, c, d]} := by
  let S : Set Point := {q | q ∈ [a, b, c, d]}
  have hOne (p q r : Point) (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) :
      triangleUnion (positiveTriangle p q r) ⊆ convexHull ℝ S := by
    by_cases h : 0 < orient p q r
    · rw [positiveTriangle_union _ _ _ h]
      apply convexHull_mono
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact hp
      · exact hq
      · exact hr
    · simp [positiveTriangle, h, triangleUnion]
  change triangleUnion (positiveTriangle a b c ++ positiveTriangle a c d) ⊆ _
  rw [triangleUnion_append]
  exact Set.union_subset (hOne a b c (by simp [S]) (by simp [S]) (by simp [S]))
    (hOne a c d (by simp [S]) (by simp [S]) (by simp [S]))

def prepareBandTriangles (lo hi : ℝ) (lower upper : AffineLine) : Counted (List Triangle) :=
  let a : Point := (lo, lower.eval lo)
  let b : Point := (hi, lower.eval hi)
  let c : Point := (hi, upper.eval hi)
  let d : Point := (lo, upper.eval lo)
  triangulateQuad a b c d

theorem prepareBandTriangles_size (lo hi : ℝ) (lower upper : AffineLine) :
    (prepareBandTriangles lo hi lower upper).out.length ≤ 2 := by
  exact triangulateQuad_size _ _ _ _

theorem prepareBandTriangles_active (lo hi : ℝ) (lower upper : AffineLine) (hInterval : lo < hi)
    (hLeft : lower.eval lo ≤ upper.eval lo) (hRight : lower.eval hi ≤ upper.eval hi)
    (hActive : lower.eval lo < upper.eval lo ∨ lower.eval hi < upper.eval hi) :
    triangleUnion (prepareBandTriangles lo hi lower upper).out = boundedBand lo hi lower upper := by
  let a : Point := (lo, lower.eval lo)
  let b : Point := (hi, lower.eval hi)
  let c : Point := (hi, upper.eval hi)
  let d : Point := (lo, upper.eval lo)
  have hTurn := bandTriangle_orientation lo hi lower upper
  change orient a b c = _ ∧ orient a c d = _ at hTurn
  have positiveLeft (h : lower.eval lo < upper.eval lo) : 0 < orient a c d := by
    rw [hTurn.2]
    exact mul_pos (sub_pos.mpr hInterval) (sub_pos.mpr h)
  have positiveRight (h : lower.eval hi < upper.eval hi) : 0 < orient a b c := by
    rw [hTurn.1]
    exact mul_pos (sub_pos.mpr hInterval) (sub_pos.mpr h)
  change triangleUnion (positiveTriangle a b c ++ positiveTriangle a c d) = _
  rw [triangleUnion_append, boundedBand_split lo hi lower upper hInterval.le hLeft hRight]
  by_cases hL : lower.eval lo < upper.eval lo
  · rw [positiveTriangle_union _ _ _ (positiveLeft hL)]
    by_cases hR : lower.eval hi < upper.eval hi
    · rw [positiveTriangle_union _ _ _ (positiveRight hR)]
    · have he : b = c := Prod.ext rfl (hRight.antisymm (le_of_not_gt hR))
      have hZero : ¬ 0 < orient a b c := by
        have hz : orient a c c = 0 := by unfold orient; ring
        simp [he, hz]
      have hSub : triangle a b c ⊆ triangle a c d := by
        rw [he]
        change convexHull ℝ ({a, c, c} : Set Point) ⊆ _
        have hSet : ({a, c, c} : Set Point) = {a, c} := by ext q; simp
        rw [hSet, convexHull_pair]
        have hA' : a ∈ ({a, c, d} : Set Point) := by simp
        have hC' : c ∈ ({a, c, d} : Set Point) := by simp
        exact segment_subset_convexHull hA' hC'
      rw [Set.union_eq_right.mpr hSub]
      simp [positiveTriangle, hZero, triangleUnion]
  · have hR := hActive.resolve_left hL
    rw [positiveTriangle_union _ _ _ (positiveRight hR)]
    have he : d = a := Prod.ext rfl (hLeft.antisymm (le_of_not_gt hL)).symm
    have hZero : ¬ 0 < orient a c d := by rw [he]; simp [orient]
    have hSub : triangle a c d ⊆ triangle a b c := by
      rw [he]
      change convexHull ℝ ({a, c, a} : Set Point) ⊆ _
      have hSet : ({a, c, a} : Set Point) = {a, c} := by
        ext q
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rw [hSet, convexHull_pair]
      have hA' : a ∈ ({a, b, c} : Set Point) := by simp
      have hC' : c ∈ ({a, b, c} : Set Point) := by simp
      exact segment_subset_convexHull hA' hC'
    rw [Set.union_eq_left.mpr hSub]
    simp [positiveTriangle, hZero, triangleUnion]

private theorem AffineLine.graph_interior_empty (line : AffineLine) :
    interior {q : Point | q.2 = line.eval q.1} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro q hq
  obtain ⟨e, he, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior q hq
  let u : Point := (q.1, q.2 + e / 2)
  have hu : u ∈ Metric.ball q e := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨by simpa [u] using he, ?_⟩
    change dist (q.2 + e / 2) q.2 < e
    rw [Real.dist_eq, show q.2 + e / 2 - q.2 = e / 2 by ring, abs_of_pos (half_pos he)]
    exact half_lt_self he
  have hQ : q.2 = line.eval q.1 := interior_subset hq
  have hU : q.2 + e / 2 = line.eval q.1 := interior_subset (hBall hu)
  linarith

theorem prepareBandTriangles_interior (lo hi : ℝ) (lower upper : AffineLine) (hInterval : lo ≤ hi)
    (hLeft : lower.eval lo ≤ upper.eval lo) (hRight : lower.eval hi ≤ upper.eval hi) :
    interior (triangleUnion (prepareBandTriangles lo hi lower upper).out) = interior (boundedBand lo hi lower upper) := by
  by_cases hWidth : lo < hi
  · by_cases hActive : lower.eval lo < upper.eval lo ∨ lower.eval hi < upper.eval hi
    · rw [prepareBandTriangles_active lo hi lower upper hWidth hLeft hRight hActive]
    have hL : lower.eval lo = upper.eval lo := hLeft.antisymm (le_of_not_gt (fun h => hActive (Or.inl h)))
    have hR : lower.eval hi = upper.eval hi := hRight.antisymm (le_of_not_gt (fun h => hActive (Or.inr h)))
    have hSubset : boundedBand lo hi lower upper ⊆ {q : Point | q.2 = lower.eval q.1} := by
      rintro q ⟨hLo, hHi, hLower, hUpper⟩
      have hx : q.1 ∈ segment ℝ lo hi := by rw [segment_eq_Icc hInterval]; exact ⟨hLo, hHi⟩
      obtain ⟨s, t, _, _, hSum, he⟩ := hx
      change s * lo + t * hi = q.1 at he
      have heQ : lower.eval q.1 = upper.eval q.1 := by
        rw [← he, eval_mix lower hSum, eval_mix upper hSum, hL, hR]
      exact (hUpper.trans_eq heQ.symm).antisymm hLower
    have hEmpty := interior_mono hSubset
    rw [lower.graph_interior_empty] at hEmpty
    rw [Set.subset_empty_iff.mp hEmpty]
    have hTurn := bandTriangle_orientation lo hi lower upper
    have hZp : ¬ 0 < orient (lo, lower.eval lo) (hi, lower.eval hi) (hi, upper.eval hi) := by
      rw [hTurn.1, hR, sub_self, mul_zero]
      exact lt_irrefl _
    have hZq : ¬ 0 < orient (lo, lower.eval lo) (hi, upper.eval hi) (lo, upper.eval lo) := by
      rw [hTurn.2, hL, sub_self, mul_zero]
      exact lt_irrefl _
    simp [prepareBandTriangles, triangulateQuad, positiveTriangle, hZp, hZq, triangleUnion]
  · have hEq : lo = hi := hInterval.antisymm (le_of_not_gt hWidth)
    have hSubset : boundedBand lo hi lower upper ⊆ Set.Icc lo hi ×ˢ (Set.univ : Set ℝ) :=
      fun q hq => ⟨⟨hq.1, hq.2.1⟩, Set.mem_univ _⟩
    have hEmpty := interior_mono hSubset
    rw [interior_prod_eq, interior_Icc, Set.Ioo_eq_empty hWidth, Set.empty_prod] at hEmpty
    rw [Set.subset_empty_iff.mp hEmpty]
    simp [prepareBandTriangles, triangulateQuad, positiveTriangle, hEq, triangleUnion, orient]

end ConvexLean.AreaEnvelope
