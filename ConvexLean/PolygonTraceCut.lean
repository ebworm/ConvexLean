import ConvexLean.PolygonTraceOriginalRegion

/-! The two directed traces of a strict cut have additive winding and
their compact fills partition the filled parent. -/

namespace ConvexLean.PolygonVisibility.PolygonWinding

open scoped Topology BigOperators

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

structure Trace.Split (K L M : Trace n) (a b : Fin n) where
  first : Finset (Fin n × Fin n)
  second : Finset (Fin n × Fin n)
  disjoint : Disjoint first second
  original : K.edges = first ∪ second
  left : L.edges = insert (b,a) first
  right : M.edges = insert (a,b) second
  cut_new : (a,b) ∉ K.edges ∧ (b,a) ∉ K.edges

private theorem edgeWeight_reverse {a b : Point} (hDx : b.1 ≠ a.1) (z : Point) :
    edgeWeight b a z = -edgeWeight a b z := by
  have hHeight : height b a z.1 = height a b z.1 := by
    have hSlope := slope_mul_dx (a := a) (b := b) hDx
    unfold height
    rw [← slope_symm a b]
    linear_combination -hSlope
  unfold edgeWeight
  rw [hHeight]
  split
  · ring
  · simp

theorem Trace.Split.winding_add {K L M : Trace n} {a b : Fin n} (D : K.Split L M a b)
    (hX : Function.Injective fun i => (P.pt i).1) (hNe : a ≠ b) (z : Point) :
    L.winding P z+M.winding P z = K.winding P z := by
  have hFirst : (b,a) ∉ D.first := fun h => D.cut_new.2 (D.original.symm ▸ Finset.mem_union_left _ h)
  have hSecond : (a,b) ∉ D.second := fun h => D.cut_new.1 (D.original.symm ▸ Finset.mem_union_right _ h)
  unfold Trace.winding
  rw [D.left,D.right,D.original,Finset.sum_insert hFirst,Finset.sum_insert hSecond,Finset.sum_union D.disjoint]
  rw [edgeWeight_reverse (fun h => hNe (hX h.symm))]
  ring

theorem Trace.Split.support_union {K L M : Trace n} {a b : Fin n} (D : K.Split L M a b) :
    L.support P ∪ M.support P = K.support P ∪ segment ℝ (P.pt a) (P.pt b) := by
  ext z
  constructor
  · rintro (⟨e,he,hSeg⟩ | ⟨e,he,hSeg⟩)
    · rw [D.left,Finset.mem_insert] at he
      rcases he with rfl | he
      · exact Or.inr (segment_symm ℝ (P.pt b) (P.pt a) ▸ hSeg)
      · exact Or.inl ⟨e,D.original.symm ▸ Finset.mem_union_left _ he,hSeg⟩
    · rw [D.right,Finset.mem_insert] at he
      rcases he with rfl | he
      · exact Or.inr hSeg
      · exact Or.inl ⟨e,D.original.symm ▸ Finset.mem_union_right _ he,hSeg⟩
  · rintro (⟨e,he,hSeg⟩ | hSeg)
    · rw [D.original,Finset.mem_union] at he
      exact he.elim (fun h => Or.inl ⟨e,D.left.symm ▸ Finset.mem_insert_of_mem h,hSeg⟩)
        (fun h => Or.inr ⟨e,D.right.symm ▸ Finset.mem_insert_of_mem h,hSeg⟩)
    · exact Or.inr ⟨(a,b),D.right.symm ▸ Finset.mem_insert_self _ _,hSeg⟩

theorem Trace.Split.chord_in_both {K L M : Trace n} {a b : Fin n} (D : K.Split L M a b) :
    segment ℝ (P.pt a) (P.pt b) ⊆ L.support P ∩ M.support P := by
  intro z hz
  exact ⟨⟨(b,a),D.left.symm ▸ Finset.mem_insert_self _ _,segment_symm ℝ (P.pt a) (P.pt b) ▸ hz⟩,
    ⟨(a,b),D.right.symm ▸ Finset.mem_insert_self _ _,hz⟩⟩

theorem Trace.Split.filled_union {K L M : Trace n} {a b : Fin n} (D : K.Split L M a b)
    (hX : Function.Injective fun i => (P.pt i).1) (hNe : a ≠ b)
    (hParent : K.filled P = R) (hChord : segment ℝ (P.pt a) (P.pt b) ⊆ R)
    (hExterior : IsPreconnected Rᶜ) (hFar : ∃ z ∉ R, ∀ i, z.1 < (P.pt i).1) :
    L.filled P ∪ M.filled P = R := by
  have hUnion := D.support_union (P := P)
  have hSupport : L.support P ∪ M.support P ⊆ R := by
    rw [hUnion]
    exact Set.union_subset (hParent ▸ Set.subset_union_left) hChord
  apply Set.Subset.antisymm
  · exact Set.union_subset
      (L.filled_subset_of_support hX (Set.subset_union_left.trans hSupport) hExterior hFar)
      (M.filled_subset_of_support hX (Set.subset_union_right.trans hSupport) hExterior hFar)
  · intro z hz
    have hFill : z ∈ K.filled P := hParent.symm ▸ hz
    rcases hFill with hOn | hWind
    · have hzOn : z ∈ L.support P ∪ M.support P := hUnion.symm ▸ (Or.inl hOn)
      exact hzOn.elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inl h))
    · by_cases hLeft : L.winding P z = 0
      · refine Or.inr (Or.inr fun hRight => hWind ?_)
        have hSum := D.winding_add hX hNe z
        rw [hLeft,hRight,add_zero] at hSum
        exact hSum.symm
      · exact Or.inl (Or.inr hLeft)

theorem Trace.Split.disjoint_filled_interiors {K L M : Trace n} {a b : Fin n} (D : K.Split L M a b)
    (hX : Function.Injective fun i => (P.pt i).1) (hNe : a ≠ b)
    (hKO : K.Oriented P) (hLO : L.Oriented P) (hMO : M.Oriented P)
    (hLI : L.Isolated P) (hMI : M.Isolated P) : Disjoint (interior (L.filled P)) (interior (M.filled P)) := by
  apply Set.disjoint_left.mpr
  intro z hL hM
  have hOffLeft : z ∉ L.support P := by
    rw [← L.frontier_filled_eq_support hX hLI hLO]
    exact (mem_frontier_iff_notMem_interior (interior_subset hL)).not.mpr (not_not_intro hL)
  have hOffRight : z ∉ M.support P := by
    rw [← M.frontier_filled_eq_support hX hMI hMO]
    exact (mem_frontier_iff_notMem_interior (interior_subset hM)).not.mpr (not_not_intro hM)
  have hOff : z ∉ K.support P := fun h =>
    ((D.support_union (P := P)).symm ▸ (show z ∈ K.support P ∪ segment ℝ (P.pt a) (P.pt b) from Or.inl h)).elim hOffLeft hOffRight
  have hLeft := (L.winding_eq_neg_one_or_zero hX hLO hOffLeft).resolve_right
    (show L.winding P z ≠ 0 from (interior_subset hL).resolve_left hOffLeft)
  have hRight := (M.winding_eq_neg_one_or_zero hX hMO hOffRight).resolve_right
    (show M.winding P z ≠ 0 from (interior_subset hM).resolve_left hOffRight)
  have hSum := D.winding_add hX hNe z
  rcases K.winding_eq_neg_one_or_zero hX hKO hOff with h | h <;> omega

end

end ConvexLean.PolygonVisibility.PolygonWinding
