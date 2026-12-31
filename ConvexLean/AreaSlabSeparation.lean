import ConvexLean.AreaSlabMesh

/-! Triangles inside a cell have disjoint interiors, either across the
diagonal of their own slab or across two distinct envelope intervals. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open AreaPointLocation (Triangle)
open Cost (Counted)
open scoped Classical

private def separated (a b : Triangle) : Prop := Disjoint (interior a.closed) (interior b.closed)

private theorem quad_triangles_separated (a b c d : Point) :
    (triangulateQuad a b c d).out.Pairwise separated := by
  change ((if h : 0 < orient a b c then ([⟨a, b, c, h⟩] : List Triangle) else []) ++
    (if h : 0 < orient a c d then ([⟨a, c, d, h⟩] : List Triangle) else [])).Pairwise separated
  by_cases hp : 0 < orient a b c
  · by_cases hq : 0 < orient a c d
    · simpa [hp, hq, separated, Triangle.closed] using bandTriangle_disjoint_interior hp hq
    · simp [hp, hq]
  · by_cases hq : 0 < orient a c d <;> simp [hp, hq]

private theorem fragment_triangles_separated (vertices : List Point) :
    (triangulateFragment vertices).out.Pairwise separated := by
  match vertices with
  | [a, b, c, d] => exact quad_triangles_separated a b c d
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [triangulateFragment]

private theorem computed_fragment_list_eq (build : List (List Point) → Counted (List Triangle))
    (hNil : (build []).out = [])
    (hCons : ∀ vertices parts, (build (vertices :: parts)).out =
      (triangulateFragment vertices).out ++ (build parts).out) (parts : List (List Point)) :
    (build parts).out = parts.flatMap (fun vertices => (triangulateFragment vertices).out) := by
  induction parts with
  | nil => exact hNil
  | cons vertices parts ih => rw [hCons, List.flatMap_cons, ih]

theorem prepareHullCellTriangles_list (r : ℝ) (w : Lift) (neighbors : List Lift) :
    (prepareHullCellTriangles r w neighbors).out =
      (prepareHullCellSlabs r w neighbors).out.flatMap (fun vertices => (triangulateFragment vertices).out) := by
  unfold prepareHullCellTriangles
  dsimp only
  apply computed_fragment_list_eq
  · rfl
  · intro vertices parts
    rfl

private def fragmentRegion (vertices : List Point) : Set Point := convexHull ℝ {q | q ∈ vertices}

private def fragmentsSeparated (a b : List Point) : Prop :=
  Disjoint (interior (fragmentRegion a)) (interior (fragmentRegion b))

private theorem slab_interior_coordinates {below above : List AffineLine} (lower : PreparedAffineLines below)
    (upper : PreparedAffineLines (above.map AffineLine.neg)) (m : ℝ × ℝ) (hRange : m.1 < m.2)
    (hBelow : below ≠ []) (hAbove : above ≠ [])
    (hL : ∀ z ∈ lower.directory.table.marks, z ≤ m.1 ∨ m.2 ≤ z)
    (hU : ∀ z ∈ upper.directory.table.marks, z ≤ m.1 ∨ m.2 ≤ z) {q : Point}
    (hq : q ∈ interior (fragmentRegion (overlaySlab lower upper m).out)) : -q.1 ∈ Set.Ioo m.1 m.2 := by
  have hSub : fragmentRegion (overlaySlab lower upper m).out ⊆
      Set.Icc (-m.2) (-m.1) ×ˢ (Set.univ : Set ℝ) := by
    intro p hp
    change p ∈ convexHull ℝ {s | s ∈ (overlaySlab lower upper m).out} at hp
    rw [overlaySlab_correct lower upper m hRange hBelow hAbove hL hU] at hp
    have hX : -p.1 ∈ Set.Icc m.1 m.2 := hp.1
    exact ⟨⟨by linarith only [hX.2], by linarith only [hX.1]⟩, Set.mem_univ _⟩
  have hQ := interior_mono hSub hq
  rw [interior_prod_eq, interior_Icc] at hQ
  obtain ⟨hA, hB⟩ := hQ.1
  exact ⟨by linarith only [hB], by linarith only [hA]⟩

private theorem root_mark_mem {lines : List AffineLine} (plan : PreparedAffineLines lines)
    {x : ℝ} (hx : x ∈ plan.directory.table.marks) : x ∈ plan.directory.rootMarks.toList := by
  rw [plan.directory.rootMarks_eq]
  simpa [RayRank.sortedMarks] using hx

private theorem slab_overlay_separated (bands : CellBands) (hLower : bands.lower ≠ []) (hUpper : bands.upper ≠ []) :
    (prepareSlabOverlay bands).out.Pairwise fragmentsSeparated := by
  by_cases hOK : (bands.possible && decide (bands.minX < bands.maxX)) = true
  · let lower := prepareAffineLines bands.lower
    let upper := prepareAffineLines (bands.upper.map AffineLine.neg)
    let marks := lower.out.directory.rootMarks.toList ++ upper.out.directory.rootMarks.toList
    let intervals := prepareSlabMarks marks (-bands.maxX) (-bands.minX)
    rw [prepareSlabOverlay, ite_eq_left hOK]
    change (overlayFragments lower.out upper.out intervals.out).out.Pairwise fragmentsSeparated
    rw [overlayFragments_out, List.pairwise_map]
    have hWidth : bands.minX < bands.maxX := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hOK
      exact hOK.2
    let hMarks := (prepareSlabMarks_correct marks (neg_lt_neg hWidth)).1
    have hOrder := prepareSlabMarks_separated marks (-bands.maxX) (-bands.minX)
    have hOne (m : ℝ × ℝ) (hm : m ∈ intervals.out) {q : Point}
        (hq : q ∈ interior (fragmentRegion (overlaySlab lower.out upper.out m).out)) :
        -q.1 ∈ Set.Ioo m.1 m.2 :=
      slab_interior_coordinates lower.out upper.out m (hMarks m hm).2.1 hLower hUpper
        (fun x hx => (hMarks m hm).2.2.2 x (List.mem_append_left _ (root_mark_mem _ hx)))
        (fun x hx => (hMarks m hm).2.2.2 x (List.mem_append_right _ (root_mark_mem _ hx))) hq
    rw [List.pairwise_iff_getElem] at hOrder ⊢
    intro i j hi hj hij
    rw [fragmentsSeparated, Set.disjoint_left]
    intro q hq hq'
    have hi' := hOne _ (List.getElem_mem hi) hq
    have hj' := hOne _ (List.getElem_mem hj) hq'
    exact (hi'.2.trans_le (hOrder i j hi hj hij)).not_ge hj'.1.le
  · simp [prepareSlabOverlay, hOK]

private theorem all_fragments_separated (fragments : List (List Point))
    (hSep : fragments.Pairwise fragmentsSeparated) :
    (fragments.flatMap (fun vertices => (triangulateFragment vertices).out)).Pairwise separated := by
  induction fragments with
  | nil => simp
  | cons first rest ih =>
    obtain ⟨hAcross, hRest⟩ := List.pairwise_cons.mp hSep
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨fragment_triangles_separated first, ih hRest, ?_⟩
    intro a ha b hb
    obtain ⟨vertices, hv, hTriangle⟩ := List.mem_flatMap.mp hb
    have hS₁ : a.closed ⊆ fragmentRegion first := fun q hq =>
      triangulateFragment_subset first (Set.mem_iUnion₂.mpr ⟨a, ha, hq⟩)
    have hS₂ : b.closed ⊆ fragmentRegion vertices := fun q hq =>
      triangulateFragment_subset vertices (Set.mem_iUnion₂.mpr ⟨b, hTriangle, hq⟩)
    exact (hAcross vertices hv).mono (interior_mono hS₁) (interior_mono hS₂)

theorem prepareHullCellTriangles_separated (r : ℝ) (w : Lift) (neighbors : List Lift) :
    (prepareHullCellTriangles r w neighbors).out.Pairwise
      (fun a b => Disjoint (interior a.closed) (interior b.closed)) := by
  rw [prepareHullCellTriangles_list]
  apply all_fragments_separated
  obtain ⟨_, hLower, hUpper⟩ := prepareCellBands_counts r w neighbors
  exact slab_overlay_separated (prepareCellBands r w neighbors).out hLower hUpper

end ConvexLean.AreaEnvelope
