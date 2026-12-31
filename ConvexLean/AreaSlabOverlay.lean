import ConvexLean.AreaCellSlab
import ConvexLean.AreaEnvelopeLines
import ConvexLean.AreaSlabMarks

/-! Merge the upper and lower envelope marks and assemble the exact convex
fragments of a bounded cell. Each fragment has at most four computed corners. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)
open scoped Classical

def AffineLine.neg (l : AffineLine) : AffineLine := ⟨-l.slope, -l.intercept⟩

theorem AffineLine.eval_neg (l : AffineLine) (x : ℝ) : l.neg.eval x = -(l.eval x) := by
  unfold AffineLine.neg AffineLine.eval
  dsimp only
  ring

def overlaySlab {below above : List AffineLine} (lower : PreparedAffineLines below)
    (upper : PreparedAffineLines (above.map AffineLine.neg)) (mark : ℝ × ℝ) : Counted (List Point) :=
  let bottom := envelopeSlabWinner lower.directory mark.1 mark.2
  let top := envelopeSlabWinner upper.directory mark.1 mark.2
  match bottom.out, top.out with
  | some i, some j =>
    let cell := prepareBandSlab (-mark.2) (-mark.1) (lower.ranked.line i) (upper.ranked.line j).neg
    ⟨cell.out, bottom.steps + top.steps + cell.steps + 12⟩
  | _, _ => ⟨[], bottom.steps + top.steps + 12⟩

theorem overlaySlab_correct {below above : List AffineLine} (lower : PreparedAffineLines below)
    (upper : PreparedAffineLines (above.map AffineLine.neg)) (mark : ℝ × ℝ) (hRange : mark.1 < mark.2)
    (hBelow : below ≠ []) (hAbove : above ≠ [])
    (hL : ∀ z ∈ lower.directory.table.marks, z ≤ mark.1 ∨ mark.2 ≤ z)
    (hU : ∀ z ∈ upper.directory.table.marks, z ≤ mark.1 ∨ mark.2 ≤ z) :
    convexHull ℝ {q | q ∈ (overlaySlab lower upper mark).out} =
      {q | -q.1 ∈ Set.Icc mark.1 mark.2 ∧
        (∀ l ∈ below, l.eval q.1 ≤ q.2) ∧ ∀ l ∈ above, q.2 ≤ l.eval q.1} := by
  obtain ⟨i, hi, hiMem, hiBest⟩ := lower.slab_winner hRange hBelow hL
  have hAbove' : above.map AffineLine.neg ≠ [] := by simpa using hAbove
  obtain ⟨j, hj, hjMem, hjBest⟩ := upper.slab_winner hRange hAbove' hU
  obtain ⟨top, hTop, hJ⟩ := List.mem_map.mp hjMem
  have hUpper : (upper.ranked.line j).neg = top := by
    rw [← hJ]
    cases top
    simp [AffineLine.neg]
  simp only [overlaySlab, hi, hj, hUpper, prepareBandSlab_correct]
  ext q
  have hInterval : -mark.2 ≤ q.1 ∧ q.1 ≤ -mark.1 ↔ -q.1 ∈ Set.Icc mark.1 mark.2 := by
    change -mark.2 ≤ q.1 ∧ q.1 ≤ -mark.1 ↔ mark.1 ≤ -q.1 ∧ -q.1 ≤ mark.2
    constructor <;> rintro ⟨hA, hB⟩ <;> constructor <;> linarith
  constructor
  · rintro ⟨hLo, hHi, hb, ht⟩
    have hx := hInterval.mp ⟨hLo, hHi⟩
    refine ⟨hx, ?_, ?_⟩
    · intro l hl
      have h := hiBest (-q.1) hx l hl
      have hBound : l.eval q.1 ≤ (lower.ranked.line i).eval q.1 := by
        simpa only [neg_neg] using h
      exact hBound.trans hb
    · intro l hl
      have h := hjBest (-q.1) hx l.neg (List.mem_map.mpr ⟨l, hl, rfl⟩)
      rw [← hJ] at h
      simp only [neg_neg, AffineLine.eval_neg] at h
      exact ht.trans (neg_le_neg_iff.mp h)
  · rintro ⟨hx, hBelowAll, hAboveAll⟩
    obtain ⟨hLo, hHi⟩ := hInterval.mpr hx
    exact ⟨hLo, hHi, hBelowAll _ hiMem, hAboveAll _ hTop⟩

theorem overlaySlab_size {below above : List AffineLine} (lower : PreparedAffineLines below)
    (upper : PreparedAffineLines (above.map AffineLine.neg)) (mark : ℝ × ℝ) :
    (overlaySlab lower upper mark).out.length ≤ 4 := by
  unfold overlaySlab
  dsimp only
  split <;> simp [prepareBandSlab_size]

theorem overlaySlab_steps {below above : List AffineLine} (lower : PreparedAffineLines below)
    (upper : PreparedAffineLines (above.map AffineLine.neg)) (mark : ℝ × ℝ) :
    (overlaySlab lower upper mark).steps ≤
      8 * (lower.directory.rootMarks.size.log2 + upper.directory.rootMarks.size.log2) + 116 := by
  have hL := envelopeSlabWinner_steps lower.directory mark.1 mark.2
  have hU := envelopeSlabWinner_steps upper.directory mark.1 mark.2
  unfold overlaySlab
  dsimp only
  split <;> simp only [prepareBandSlab] <;> omega

def overlayFragments {below above : List AffineLine} (lower : PreparedAffineLines below)
    (upper : PreparedAffineLines (above.map AffineLine.neg)) : List (ℝ × ℝ) → Counted (List (List Point))
  | [] => ⟨[], 4⟩
  | mark :: marks =>
    let here := overlaySlab lower upper mark
    let rest := overlayFragments lower upper marks
    ⟨here.out :: rest.out, here.steps + rest.steps + 8⟩

theorem overlayFragments_out {below above : List AffineLine} (lower : PreparedAffineLines below)
    (upper : PreparedAffineLines (above.map AffineLine.neg)) (marks : List (ℝ × ℝ)) :
    (overlayFragments lower upper marks).out = marks.map (fun m => (overlaySlab lower upper m).out) := by
  induction marks with
  | nil => rfl
  | cons mark marks ih => simp only [overlayFragments, List.map_cons, ih]

theorem overlayFragments_steps {below above : List AffineLine} (lower : PreparedAffineLines below)
    (upper : PreparedAffineLines (above.map AffineLine.neg)) (marks : List (ℝ × ℝ)) :
    (overlayFragments lower upper marks).steps ≤
      (8 * (lower.directory.rootMarks.size.log2 + upper.directory.rootMarks.size.log2) + 124) * marks.length + 4 := by
  let factor := 8 * (lower.directory.rootMarks.size.log2 + upper.directory.rootMarks.size.log2) + 124
  induction marks with
  | nil => simp [overlayFragments]
  | cons mark marks ih =>
    have hHere := overlaySlab_steps lower upper mark
    change (overlaySlab lower upper mark).steps + (overlayFragments lower upper marks).steps + 8 ≤
      factor * (mark :: marks).length + 4
    change (overlayFragments lower upper marks).steps ≤ factor * marks.length + 4 at ih
    rw [List.length_cons, Nat.mul_succ]
    have hHead : (overlaySlab lower upper mark).steps + 8 ≤ factor := by
      unfold factor
      omega
    omega

def prepareSlabOverlay (bands : CellBands) : Counted (List (List Point)) :=
  if bands.possible && decide (bands.minX < bands.maxX) then
    let lower := prepareAffineLines bands.lower
    let upper := prepareAffineLines (bands.upper.map AffineLine.neg)
    let marks := lower.out.directory.rootMarks.toList ++ upper.out.directory.rootMarks.toList
    let cells := prepareSlabMarks marks (-bands.maxX) (-bands.minX)
    let fragments := overlayFragments lower.out upper.out cells.out
    ⟨fragments.out, lower.steps + upper.steps + cells.steps + fragments.steps +
      8 * marks.length + 8 * bands.upper.length + 24⟩
  else ⟨[], 8⟩

private theorem PreparedAffineLines.mark_mem {lines : List AffineLine} (p : PreparedAffineLines lines)
    (x : ℝ) (hx : x ∈ p.directory.table.marks) : x ∈ p.directory.rootMarks.toList := by
  rw [p.directory.rootMarks_eq]
  simpa [RayRank.sortedMarks] using hx

theorem prepareSlabOverlay_correct (bands : CellBands) (hBelow : bands.lower ≠ []) (hAbove : bands.upper ≠ [])
    (hWidth : bands.minX < bands.maxX) :
    (⋃ vertices ∈ (prepareSlabOverlay bands).out, convexHull ℝ {q | q ∈ vertices}) = {q | bands.Holds q} := by
  cases hPossible : bands.possible with
  | false => simp [prepareSlabOverlay, hPossible, CellBands.Holds]
  | true =>
    let lower := prepareAffineLines bands.lower
    let upper := prepareAffineLines (bands.upper.map AffineLine.neg)
    let marks := lower.out.directory.rootMarks.toList ++ upper.out.directory.rootMarks.toList
    let cells := prepareSlabMarks marks (-bands.maxX) (-bands.minX)
    have hOK : (bands.possible && decide (bands.minX < bands.maxX)) = true := by simp [hPossible, hWidth]
    rw [prepareSlabOverlay, ite_eq_left hOK]
    change (⋃ vertices ∈ (overlayFragments lower.out upper.out cells.out).out,
      convexHull ℝ {q | q ∈ vertices}) = _
    rw [overlayFragments_out]
    have hMark := prepareSlabMarks_correct marks (neg_lt_neg hWidth)
    have hRange (m : ℝ × ℝ) (hm : m ∈ cells.out) : -bands.maxX ≤ m.1 ∧ m.2 ≤ -bands.minX :=
      ⟨(hMark.1 m hm).1, (hMark.1 m hm).2.2.1⟩
    have hSlab (m : ℝ × ℝ) (hm : m ∈ cells.out) :=
      overlaySlab_correct lower.out upper.out m (hMark.1 m hm).2.1 hBelow hAbove
        (fun x hx => (hMark.1 m hm).2.2.2 x (List.mem_append_left _ (lower.out.mark_mem x hx)))
        (fun x hx => (hMark.1 m hm).2.2.2 x (List.mem_append_right _ (upper.out.mark_mem x hx)))
    ext q
    simp only [Set.mem_iUnion, exists_prop, List.mem_map, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨vertices, ⟨m, hm, rfl⟩, hQ⟩
      rw [hSlab m hm] at hQ
      obtain ⟨⟨hL, hR⟩, hLower, hUpper⟩ := hQ
      exact ⟨hPossible, by linarith [(hRange m hm).2], by linarith [(hRange m hm).1], hLower, hUpper⟩
    · rintro ⟨_, hL, hR, hLower, hUpper⟩
      obtain ⟨m, hm, hRange⟩ := hMark.2 (-q.1) ⟨neg_le_neg hR, neg_le_neg hL⟩
      refine ⟨_, ⟨m, hm, rfl⟩, ?_⟩
      rw [hSlab m hm]
      exact ⟨hRange, hLower, hUpper⟩

private theorem log2_mono {a b : Nat} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases he : a = 0
  · simp [he]
  · exact (Nat.le_log2 ((Nat.pos_of_ne_zero he).trans_le h).ne').mpr ((Nat.log2_self_le he).trans h)

private theorem prepareAffineLines_marks (lines : List AffineLine) :
    let k := (prepareAffineLines lines).out.directory.rootMarks.size
    k ≤ 2 * (lines.length + 1) ∧ k.log2 ≤ lines.length.log2 := by
  let ranked := rankAffineLines lines
  let m := ranked.out.rows.size
  let plan := preparePlanar ranked.out.terrain
  let k := plan.out.upper.rootMarks.size
  have hK : k < 2 ^ (m.log2 + 1) := (preparePlanar_marks ranked.out.terrain).1
  have hLog := log2_mono ranked.out.size_le
  have hWide : k < 2 ^ (lines.length.log2 + 1) :=
    hK.trans_le (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hLog 1))
  change k ≤ 2 * (lines.length + 1) ∧ k.log2 ≤ lines.length.log2
  constructor
  · have hSize : 2 ^ (lines.length.log2 + 1) ≤ 2 * (lines.length + 1) := by
      by_cases hz : lines.length = 0
      · simp [hz]
      · rw [pow_succ, Nat.mul_comm _ 2]
        exact Nat.mul_le_mul_left 2 ((Nat.log2_self_le hz).trans (Nat.le_succ _))
    exact hWide.le.trans hSize
  · by_cases hz : k = 0
    · simp [hz]
    · exact Nat.lt_succ_iff.mp ((Nat.log2_lt hz).mpr hWide)

private theorem overlayFragments_corners {below above : List AffineLine} (lower : PreparedAffineLines below)
    (upper : PreparedAffineLines (above.map AffineLine.neg)) (marks : List (ℝ × ℝ)) :
    ((overlayFragments lower upper marks).out.map List.length).sum ≤ 4 * marks.length := by
  induction marks with
  | nil => simp [overlayFragments]
  | cons mark marks ih =>
    have hHere := overlaySlab_size lower upper mark
    simp only [overlayFragments, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

theorem prepareSlabOverlay_corners (bands : CellBands) :
    ((prepareSlabOverlay bands).out.map List.length).sum ≤ 8 * (bands.lower.length + bands.upper.length) + 24 := by
  unfold prepareSlabOverlay
  split
  · dsimp only
    apply (overlayFragments_corners _ _ _).trans
    have hL := (prepareAffineLines_marks bands.lower).1
    have hU := (prepareAffineLines_marks (bands.upper.map AffineLine.neg)).1
    have hSize := prepareSlabMarks_size ((prepareAffineLines bands.lower).out.directory.rootMarks.toList ++
      (prepareAffineLines (bands.upper.map AffineLine.neg)).out.directory.rootMarks.toList)
      (-bands.maxX) (-bands.minX)
    simp only [List.length_append, Array.length_toList, List.length_map] at hSize hU
    omega
  · simp

theorem prepareSlabOverlay_size (bands : CellBands) :
    (prepareSlabOverlay bands).out.length ≤ 2 * (bands.lower.length + bands.upper.length) + 6 := by
  unfold prepareSlabOverlay
  split
  · simp only [overlayFragments_out, List.length_map]
    have hL := (prepareAffineLines_marks bands.lower).1
    have hU := (prepareAffineLines_marks (bands.upper.map AffineLine.neg)).1
    have hSize := prepareSlabMarks_size ((prepareAffineLines bands.lower).out.directory.rootMarks.toList ++
      (prepareAffineLines (bands.upper.map AffineLine.neg)).out.directory.rootMarks.toList)
      (-bands.maxX) (-bands.minX)
    simp only [List.length_append, Array.length_toList, List.length_map] at hSize hU
    omega
  · simp

theorem prepareSlabOverlay_steps (bands : CellBands) :
    let n := bands.lower.length + bands.upper.length
    (prepareSlabOverlay bands).steps ≤ 1500 * ((n + 5) * (n.log2 + 5)) + 64 := by
  let n := bands.lower.length + bands.upper.length
  let d := n.log2 + 5
  let capacity := (n + 5) * d
  change (prepareSlabOverlay bands).steps ≤ 1500 * capacity + 64
  by_cases hOK : (bands.possible && decide (bands.minX < bands.maxX)) = true
  · let lower := prepareAffineLines bands.lower
    let upper := prepareAffineLines (bands.upper.map AffineLine.neg)
    let marks := lower.out.directory.rootMarks.toList ++ upper.out.directory.rootMarks.toList
    let cells := prepareSlabMarks marks (-bands.maxX) (-bands.minX)
    let fragments := overlayFragments lower.out upper.out cells.out
    have hNLow : bands.lower.length ≤ n := Nat.le_add_right _ _
    have hNHigh : bands.upper.length ≤ n := Nat.le_add_left _ _
    have hLogLow := log2_mono hNLow
    have hLogHigh := log2_mono hNHigh
    have hL := prepareAffineLines_marks bands.lower
    have hU := prepareAffineLines_marks (bands.upper.map AffineLine.neg)
    change lower.out.directory.rootMarks.size ≤ 2 * (bands.lower.length + 1) ∧
      lower.out.directory.rootMarks.size.log2 ≤ bands.lower.length.log2 at hL
    change upper.out.directory.rootMarks.size ≤ 2 * ((bands.upper.map AffineLine.neg).length + 1) ∧
      upper.out.directory.rootMarks.size.log2 ≤ (bands.upper.map AffineLine.neg).length.log2 at hU
    simp only [List.length_map] at hU
    have hMarks : marks.length ≤ 2 * n + 4 := by
      simp only [marks, List.length_append, Array.length_toList, n]
      omega
    have hPower : n + 1 ≤ 2 ^ (n.log2 + 1) := Nat.lt_log2_self
    have hSizeLog : (marks.length + 2).log2 < n.log2 + 4 := by
      apply (Nat.log2_lt (by omega : marks.length + 2 ≠ 0)).mpr
      rw [show n.log2 + 4 = (n.log2 + 1) + 3 by omega, pow_add]
      change marks.length + 2 < 2 ^ (n.log2 + 1) * 8
      omega
    have hLogs : (marks.length + 2).log2 + 2 ≤ d := by unfold d; omega
    have hSegments : cells.out.length ≤ 2 * (n + 5) :=
      (prepareSlabMarks_size marks (-bands.maxX) (-bands.minX)).trans (by omega)
    have hLowStep : lower.steps ≤ 1136 * ((bands.lower.length + 1) * d) + 20 :=
      (prepareAffineLines_steps bands.lower).trans (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by unfold d; omega))) _)
    have hUp := prepareAffineLines_steps (bands.upper.map AffineLine.neg)
    change upper.steps ≤ 1136 * (((bands.upper.map AffineLine.neg).length + 1) *
      ((bands.upper.map AffineLine.neg).length.log2 + 2)) + 20 at hUp
    simp only [List.length_map] at hUp
    have hUpStep : upper.steps ≤ 1136 * ((bands.upper.length + 1) * d) + 20 :=
      hUp.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (by unfold d; omega))) _)
    have hPrepare : lower.steps + upper.steps ≤ 1136 * capacity + 40 := calc
      _ ≤ (1136 * ((bands.lower.length + 1) * d) + 20) +
          (1136 * ((bands.upper.length + 1) * d) + 20) := Nat.add_le_add hLowStep hUpStep
      _ = 1136 * ((n + 2) * d) + 40 := by unfold n; ring
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))) _
    have hSort : cells.steps ≤ 256 * capacity + 16 := calc
      _ ≤ 128 * ((marks.length + 3) * ((marks.length + 2).log2 + 2)) + 16 :=
        prepareSlabMarks_steps marks (-bands.maxX) (-bands.minX)
      _ ≤ 128 * ((2 * (n + 5)) * d) + 16 := Nat.add_le_add_right
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) hLogs)) _
      _ = _ := by unfold capacity; ring
    have hFactor : 8 * (lower.out.directory.rootMarks.size.log2 + upper.out.directory.rootMarks.size.log2) + 124 ≤
        32 * d := by unfold d; omega
    have hFragments : fragments.steps ≤ 64 * capacity + 4 := calc
      _ ≤ (8 * (lower.out.directory.rootMarks.size.log2 + upper.out.directory.rootMarks.size.log2) + 124) *
          cells.out.length + 4 := overlayFragments_steps lower.out upper.out cells.out
      _ ≤ 32 * d * (2 * (n + 5)) + 4 := Nat.add_le_add_right (Nat.mul_le_mul hFactor hSegments) _
      _ = _ := by unfold capacity; ring
    have hCapPos : n + 5 ≤ capacity := Nat.le_mul_of_pos_right _ (by unfold d; omega)
    rw [prepareSlabOverlay, ite_eq_left hOK]
    change lower.steps + upper.steps + cells.steps + fragments.steps +
      8 * marks.length + 8 * bands.upper.length + 24 ≤ _
    omega
  · rw [prepareSlabOverlay, ite_eq_right hOK]
    change 8 ≤ 1500 * capacity + 64
    omega

private theorem CellBands.insert_counts (bands : CellBands) (h : HalfPlane) :
    (bands.insert h).lower.length + (bands.insert h).upper.length ≤ bands.lower.length + bands.upper.length + 1 ∧
    (bands.lower ≠ [] → (bands.insert h).lower ≠ []) ∧ (bands.upper ≠ [] → (bands.insert h).upper ≠ []) := by
  unfold CellBands.insert
  split <;> try split <;> try split <;> try split
  all_goals dsimp only
  all_goals simp [List.length_cons] <;> omega

private theorem collectCellBands_counts (rows : List HalfPlane) (bands : CellBands) :
    let out := (collectCellBands rows bands).out
    out.lower.length + out.upper.length ≤ bands.lower.length + bands.upper.length + rows.length ∧
    (bands.lower ≠ [] → out.lower ≠ []) ∧ (bands.upper ≠ [] → out.upper ≠ []) := by
  induction rows generalizing bands with
  | nil => simp [collectCellBands]
  | cons h tail ih =>
    obtain ⟨hLen, hLo, hHi⟩ := ih (bands.insert h)
    obtain ⟨hHead, hLower, hUpper⟩ := bands.insert_counts h
    refine ⟨?_, hLo ∘ hLower, hHi ∘ hUpper⟩
    change (collectCellBands tail (bands.insert h)).out.lower.length +
      (collectCellBands tail (bands.insert h)).out.upper.length ≤ _
    simp only [List.length_cons]
    omega

theorem prepareCellBands_counts (r : ℝ) (w : Lift) (neighbors : List Lift) :
    let out := (prepareCellBands r w neighbors).out
    out.lower.length + out.upper.length ≤ neighbors.length + 2 ∧ out.lower ≠ [] ∧ out.upper ≠ [] := by
  have h := collectCellBands_counts (neighbors.map (neighborHalfPlane w)) (CellBands.rectangle r)
  dsimp only [CellBands.rectangle] at h
  have hLo := h.2.1 (by simp)
  have hHi := h.2.2 (by simp)
  refine ⟨?_, hLo, hHi⟩
  have hLen := h.1
  simp only [List.length_cons, List.length_nil, List.length_map] at hLen
  exact hLen.trans_eq (Nat.add_comm _ _)

theorem CellBands.emptyInterior_of_nonpositive_width (bands : CellBands) (hWidth : ¬ bands.minX < bands.maxX) :
    interior {q | bands.Holds q} = ∅ := by
  have hSub : {q | bands.Holds q} ⊆ Set.Icc bands.minX bands.maxX ×ˢ (Set.univ : Set ℝ) :=
    fun q hq => ⟨⟨hq.2.1, hq.2.2.1⟩, Set.mem_univ _⟩
  have hEmpty := interior_mono hSub
  rw [interior_prod_eq, interior_Icc, Set.Ioo_eq_empty hWidth, Set.empty_prod] at hEmpty
  exact Set.subset_empty_iff.mp hEmpty

def prepareHullCellSlabs (r : ℝ) (w : Lift) (neighbors : List Lift) : Counted (List (List Point)) :=
  let bands := prepareCellBands r w neighbors
  let slabs := prepareSlabOverlay bands.out
  ⟨slabs.out, bands.steps + slabs.steps + 8⟩

theorem prepareHullCellSlabs_interior (r : ℝ) {S : Set Lift} {w : Lift} (neighbors : List Lift)
    (hSubset : ∀ v ∈ neighbors, v ∈ S) (hCone : ConeGenerated S w neighbors.toFinset) :
    interior (⋃ vertices ∈ (prepareHullCellSlabs r w neighbors).out, convexHull ℝ {q | q ∈ vertices}) =
      interior (Cell (queryRectangle r) S w) := by
  let bands := (prepareCellBands r w neighbors).out
  have hCell : {q | bands.Holds q} = Cell (queryRectangle r) S w :=
    prepareCellBands_correct r neighbors hSubset hCone
  change interior (⋃ vertices ∈ (prepareSlabOverlay bands).out, convexHull ℝ {q | q ∈ vertices}) = _
  by_cases hWidth : bands.minX < bands.maxX
  · obtain ⟨_, hLower, hUpper⟩ := prepareCellBands_counts r w neighbors
    rw [prepareSlabOverlay_correct bands hLower hUpper hWidth, hCell]
  · have hEmpty := bands.emptyInterior_of_nonpositive_width hWidth
    rw [hCell] at hEmpty
    simp [prepareSlabOverlay, hWidth, hEmpty]

theorem prepareHullCellSlabs_steps (r : ℝ) (w : Lift) (neighbors : List Lift) :
    (prepareHullCellSlabs r w neighbors).steps ≤ 1544 * ((neighbors.length + 7) * ((neighbors.length + 2).log2 + 5)) + 84 := by
  let bands := prepareCellBands r w neighbors
  let n := bands.out.lower.length + bands.out.upper.length
  let d := (neighbors.length + 2).log2 + 5
  let capacity := (neighbors.length + 7) * d
  have hSize : n ≤ neighbors.length + 2 := (prepareCellBands_counts r w neighbors).1
  have hLog : n.log2 + 5 ≤ d := Nat.add_le_add_right (log2_mono hSize) 5
  have hCap : (n + 5) * (n.log2 + 5) ≤ capacity :=
    Nat.mul_le_mul (by omega) hLog
  have hOverlay : (prepareSlabOverlay bands.out).steps ≤ 1500 * capacity + 64 :=
    (prepareSlabOverlay_steps bands.out).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 1500 hCap) 64)
  have hBands : bands.steps = 44 * neighbors.length + 12 := prepareCellBands_steps r w neighbors
  have hCost : neighbors.length ≤ capacity :=
    (show neighbors.length ≤ neighbors.length + 7 by omega).trans (Nat.le_mul_of_pos_right _ (by unfold d; omega))
  change bands.steps + (prepareSlabOverlay bands.out).steps + 8 ≤ 1544 * capacity + 84
  omega

end ConvexLean.AreaEnvelope
