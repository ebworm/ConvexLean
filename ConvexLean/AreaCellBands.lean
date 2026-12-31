import ConvexLean.AreaQueryBox

/-! Build a bounded area's exact upper and lower affine constraints from
its incident hull edges. The output is suitable for planar envelope merges. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)
open scoped Classical

structure HalfPlane where
  x : ℝ
  y : ℝ
  limit : ℝ

def HalfPlane.Holds (h : HalfPlane) (q : Point) : Prop := h.x * q.1 + h.y * q.2 ≤ h.limit

structure AffineLine where
  slope : ℝ
  intercept : ℝ

def AffineLine.eval (line : AffineLine) (x : ℝ) : ℝ := line.slope * x + line.intercept

def HalfPlane.line (h : HalfPlane) : AffineLine := ⟨-h.x / h.y, h.limit / h.y⟩

private theorem HalfPlane.scale_line (h : HalfPlane) (hy : h.y ≠ 0) (x : ℝ) :
    h.y * h.line.eval x = h.limit - h.x * x := by
  unfold HalfPlane.line AffineLine.eval
  dsimp only
  field_simp
  ring

theorem HalfPlane.holds_iff_upper (h : HalfPlane) (hy : 0 < h.y) (q : Point) :
    h.Holds q ↔ q.2 ≤ h.line.eval q.1 := by
  have he := h.scale_line hy.ne' q.1
  change h.x * q.1 + h.y * q.2 ≤ h.limit ↔ _
  constructor
  · intro hq
    by_contra! hn
    have hStrict := mul_lt_mul_of_pos_left hn hy
    linarith only [hq, hStrict, he]
  · intro hq
    have hWeak := mul_le_mul_of_nonneg_left hq hy.le
    linarith only [hWeak, he]

theorem HalfPlane.holds_iff_lower (h : HalfPlane) (hy : h.y < 0) (q : Point) :
    h.Holds q ↔ h.line.eval q.1 ≤ q.2 := by
  have he := h.scale_line hy.ne q.1
  change h.x * q.1 + h.y * q.2 ≤ h.limit ↔ _
  constructor
  · intro hq
    by_contra! hn
    have hStrict := mul_lt_mul_of_neg_left hn hy
    linarith only [hq, hStrict, he]
  · intro hq
    have hWeak := mul_le_mul_of_nonpos_left hq hy.le
    linarith only [hWeak, he]

structure CellBands where
  minX : ℝ
  maxX : ℝ
  possible : Bool
  lower : List AffineLine
  upper : List AffineLine

def CellBands.Holds (bands : CellBands) (q : Point) : Prop :=
  bands.possible = true ∧ bands.minX ≤ q.1 ∧ q.1 ≤ bands.maxX ∧
    (∀ l ∈ bands.lower, l.eval q.1 ≤ q.2) ∧ ∀ l ∈ bands.upper, q.2 ≤ l.eval q.1

def CellBands.rectangle (r : ℝ) : CellBands := ⟨-r, r, true, [⟨0, -r⟩], [⟨0, r⟩]⟩

theorem CellBands.rectangle_holds (r : ℝ) (q : Point) :
    (CellBands.rectangle r).Holds q ↔ q ∈ queryRectangle r := by
  change (CellBands.rectangle r).Holds q ↔ (-r ≤ q.1 ∧ q.1 ≤ r) ∧ (-r ≤ q.2 ∧ q.2 ≤ r)
  simp [CellBands.rectangle, CellBands.Holds, AffineLine.eval, and_assoc]

def CellBands.insert (bands : CellBands) (h : HalfPlane) : CellBands :=
  if 0 < h.y then { bands with upper := h.line :: bands.upper }
  else if h.y < 0 then { bands with lower := h.line :: bands.lower }
  else if 0 < h.x then { bands with maxX := min bands.maxX (h.limit / h.x) }
  else if h.x < 0 then { bands with minX := max bands.minX (h.limit / h.x) }
  else { bands with possible := bands.possible && decide (0 ≤ h.limit) }

theorem CellBands.insert_holds (bands : CellBands) (h : HalfPlane) (q : Point) :
    (bands.insert h).Holds q ↔ bands.Holds q ∧ h.Holds q := by
  by_cases hy : 0 < h.y
  · simp only [CellBands.insert, ite_eq_left hy, CellBands.Holds, List.forall_mem_cons,
      h.holds_iff_upper hy]
    tauto
  by_cases hy' : h.y < 0
  · simp only [CellBands.insert, ite_eq_right hy, ite_eq_left hy', CellBands.Holds, List.forall_mem_cons,
      h.holds_iff_lower hy']
    tauto
  have hyZero : h.y = 0 := le_antisymm (le_of_not_gt hy) (le_of_not_gt hy')
  by_cases hx : 0 < h.x
  · have hBound : h.Holds q ↔ q.1 ≤ h.limit / h.x := by
      simp only [HalfPlane.Holds, hyZero, zero_mul, add_zero, le_div_iff₀ hx, mul_comm q.1 h.x]
    simp only [CellBands.insert, ite_eq_right hy, ite_eq_right hy', ite_eq_left hx, CellBands.Holds, le_min_iff, hBound]
    tauto
  by_cases hx' : h.x < 0
  · have hBound : h.Holds q ↔ h.limit / h.x ≤ q.1 := by
      simp only [HalfPlane.Holds, hyZero, zero_mul, add_zero, div_le_iff_of_neg' hx']
    simp only [CellBands.insert, ite_eq_right hy, ite_eq_right hy', ite_eq_right hx, ite_eq_left hx',
      CellBands.Holds, max_le_iff, hBound]
    tauto
  have hxZero : h.x = 0 := le_antisymm (le_of_not_gt hx) (le_of_not_gt hx')
  rw [CellBands.insert, ite_eq_right hy, ite_eq_right hy', ite_eq_right hx, ite_eq_right hx']
  simp only [CellBands.Holds, HalfPlane.Holds, hyZero, hxZero, zero_mul, add_zero, Bool.and_eq_true, decide_eq_true_eq]
  tauto

def collectCellBands : List HalfPlane → CellBands → Counted CellBands
  | [], bands => ⟨bands, 4⟩
  | h :: rows, bands =>
    let rest := collectCellBands rows (bands.insert h)
    ⟨rest.out, rest.steps + 32⟩

theorem collectCellBands_holds (rows : List HalfPlane) (bands : CellBands) (q : Point) :
    (collectCellBands rows bands).out.Holds q ↔ bands.Holds q ∧ ∀ h ∈ rows, h.Holds q := by
  induction rows generalizing bands with
  | nil => simp [collectCellBands]
  | cons h rows ih =>
    change (collectCellBands rows (bands.insert h)).out.Holds q ↔ _
    rw [ih, CellBands.insert_holds]
    simp only [List.forall_mem_cons, and_assoc]

theorem collectCellBands_steps (rows : List HalfPlane) (bands : CellBands) :
    (collectCellBands rows bands).steps = 32 * rows.length + 4 := by
  induction rows generalizing bands with
  | nil => rfl
  | cons h rows ih =>
    change (collectCellBands rows (bands.insert h)).steps + 32 = _
    rw [ih, List.length_cons, Nat.mul_succ]

def neighborHalfPlane (w u : Lift) : HalfPlane :=
  ⟨u.1.1 - w.1.1, u.1.2 - w.1.2, w.2 - u.2⟩

theorem neighborHalfPlane_holds (w u : Lift) (q : Point) :
    (neighborHalfPlane w u).Holds q ↔ value q u ≤ value q w := by
  unfold HalfPlane.Holds neighborHalfPlane value
  dsimp only
  constructor <;> intro h <;> nlinarith only [h]

def prepareCellBands (r : ℝ) (w : Lift) (neighbors : List Lift) : Counted CellBands :=
  let data := collectCellBands (neighbors.map (neighborHalfPlane w)) (CellBands.rectangle r)
  ⟨data.out, data.steps + 12 * neighbors.length + 8⟩

theorem prepareCellBands_steps (r : ℝ) (w : Lift) (neighbors : List Lift) :
    (prepareCellBands r w neighbors).steps = 44 * neighbors.length + 12 := by
  simp only [prepareCellBands, collectCellBands_steps, List.length_map]
  omega

theorem prepareCellBands_correct (r : ℝ) {S : Set Lift} {w : Lift} (neighbors : List Lift)
    (hSubset : ∀ v ∈ neighbors, v ∈ S) (hCone : ConeGenerated S w neighbors.toFinset) :
    {q | (prepareCellBands r w neighbors).out.Holds q} = Cell (queryRectangle r) S w := by
  have hNeighbors : (neighbors.toFinset : Set Lift) ⊆ S := fun u hu => hSubset u (List.mem_toFinset.mp hu)
  rw [cell_given_neighbors (queryRectangle r) hNeighbors hCone]
  ext q
  simp only [Set.mem_ofPred_eq, prepareCellBands, collectCellBands_holds, CellBands.rectangle_holds,
    List.forall_mem_map, neighborHalfPlane_holds, List.mem_toFinset]

end ConvexLean.AreaEnvelope
