import ConvexLean.AreaCellBands

/-! For a proposed cross-child pair, the exact range on its tie line is
the intersection of one-dimensional inequalities from both incidence rows. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)
open scoped Classical

def bridgeLine (u v : Lift) : AffineLine :=
  ⟨(u.1.2 - v.1.2) / (v.1.1 - u.1.1), (u.2 - v.2) / (v.1.1 - u.1.1)⟩

theorem bridgeLine_tie (u v : Lift) (h : u.1.1 ≠ v.1.1) (y : ℝ) :
    value ((bridgeLine u v).eval y, y) u = value ((bridgeLine u v).eval y, y) v := by
  have hDx : v.1.1 - u.1.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  unfold bridgeLine AffineLine.eval value
  dsimp only
  field_simp [hDx] <;> ring

theorem bridgeLine_unique (u v : Lift) (h : u.1.1 ≠ v.1.1) {x y : ℝ}
    (hTie : value (x, y) u = value (x, y) v) : x = (bridgeLine u v).eval y := by
  have hLine := bridgeLine_tie u v h y
  have hProduct : (u.1.1 - v.1.1) * (x - (bridgeLine u v).eval y) = 0 := by
    simp only [value] at hTie hLine
    linear_combination hTie - hLine
  exact sub_eq_zero.mp ((mul_eq_zero.mp hProduct).resolve_left (sub_ne_zero.mpr h))

def HalfPlane.alongBridge (constraint : HalfPlane) (line : AffineLine) : HalfPlane :=
  ⟨constraint.x * line.slope + constraint.y, 0, constraint.limit - constraint.x * line.intercept⟩

theorem HalfPlane.alongBridge_holds (constraint : HalfPlane) (line : AffineLine) (y : ℝ) :
    (constraint.alongBridge line).Holds (y, 0) ↔ constraint.Holds (line.eval y, y) := by
  simp only [HalfPlane.alongBridge, HalfPlane.Holds, AffineLine.eval]
  constructor <;> intro h <;> nlinarith only [h]

def prepareBridgeInterval (low high : ℝ) (u v : Lift) (un vn : List Lift) : Counted CellBands :=
  let line := bridgeLine u v
  let a := collectCellBands (un.map fun z => (neighborHalfPlane u z).alongBridge line) ⟨low, high, true, [], []⟩
  let b := collectCellBands (vn.map fun z => (neighborHalfPlane v z).alongBridge line) a.out
  ⟨b.out, a.steps + b.steps + 28 * (un.length + vn.length) + 20⟩

theorem prepareBridgeInterval_steps (low high : ℝ) (u v : Lift) (un vn : List Lift) :
    (prepareBridgeInterval low high u v un vn).steps = 60 * (un.length + vn.length) + 28 := by
  simp only [prepareBridgeInterval, collectCellBands_steps, List.length_map]
  omega

theorem prepareBridgeInterval_correct (low high : ℝ) {S T : Set Lift} (u v : Lift)
    (un vn : List Lift) (hUn : ∀ w ∈ un, w ∈ S) (hVn : ∀ w ∈ vn, w ∈ T)
    (hUCone : ConeGenerated S u un.toFinset) (hVCone : ConeGenerated T v vn.toFinset) (y : ℝ) :
    (prepareBridgeInterval low high u v un vn).out.Holds (y, 0) ↔
      y ∈ Set.Icc low high ∧
        (∀ w ∈ S, value ((bridgeLine u v).eval y, y) w ≤ value ((bridgeLine u v).eval y, y) u) ∧
        ∀ w ∈ T, value ((bridgeLine u v).eval y, y) w ≤ value ((bridgeLine u v).eval y, y) v := by
  let q : Point := ((bridgeLine u v).eval y, y)
  have hU : (∀ w ∈ un, value q w ≤ value q u) ↔ ∀ w ∈ S, value q w ≤ value q u := by
    exact ⟨fun hw => neighbors_suffice hUCone q (fun w hw' => hw w (List.mem_toFinset.mp hw')),
      fun hw w hw' => hw w (hUn w hw')⟩
  have hV : (∀ w ∈ vn, value q w ≤ value q v) ↔ ∀ w ∈ T, value q w ≤ value q v := by
    exact ⟨fun hw => neighbors_suffice hVCone q (fun w hw' => hw w (List.mem_toFinset.mp hw')),
      fun hw w hw' => hw w (hVn w hw')⟩
  simp only [prepareBridgeInterval, collectCellBands_holds, List.forall_mem_map,
    HalfPlane.alongBridge_holds, neighborHalfPlane_holds]
  change ((⟨low, high, true, [], []⟩ : CellBands).Holds (y, 0) ∧ (∀ w ∈ un, value q w ≤ value q u)) ∧
    (∀ w ∈ vn, value q w ≤ value q v) ↔ _
  rw [hU, hV]
  simp [CellBands.Holds, Set.mem_Icc, q, and_assoc]

private theorem collectCellBands_horizontal (constraints : List HalfPlane) (init : CellBands)
    (hHorizontal : ∀ h ∈ constraints, h.y = 0) :
    (collectCellBands constraints init).out.lower = init.lower ∧
      (collectCellBands constraints init).out.upper = init.upper := by
  induction constraints generalizing init with
  | nil => simp [collectCellBands]
  | cons h rest ih =>
    have hy := hHorizontal h (by simp)
    have hRest := ih (init.insert h) (fun g hg => hHorizontal g (List.mem_cons_of_mem _ hg))
    have hInsert : (init.insert h).lower = init.lower ∧ (init.insert h).upper = init.upper := by
      by_cases hp : 0 < h.x <;> by_cases hn : h.x < 0 <;> simp [CellBands.insert, hy, hp, hn]
    exact ⟨hRest.1.trans hInsert.1, hRest.2.trans hInsert.2⟩

theorem prepareBridgeInterval_endpoints (low high : ℝ) (u v : Lift) (un vn : List Lift) (y : ℝ) :
    let range := (prepareBridgeInterval low high u v un vn).out
    range.Holds (y, 0) ↔ range.possible = true ∧ y ∈ Set.Icc range.minX range.maxX := by
  let line := bridgeLine u v
  let initial : CellBands := ⟨low, high, true, [], []⟩
  let a := (collectCellBands (un.map fun z => (neighborHalfPlane u z).alongBridge line) initial).out
  let b := (collectCellBands (vn.map fun z => (neighborHalfPlane v z).alongBridge line) a).out
  have hA := collectCellBands_horizontal _ initial (by
    intro h hh
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hh
    rfl : ∀ h ∈ un.map (fun z => (neighborHalfPlane u z).alongBridge line), h.y = 0)
  have hB := collectCellBands_horizontal _ a (by
    intro h hh
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hh
    rfl : ∀ h ∈ vn.map (fun z => (neighborHalfPlane v z).alongBridge line), h.y = 0)
  have hLower : b.lower = [] := hB.1.trans hA.1
  have hUpper : b.upper = [] := hB.2.trans hA.2
  change b.Holds (y, 0) ↔ b.possible = true ∧ y ∈ Set.Icc b.minX b.maxX
  simp [CellBands.Holds, Set.mem_Icc, hLower, hUpper]

end ConvexLean.AreaEnvelope
