import ConvexLean.PolygonArea
import ConvexLean.Cost

/-! The additive score and support-query formulation for an area transition. -/

namespace ConvexLean.AreaEnvelope

noncomputable section

open Cost (Counted)

abbrev Lift := Point × ℝ

def value (q : Point) (w : Lift) : ℝ :=
  w.2 + w.1.1 * q.1 + w.1.2 * q.2

def write (v : Point) (score : ℝ) : Lift := ((-v.2, v.1), score)

theorem value_write (q v : Point) (score : ℝ) : value q (write v score) = score + PolygonArea.det v q := by
  unfold value write PolygonArea.det
  ring

private theorem value_combo (q : Point) (u v : Lift) (a b : ℝ) :
    value q (a • u + b • v) = a * value q u + b * value q v := by
  change a * u.2 + b * v.2 + (a * u.1.1 + b * v.1.1) * q.1 + (a * u.1.2 + b * v.1.2) * q.2 =
    a * value q u + b * value q v
  unfold value
  ring

theorem optimum_extends_to_hull (q : Point) (S : Set Lift) (w : Lift)
    (hBest : ∀ v ∈ S, value q v ≤ value q w) :
    ∀ v ∈ convexHull ℝ S, value q v ≤ value q w := by
  have hC : Convex ℝ {v : Lift | value q v ≤ value q w} := by
    intro x hx y hy a b ha hb hab
    change value q (a • x + b • y) ≤ value q w
    change value q x ≤ value q w at hx
    change value q y ≤ value q w at hy
    rw [value_combo]
    calc
      _ ≤ a * value q w + b * value q w :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = value q w := by rw [← add_mul, hab, one_mul]
  exact convexHull_min (fun v hv => hBest v hv) hC

def Cell (R : Set Point) (S : Set Lift) (w : Lift) : Set Point :=
  {q | q ∈ R ∧ ∀ v ∈ S, value q v ≤ value q w}

def tie (u v : Lift) : Set Point := {q | value q u = value q v}

theorem cells_meet_on_tie (R : Set Point) (S : Set Lift) {u v : Lift} (hu : u ∈ S) (hv : v ∈ S) :
    Cell R S u ∩ Cell R S v = Cell R S u ∩ tie u v := by
  ext q
  constructor
  · rintro ⟨hU, hV⟩
    exact ⟨hU, le_antisymm (hV.2 u hu) (hU.2 v hv)⟩
  · rintro ⟨hU, hEq⟩
    exact ⟨hU, hU.1, fun w hw => (hU.2 w hw).trans_eq hEq⟩

def scan (q : Point) : List Lift → Counted (Option Lift)
  | [] => ⟨none, 3⟩
  | w :: ws =>
    let tail := scan q ws
    let out := match tail.out with
      | none => some w
      | some v => if value q v ≤ value q w then some w else some v
    ⟨out, tail.steps + 24⟩

theorem scan_verified (q : Point) (ws : List Lift) :
    ((match (scan q ws).out with
      | none => ws = []
      | some w => w ∈ ws ∧ ∀ v ∈ ws, value q v ≤ value q w)) ∧
    (scan q ws).steps = 24 * ws.length + 3 := by
  induction ws with
  | nil => simp [scan]
  | cons w ws ih =>
    constructor
    · cases he : (scan q ws).out with
      | none =>
        have hNil : ws = [] := by simpa [he] using ih.1
        simp [scan, he, hNil]
      | some v =>
        have hResult : v ∈ ws ∧ ∀ a ∈ ws, value q a ≤ value q v := by simpa [he] using ih.1
        by_cases hLe : value q v ≤ value q w
        · simp only [scan, he, ite_eq_left hLe]
          refine ⟨List.mem_cons_self, ?_⟩
          intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · exact le_rfl
          · exact (hResult.2 a ha).trans hLe
        · simp only [scan, he, ite_eq_right hLe]
          refine ⟨List.mem_cons_of_mem _ hResult.1, ?_⟩
          intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · exact (lt_of_not_ge hLe).le
          · exact hResult.2 a ha
    · simp only [scan, ih.2, List.length_cons, Nat.mul_succ]

end
end ConvexLean.AreaEnvelope
