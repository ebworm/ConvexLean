import ConvexLean.AreaEnvelope

/-! Exact classification of the coplanar lift case and reduction of its
support queries to planar support. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)
open scoped Classical

structure LiftPlane where
  xCoeff : ℝ
  yCoeff : ℝ
  offset : ℝ

def LiftPlane.height (plane : LiftPlane) (xy : Point) : ℝ :=
  plane.xCoeff * xy.1 + plane.yCoeff * xy.2 + plane.offset

def LiftPlane.Contains (plane : LiftPlane) (z : Lift) : Prop := z.2 = plane.height z.1

theorem write_projected_orientation (p a b c : Point) (da db dc : ℝ) :
    orient (write (a - p) da).1 (write (b - p) db).1 (write (c - p) dc).1 = orient a b c := by
  change orient (-(a.2 - p.2), a.1 - p.1) (-(b.2 - p.2), b.1 - p.1)
    (-(c.2 - p.2), c.1 - p.1) = orient a b c
  unfold orient
  simp only
  ring

private abbrev dx (u v : Lift) := v.1.1 - u.1.1
private abbrev dy (u v : Lift) := v.1.2 - u.1.2
private abbrev dz (u v : Lift) := v.2 - u.2

def throughLifts (u v w : Lift) : LiftPlane :=
  let D := orient u.1 v.1 w.1
  let a := (dz u v * dy u w - dz u w * dy u v) / D
  let b := (dx u v * dz u w - dx u w * dz u v) / D
  ⟨a, b, u.2 - a * u.1.1 - b * u.1.2⟩

def liftDet (u v w z : Lift) : ℝ :=
  (dx u v * dy u w - dx u w * dy u v) * dz u z -
    (dz u v * dy u w - dz u w * dy u v) * dx u z -
      (dx u v * dz u w - dx u w * dz u v) * dy u z

theorem liftDet_eq_residual (u v w z : Lift) (h : orient u.1 v.1 w.1 ≠ 0) :
    liftDet u v w z = orient u.1 v.1 w.1 * (z.2 - (throughLifts u v w).height z.1) := by
  let D := orient u.1 v.1 w.1
  let a := dz u v * dy u w - dz u w * dy u v
  let b := dx u v * dz u w - dx u w * dz u v
  have hD : D ≠ 0 := h
  have ha : D * (a / D) = a := by field_simp
  have hb : D * (b / D) = b := by field_simp
  have hOrient : dx u v * dy u w - dx u w * dy u v = D := by unfold D dx dy orient; ring
  change (dx u v * dy u w - dx u w * dy u v) * dz u z - a * dx u z - b * dy u z =
    D * (z.2 - ((a / D) * z.1.1 + (b / D) * z.1.2 + (u.2 - (a / D) * u.1.1 - (b / D) * u.1.2)))
  rw [hOrient]
  calc
    _ = D * dz u z - (D * (a / D)) * dx u z - (D * (b / D)) * dy u z := by rw [ha, hb]
    _ = _ := by unfold dx dy dz; ring

theorem throughLifts_contains_iff (u v w z : Lift) (h : orient u.1 v.1 w.1 ≠ 0) :
    (throughLifts u v w).Contains z ↔ liftDet u v w z = 0 := by
  rw [liftDet_eq_residual u v w z h, mul_eq_zero]
  exact ⟨fun he => Or.inr (sub_eq_zero.mpr he), fun he => sub_eq_zero.mp (he.resolve_left h)⟩

theorem throughLifts_anchors (u v w : Lift) (h : orient u.1 v.1 w.1 ≠ 0) :
    (throughLifts u v w).Contains u ∧ (throughLifts u v w).Contains v ∧ (throughLifts u v w).Contains w := by
  simp only [throughLifts_contains_iff _ _ _ _ h, liftDet, dx, dy, dz]
  constructor
  · ring
  constructor <;> ring

def testPlane (plane : LiftPlane) : List Lift → Counted Bool
  | [] => ⟨true, 4⟩
  | z :: zs =>
    if plane.Contains z then
      let suffix := testPlane plane zs
      ⟨suffix.out, suffix.steps + 32⟩
    else ⟨false, 32⟩

theorem testPlane_spec (plane : LiftPlane) (zs : List Lift) :
    ((testPlane plane zs).out = true ↔ ∀ z ∈ zs, plane.Contains z) ∧
      (testPlane plane zs).steps ≤ 32 * zs.length + 4 := by
  induction zs with
  | nil => simp [testPlane]
  | cons z zs ih =>
    by_cases h : plane.Contains z
    · have hSteps := ih.2
      rw [testPlane, ite_eq_left h]
      refine ⟨?_, ?_⟩
      · simpa [h] using ih.1
      · simp only [List.length_cons, Nat.mul_succ]; omega
    · rw [testPlane, ite_eq_right h]
      refine ⟨by simp [h], ?_⟩
      simp only [List.length_cons, Nat.mul_succ]; omega

def LiftPlane.adjustQuery (plane : LiftPlane) (q : Point) : Point :=
  (q.1 + plane.xCoeff, q.2 + plane.yCoeff)

def dot2 (p q : Point) : ℝ := p.1 * q.1 + p.2 * q.2

theorem value_on_lift_plane {plane : LiftPlane} (q : Point) {w : Lift} (hw : plane.Contains w) :
    value q w = dot2 w.1 (plane.adjustQuery q) + plane.offset := by
  unfold LiftPlane.Contains at hw
  unfold value dot2 LiftPlane.adjustQuery
  rw [hw]
  unfold LiftPlane.height
  ring

theorem lifted_support_iff_planar {plane : LiftPlane} (q : Point) (S : Set Lift) (w : Lift)
    (hw : plane.Contains w) (hS : ∀ u ∈ S, plane.Contains u) :
    (∀ u ∈ S, value q u ≤ value q w) ↔
      ∀ u ∈ S, dot2 u.1 (plane.adjustQuery q) ≤ dot2 w.1 (plane.adjustQuery q) := by
  constructor <;> intro h u hu <;> specialize h u hu
  · simpa only [value_on_lift_plane q (hS u hu), value_on_lift_plane q hw, add_le_add_iff_right] using h
  · simpa only [value_on_lift_plane q (hS u hu), value_on_lift_plane q hw, add_le_add_iff_right] using h

end ConvexLean.AreaEnvelope
