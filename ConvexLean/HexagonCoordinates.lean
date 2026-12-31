import ConvexLean.PackingPerturbation
import ConvexLean.ProjectionTriangle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

/-! The six groups in the ordinary hexagon construction. Group order is
`A, B, C, U, V, W`; the canonical order starts at `C`. -/

namespace ConvexLean.HexagonCoordinates

noncomputable section

def numerator (g : Fin 6) : Point :=
  match g.val with
  | 0 => (0, -1)
  | 1 => (1, 1 / 2)
  | 2 => (-1, 1 / 2)
  | 3 => (1, -1 / 2)
  | 4 => (0, 1)
  | _ => (-1, -1 / 2)

def denominator (δ : ℝ) (g : Fin 6) (i : ℕ) : ℝ :=
  if g.val < 3 then 1 - δ * i else 2 - δ * (i + 1 / 2)

def scaled (a : Point) (s : ℝ) : Point := (a.1 / s, a.2 / s)

def vertex (δ : ℝ) (g : Fin 6) (i : ℕ) : Point := scaled (numerator g) (denominator δ g i)

def det (a b : Point) : ℝ := a.1 * b.2 - a.2 * b.1

theorem orient_scaled_side (a b : Point) {sa sb sm : ℝ} (ha : sa ≠ 0) (hb : sb ≠ 0) (hm : sm ≠ 0) :
    orient (scaled a sa) (scaled (a + b) sm) (scaled b sb) =
      det a b * ((sa + sb - sm) / (sa * sb * sm)) := by
  simp only [orient, scaled, det, Prod.fst_add, Prod.snd_add]
  field_simp [ha, hb, hm] <;> ring

def corner (s : Fin 3) : Fin 6 := ⟨s.val, by omega⟩
def nextCorner (s : Fin 3) : Fin 6 := ⟨(s.val + 1) % 3, by omega⟩
def midpointGroup (s : Fin 3) : Fin 6 := ⟨s.val + 3, by omega⟩

theorem group_sum (s : Fin 3) :
    numerator (midpointGroup s) = numerator (corner s) + numerator (nextCorner s) := by
  fin_cases s <;> ext <;> norm_num [numerator, midpointGroup, corner, nextCorner]

theorem group_det (s : Fin 3) : det (numerator (corner s)) (numerator (nextCorner s)) = 1 := by
  fin_cases s <;> norm_num [det, numerator, corner, nextCorner]

theorem corner_den (δ : ℝ) (s : Fin 3) (i : ℕ) : denominator δ (corner s) i = 1 - δ * i := by
  simp [denominator, corner, s.isLt]

theorem nextCorner_den (δ : ℝ) (s : Fin 3) (i : ℕ) : denominator δ (nextCorner s) i = 1 - δ * i := by
  simp [denominator, nextCorner, Nat.mod_lt _ (by decide : 0 < 3)]

theorem midpoint_den (δ : ℝ) (s : Fin 3) (i : ℕ) :
    denominator δ (midpointGroup s) i = 2 - δ * (i + 1 / 2) := by
  simp [denominator, midpointGroup]

theorem orient_side_formula (δ : ℝ) (s : Fin 3) (i j l : ℕ)
    (hi : 1 - δ * i ≠ 0) (hj : 1 - δ * j ≠ 0) (hl : 2 - δ * (l + 1 / 2) ≠ 0) :
    orient (vertex δ (corner s) i) (vertex δ (midpointGroup s) l) (vertex δ (nextCorner s) j) =
      δ * ((l : ℝ) + 1 / 2 - i - j) / ((1 - δ * i) * (1 - δ * j) * (2 - δ * (l + 1 / 2))) := by
  rw [vertex, vertex, vertex, corner_den, nextCorner_den, midpoint_den, group_sum,
    orient_scaled_side _ _ hi hj hl, group_det, one_mul]
  congr 1
  ring

theorem orient_side_sign (δ : ℝ) (s : Fin 3) (i j l : ℕ) (hδ : 0 < δ)
    (hi : 0 < 1 - δ * i) (hj : 0 < 1 - δ * j) (hl : 0 < 2 - δ * (l + 1 / 2)) :
    (0 < orient (vertex δ (corner s) i) (vertex δ (midpointGroup s) l) (vertex δ (nextCorner s) j) ↔ i + j ≤ l) ∧
    (orient (vertex δ (corner s) i) (vertex δ (midpointGroup s) l) (vertex δ (nextCorner s) j) < 0 ↔ l < i + j) := by
  rw [orient_side_formula δ s i j l hi.ne' hj.ne' hl.ne']
  have hDen : 0 < (1 - δ * i) * (1 - δ * j) * (2 - δ * (l + 1 / 2)) := by positivity
  constructor
  · rw [lt_div_iff₀ hDen, zero_mul, mul_pos_iff_of_pos_left hδ]
    constructor
    · intro h
      by_contra! hNat
      have hCast : (l : ℝ) + 1 ≤ (i : ℝ) + j := by exact_mod_cast hNat
      linarith
    · intro h
      have hCast : (i : ℝ) + j ≤ l := by exact_mod_cast h
      linarith
  · rw [div_lt_iff₀ hDen, zero_mul]
    constructor
    · intro h
      have hNeg := neg_of_mul_neg_right h hδ.le
      by_contra! hNat
      have hCast : (i : ℝ) + j ≤ l := by exact_mod_cast hNat
      linarith
    · intro h
      have hCast : (l : ℝ) + 1 ≤ (i : ℝ) + j := by exact_mod_cast h
      exact mul_neg_of_pos_of_neg hδ (by linarith)

theorem vertex_continuousAt_zero (g : Fin 6) (i : ℕ) : ContinuousAt (fun δ => vertex δ g i) 0 := by
  simp only [vertex, scaled, denominator]
  by_cases h : g.val < 3 <;> simp only [h, ite_true, ite_false] <;> fun_prop (disch := norm_num)

def canonicalGroup (s : Fin 6) : Fin 6 :=
  match s.val with
  | 0 => 2
  | 1 => 5
  | 2 => 0
  | 3 => 3
  | 4 => 1
  | _ => 4

def flatSide (a b c : Fin 6) : Prop :=
  (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 2 ∧ b = 3 ∧ c = 4) ∨ (a = 0 ∧ b = 4 ∧ c = 5)

theorem zero_nonflat {a b c : Fin 6} (ha : a < b) (hb : b < c) (hFlat : ¬ flatSide a b c)
    (i j k : ℕ) : 0 < orient (vertex 0 (canonicalGroup a) i) (vertex 0 (canonicalGroup b) j)
      (vertex 0 (canonicalGroup c) k) := by
  fin_cases a <;> fin_cases b <;> norm_num at ha <;> fin_cases c <;> norm_num at hb
  all_goals simp [flatSide] at hFlat
  all_goals norm_num [vertex, numerator, denominator, scaled, canonicalGroup, orient]

end
end ConvexLean.HexagonCoordinates
