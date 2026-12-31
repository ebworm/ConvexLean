import ConvexLean.AnchorArc
import ConvexLean.AnchorOutsiders
import ConvexLean.FiniteStability
import ConvexLean.SupportingEdges
import Mathlib.Data.Fin.VecNotation

/-! The five-vertex intermediate polygons in the cross-anchor construction. -/

namespace ConvexLean.AnchorArc

open Filter
open scoped Topology

noncomputable section

def pentagon (m scale a b : ℝ) (p q r : Point) : Fin 5 → Point :=
  ![point m scale a, p, q, r, point m scale b]

def quadrilateral (p q r : Point) : Fin 4 → Point := ![0, p, q, r]

def AllLeftTurns {k : ℕ} (P : Fin k → Point) : Prop :=
  ∀ {a b c : Fin k}, a < b → b < c → 0 < orient (P a) (P b) (P c)

theorem two_arc_turn {m scale a b : ℝ} {p : Point} (hm : 0 < m) (hs : 0 < scale)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2 * m) (hp : (point m scale b).1 < p.1)
    (hSlope : slope (point m scale a) p < 2) :
    0 < orient (point m scale a) p (point m scale b) := by
  have hX := x_order hm hs hab hb
  rw [CrossingBound.orient_eq_slope_difference (hX.trans hp).ne' hX.ne']
  have hf := mul_pos (sub_pos.mpr (hX.trans hp)) (sub_pos.mpr hX)
  exact mul_pos hf (sub_pos.mpr (hSlope.trans (steep_secant hm hs ha hab hb)))

theorem beyond_arc_above {m scale a b : ℝ} {r : Point} (hm : 0 < m) (hs : 0 < scale)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2 * m) (hr : (point m scale b).1 < r.1)
    (hSlope : slope (point m scale a) r < 2) :
    orient r (point m scale a) (point m scale b) < 0 := by
  rw [orient_swap]
  exact neg_neg_of_pos (two_arc_turn hm hs ha hab hb hr hSlope)

theorem quadrilateral_limit (m a b : ℝ) (p q r : Point) :
    Set.range (pentagon m 0 a b p q r) = Set.range (quadrilateral p q r) := by
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact ⟨0, by simp [pentagon, quadrilateral, point, Prod.mk_zero_zero]⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨0, by simp [pentagon, quadrilateral, point, Prod.mk_zero_zero]⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact ⟨0, by simp [pentagon, quadrilateral, point, Prod.mk_zero_zero]⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

theorem pentagon_continuous (m a b : ℝ) (p q r : Point) (i : Fin 5) :
    Continuous (fun scale => pentagon m scale a b p q r i) := by
  fin_cases i <;> simp [pentagon, point] <;> constructor <;> fun_prop

theorem eventual_remote_exclusion (m a b : ℝ) {p q r z : Point}
    (h : z ∉ convexHull ℝ (Set.range (quadrilateral p q r))) :
    ∀ᶠ scale in 𝓝 (0 : ℝ), z ∉ convexHull ℝ (Set.range (pentagon m scale a b p q r)) :=
  eventually_outside_hull (fun scale => pentagon m scale a b p q r) (fun _ => z) 0
    (fun i => (pentagon_continuous m a b p q r i).continuousAt) continuousAt_const
    (by rw [quadrilateral_limit]; exact h)

private theorem eventually_all_indices {V : Type*} [Fintype V] {p : V → ℝ → Prop}
    (h : ∀ v, ∀ᶠ x in 𝓝 (0 : ℝ), p v x) : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ v, p v x :=
  (finite_eventually Finset.univ p (fun v _ => h v)).mono fun _ hx v => hx v (Finset.mem_univ _)

theorem eventual_shallow (m a : ℝ) {p : Point} {c : ℝ} (hp : 0 < p.1)
    (hs : slope (0 : Point) p < c) : ∀ᶠ s in 𝓝 (0 : ℝ),
    (point m s a).1 < p.1 ∧ slope (point m s a) p < c := by
  have hCont : Continuous (fun s => point m s a) := by unfold point; fun_prop
  have hX : ContinuousAt (fun s => p.1 - (point m s a).1) 0 := continuousAt_const.sub hCont.continuousAt.fst
  have hY : ContinuousAt (fun s => p.2 - (point m s a).2) 0 := continuousAt_const.sub hCont.continuousAt.snd
  have hDen : p.1 - (point m 0 a).1 ≠ 0 := by simpa [point] using hp.ne'
  have hSlope : ContinuousAt (fun s => slope (point m s a) p) 0 := hY.div hX hDen
  have h₁ := eventually_positive_of_continuousAt_zero hX (by simpa [point] using hp)
  have h₂ := eventually_positive_of_continuousAt_zero (continuousAt_const.sub hSlope)
    (show 0 < c - slope (point m 0 a) p by simpa [point, Prod.mk_zero_zero] using sub_pos.mpr hs)
  exact (h₁.and h₂).mono (fun _ ht => ⟨sub_pos.mp ht.1, sub_pos.mp ht.2⟩)

theorem pentagon_limit_turn {m a b : ℝ} {p q r : Point} (h : AllLeftTurns (quadrilateral p q r))
    {i j k : Fin 5} (hij : i < j) (hjk : j < k) (hNot : ¬ (i = 0 ∧ k = 4)) :
    0 < orient (pentagon m 0 a b p q r i) (pentagon m 0 a b p q r j) (pentagon m 0 a b p q r k) := by
  have hj : j.val < 4 := by have := k.isLt; exact (Fin.lt_def.mp hjk).trans_le (by omega)
  let i' : Fin 4 := ⟨i.val, (Fin.lt_def.mp hij).trans hj⟩
  let j' : Fin 4 := ⟨j.val, hj⟩
  have hCast (v : Fin 4) :
      pentagon m 0 a b p q r v.castSucc = quadrilateral p q r v := by
    fin_cases v <;> simp [pentagon, quadrilateral, point, Prod.mk_zero_zero]
  have hI : i = i'.castSucc := Fin.ext rfl
  have hJ : j = j'.castSucc := Fin.ext rfl
  have hIJ : i' < j' := hij
  rw [hI, hJ, hCast, hCast]
  by_cases hk : k.val < 4
  · let k' : Fin 4 := ⟨k.val,hk⟩
    have hK : k = k'.castSucc := Fin.ext rfl
    rw [hK, hCast]
    exact h hIJ (show j' < k' from hjk)
  · have hK : k = 4 := Fin.ext (by have := k.isLt; omega)
    have hZero : pentagon m 0 a b p q r (4 : Fin 5) = 0 := by
      simp [pentagon, point, Prod.mk_zero_zero]
    have hiPos : (0 : Fin 4) < i' := by
      have hi : i ≠ 0 := fun he => hNot ⟨he,hK⟩
      apply Fin.pos_iff_ne_zero.mpr
      intro he
      have hv : i.val = 0 := congrArg (@Fin.val 4) he
      exact hi (Fin.ext hv)
    have hl := h (a := 0) (b := i') (c := j') hiPos hIJ
    change 0 < orient (0 : Point) (quadrilateral p q r i') (quadrilateral p q r j') at hl
    rw [hK, hZero, ← orient_cycle (0 : Point) (quadrilateral p q r i') (quadrilateral p q r j')]
    exact hl

theorem eventually_pentagon_turns {m a b : ℝ} {p q r : Point} (hm : 0 < m)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2 * m)
    (hp : 0 < p.1) (hq : 0 < q.1) (hr : 0 < r.1)
    (hP : slope (0 : Point) p < 2) (hQ : slope (0 : Point) q < 2) (hR : slope (0 : Point) r < 2)
    (hQuad : AllLeftTurns (quadrilateral p q r)) :
    ∀ᶠ s in 𝓝 (0 : ℝ), 0 < s → AllLeftTurns (pentagon m s a b p q r) := by
  have hLimit : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i j k : Fin 5, i < j → j < k → ¬ (i = 0 ∧ k = 4) →
      0 < orient (pentagon m s a b p q r i) (pentagon m s a b p q r j) (pentagon m s a b p q r k) := by
    apply eventually_all_indices; intro i
    apply eventually_all_indices; intro j
    apply eventually_all_indices; intro k
    by_cases h : i < j ∧ j < k ∧ ¬ (i = 0 ∧ k = 4)
    · have hi := (pentagon_continuous m a b p q r i).continuousAt (x := 0)
      have hj := (pentagon_continuous m a b p q r j).continuousAt (x := 0)
      have hk := (pentagon_continuous m a b p q r k).continuousAt (x := 0)
      have hCont := ((hj.fst.sub hi.fst).mul (hk.snd.sub hi.snd)).sub ((hj.snd.sub hi.snd).mul (hk.fst.sub hi.fst))
      exact (eventually_positive_of_continuousAt_zero hCont (pentagon_limit_turn hQuad h.1 h.2.1 h.2.2)).mono
        (fun _ ht _ _ _ => ht)
    · exact Eventually.of_forall (fun _ h₁ h₂ h₃ => (h ⟨h₁, h₂, h₃⟩).elim)
  filter_upwards [hLimit, eventual_shallow m a hp hP, eventual_shallow m b hp hP,
    eventual_shallow m a hq hQ, eventual_shallow m b hq hQ, eventual_shallow m a hr hR, eventual_shallow m b hr hR]
    with s hOld hPa hPb hQa hQb hRa hRb hs i j k hij hjk
  by_cases he : i = 0 ∧ k = 4
  · obtain ⟨rfl, rfl⟩ := he
    have hLow : 0 < j.val := hij
    have hHigh : j.val < 4 := hjk
    have hMid : j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by omega
    rcases hMid with h | h | h
    · have he : j = (1 : Fin 5) := Fin.ext h
      rw [he]
      exact two_arc_turn hm hs ha hab hb hPb.1 hPa.2
    · have he : j = (2 : Fin 5) := Fin.ext h
      rw [he]
      exact two_arc_turn hm hs ha hab hb hQb.1 hQa.2
    · have he : j = (3 : Fin 5) := Fin.ext h
      rw [he]
      exact two_arc_turn hm hs ha hab hb hRb.1 hRa.2
  · exact hOld i j k hij hjk he

theorem hull_x_lower {S : Set Point} {lo : ℝ} (h : ∀ z ∈ S, lo ≤ z.1) {z : Point}
    (hz : z ∈ convexHull ℝ S) : lo ≤ z.1 :=
  convexHull_min (fun z hz => h z hz) (convex_halfSpace_ge (LinearMap.fst ℝ ℝ ℝ).isLinear lo) hz

theorem earlier_arc_outside {m scale z a b : ℝ} {p q r : Point} (hm : 0 < m) (hs : 0 < scale)
    (hza : z < a) (hab : a < b) (hb : b ≤ 2 * m)
    (hp : (point m scale b).1 < p.1) (hq : (point m scale b).1 < q.1) (hr : (point m scale b).1 < r.1) :
    point m scale z ∉ convexHull ℝ (Set.range (pentagon m scale a b p q r)) := by
  have hAB := x_order hm hs hab hb
  have hBefore := x_order hm hs hza (hab.le.trans hb)
  intro hMember
  apply hBefore.not_ge
  apply hull_x_lower _ hMember
  rintro _ ⟨i, rfl⟩
  fin_cases i <;> simp [pentagon] <;> linarith

theorem later_arc_outside {m scale a b z : ℝ} {p q r : Point} (hm : 0 < m) (hs : 0 < scale)
    (hb : 0 ≤ b) (hbz : b < z) (hz : z ≤ 2 * m) (hr : (point m scale z).1 < r.1)
    (hSlope : slope (point m scale b) r < 2)
    (hTurns : AllLeftTurns (pentagon m scale a b p q r)) :
    point m scale z ∉ convexHull ℝ (Set.range (pentagon m scale a b p q r)) := by
  let S := Set.range (pentagon m scale a b p q r)
  have hR : r ∈ S := ⟨3, rfl⟩
  have hD : point m scale b ∈ S := ⟨4, rfl⟩
  have hLeft : ∀ v ∈ S, v = r ∨ v = point m scale b ∨ 0 < orient r (point m scale b) v := by
    rintro v ⟨i, rfl⟩
    by_cases hi : i < 3
    · right; right
      have h := hTurns hi (show (3 : Fin 5) < 4 by decide)
      rw [orient_cycle r (point m scale b) (pentagon m scale a b p q r i),
        orient_cycle (point m scale b) (pentagon m scale a b p q r i) r]
      exact h
    · by_cases hEq : i = 3
      · subst i; exact Or.inl rfl
      · have hEq4 : i = (4 : Fin 5) := i.ext (by have := i.isLt; omega)
        subst i
        exact Or.inr (Or.inl rfl)
  intro he
  exact (beyond_arc_above hm hs hb hbz hz hr hSlope).not_ge ((convexHull_supporting_segment hR hD hLeft).1 he)

end
end ConvexLean.AnchorArc
