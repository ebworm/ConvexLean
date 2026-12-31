import ConvexLean.AnchorPentagon

/-! Replace the right arc endpoint by two nearby points in the witness word. -/

namespace ConvexLean.AnchorArc

open Filter
open scoped Topology

noncomputable section

def twin (b : Point) (offset : ℝ) : Point := (b.1 + offset, b.2 + offset)

def hexagon (s p q r d : Point) (offset : ℝ) : Fin 6 → Point := ![s, p, q, r, twin d offset, d]

def originalIndex (i : Fin 6) : Fin 5 := ⟨min i.val 4, by omega⟩

theorem hexagon_limit_point (s p q r d : Point) (i : Fin 6) :
    hexagon s p q r d 0 i = (![s, p, q, r, d] : Fin 5 → Point) (originalIndex i) := by
  fin_cases i <;> simp [hexagon, originalIndex, twin]

theorem hexagon_limit_range (s p q r d : Point) :
    Set.range (hexagon s p q r d 0) = Set.range (![s, p, q, r, d] : Fin 5 → Point) := by
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨originalIndex i, (hexagon_limit_point s p q r d i).symm⟩
  · rintro ⟨i, rfl⟩
    refine ⟨i.castSucc, ?_⟩
    rw [hexagon_limit_point]
    congr 1
    have hi : i.castSucc.val ≤ 4 := by
      change i.val ≤ 4
      have := i.isLt
      omega
    exact Fin.ext (min_eq_left hi)

theorem hexagon_continuous (s p q r d : Point) (i : Fin 6) :
    Continuous (fun offset => hexagon s p q r d offset i) := by
  fin_cases i <;> simp [hexagon, twin] <;> constructor <;> fun_prop

theorem twin_triangle (d z : Point) {offset : ℝ} (hPos : 0 < offset)
    (hX : z.1 ≠ d.1) (hSlope : 0 < (z.1 - d.1) * (1 - slope d z)) :
    0 < orient z (twin d offset) d := by
  rw [orient_cycle z (twin d offset) d, orient_cycle (twin d offset) d z]
  have hEq : orient d z (twin d offset) = offset * ((z.1 - d.1) * (1 - slope d z)) := by
    unfold orient twin
    linear_combination offset * slope_mul_dx (a := d) (b := z) hX
  rw [hEq]
  exact mul_pos hPos hSlope

theorem twin_after_remote {d z : Point} {offset : ℝ} (hPos : 0 < offset)
    (hX : d.1 < z.1) (hSlope : slope d z < 1) : 0 < orient z (twin d offset) d :=
  twin_triangle d z hPos hX.ne' (mul_pos (sub_pos.mpr hX) (sub_pos.mpr hSlope))

theorem twin_after_anchor {d s : Point} {offset : ℝ} (hPos : 0 < offset)
    (hX : s.1 < d.1) (hSlope : 1 < slope s d) : 0 < orient s (twin d offset) d := by
  apply twin_triangle d s hPos hX.ne
  rw [slope_symm d s]
  exact mul_pos_of_neg_of_neg (sub_neg.mpr hX) (sub_neg.mpr hSlope)

private theorem eventually_all_fin {k : ℕ} {p : Fin k → ℝ → Prop}
    (h : ∀ i, ∀ᶠ x in 𝓝 (0 : ℝ), p i x) : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ i, p i x :=
  (finite_eventually Finset.univ p (fun i _ => h i)).mono (fun _ hx i => hx i (Finset.mem_univ _))

theorem eventually_hexagon_turns {s p q r d : Point}
    (hBase : AllLeftTurns (![s, p, q, r, d] : Fin 5 → Point))
    (hS : s.1 < d.1) (hSD : 1 < slope s d)
    (hP : d.1 < p.1) (hQ : d.1 < q.1) (hR : d.1 < r.1)
    (hDP : slope d p < 1) (hDQ : slope d q < 1) (hDR : slope d r < 1) :
    ∀ᶠ offset in 𝓝 (0 : ℝ), 0 < offset → AllLeftTurns (hexagon s p q r d offset) := by
  have hLimit : ∀ᶠ offset in 𝓝 (0 : ℝ), ∀ i j k : Fin 6, i < j → j < k → ¬ (j = 4 ∧ k = 5) →
      0 < orient (hexagon s p q r d offset i) (hexagon s p q r d offset j) (hexagon s p q r d offset k) := by
    apply eventually_all_fin; intro i
    apply eventually_all_fin; intro j
    apply eventually_all_fin; intro k
    by_cases h : i < j ∧ j < k ∧ ¬ (j = 4 ∧ k = 5)
    · have hs₁ : (i.val : ℕ) < j.val := h.1
      have hs₂ : (j.val : ℕ) < k.val := h.2.1
      have hs₃ : j.val < 4 := by
        by_contra! hn
        have hj := j.isLt
        have hk := k.isLt
        exact h.2.2 ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
      have hi : originalIndex i < originalIndex j := by change min i.val 4 < min j.val 4; omega
      have hj : originalIndex j < originalIndex k := by change min j.val 4 < min k.val 4; omega
      have hAt0 : 0 < orient (hexagon s p q r d 0 i) (hexagon s p q r d 0 j) (hexagon s p q r d 0 k) := by
        rw [hexagon_limit_point, hexagon_limit_point, hexagon_limit_point]
        exact hBase hi hj
      have hA := (hexagon_continuous s p q r d i).continuousAt (x := 0)
      have hB := (hexagon_continuous s p q r d j).continuousAt (x := 0)
      have hC := (hexagon_continuous s p q r d k).continuousAt (x := 0)
      have hCont := ((hB.fst.sub hA.fst).mul (hC.snd.sub hA.snd)).sub ((hB.snd.sub hA.snd).mul (hC.fst.sub hA.fst))
      exact (eventually_positive_of_continuousAt_zero hCont hAt0).mono (fun _ ht _ _ _ => ht)
    · exact Eventually.of_forall (fun _ h₁ h₂ h₃ => (h ⟨h₁, h₂, h₃⟩).elim)
  filter_upwards [hLimit] with offset hOld hPos i j k hij hjk
  by_cases he : j = 4 ∧ k = 5
  · obtain ⟨rfl, rfl⟩ := he
    have hHigh : i.val < 4 := hij
    have hFirst : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
    rcases hFirst with h | h | h | h
    · have he : i = (0 : Fin 6) := Fin.ext h
      rw [he]
      exact twin_after_anchor hPos hS hSD
    · have he : i = (1 : Fin 6) := Fin.ext h
      rw [he]
      exact twin_after_remote hPos hP hDP
    · have he : i = (2 : Fin 6) := Fin.ext h
      rw [he]
      exact twin_after_remote hPos hQ hDQ
    · have he : i = (3 : Fin 6) := Fin.ext h
      rw [he]
      exact twin_after_remote hPos hR hDR
  · exact hOld i j k hij hjk he

end
end ConvexLean.AnchorArc
