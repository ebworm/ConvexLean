import ConvexLean.HexagonStability
import ConvexLean.PerturbTurns
import ConvexLean.EmptyCoordinates

namespace ConvexLean.HexagonCoordinates

def fits {K : ℕ} (indices : Fin 6 → Fin K) : Prop :=
  ∀ s : Fin 3, (indices (corner s)).val + (indices (nextCorner s)).val ≤ (indices (midpointGroup s)).val

theorem Stable.side_sign {K : ℕ} {δ : ℝ} (h : Stable K δ) (hd : 0 < δ) (s : Fin 3) (i j l : Fin K) :
    (0 < orient (vertex δ (corner s) i) (vertex δ (midpointGroup s) l) (vertex δ (nextCorner s) j) ↔
      i.val + j.val ≤ l.val) ∧
    (orient (vertex δ (corner s) i) (vertex δ (midpointGroup s) l) (vertex δ (nextCorner s) j) < 0 ↔
      l.val < i.val + j.val) := by
  apply orient_side_sign _ _ _ _ _ hd
  · simpa only [corner_den] using h.positive_den (corner s) i
  · simpa only [nextCorner_den] using h.positive_den (nextCorner s) j
  · simpa only [midpoint_den] using h.positive_den (midpointGroup s) l

noncomputable def canonicalVertex {K : ℕ} (δ : ℝ) (indices : Fin 6 → Fin K) (j : Fin 6) : Point :=
  vertex δ (canonicalGroup j) (indices (canonicalGroup j))

theorem Stable.canonical_turns {K : ℕ} {δ : ℝ} (hs : Stable K δ) (hd : 0 < δ) {indices : Fin 6 → Fin K}
    (hFit : fits indices) (a b c : Fin 6) (ha : a < b) (hb : b < c) :
    0 < orient (canonicalVertex δ indices a) (canonicalVertex δ indices b) (canonicalVertex δ indices c) := by
  by_cases hFlat : flatSide a b c
  · rcases hFlat with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact (hs.side_sign hd 2 (indices (corner 2)) (indices (nextCorner 2)) (indices (midpointGroup 2))).1.mpr (hFit 2)
    · exact (hs.side_sign hd 0 (indices (corner 0)) (indices (nextCorner 0)) (indices (midpointGroup 0))).1.mpr (hFit 0)
    · rw [orient_cycle]
      exact (hs.side_sign hd 1 (indices (corner 1)) (indices (nextCorner 1)) (indices (midpointGroup 1))).1.mpr (hFit 1)
  · exact hs.nonflat a b c ha hb hFlat _ _ _

theorem Stable.failed_midpoint_in_triangle {K : ℕ} {δ : ℝ} (hs : Stable K δ) (hd : 0 < δ)
    (s : Fin 3) (i j k l : Fin K) (hFail : l.val < i.val + j.val) :
    vertex δ (midpointGroup s) l ∈ Projection.triangle (vertex δ (corner s) i)
      (vertex δ (nextCorner s) j) (vertex δ (thirdCorner s) k) := by
  have hBad := (hs.side_sign hd s i j l).2.mpr hFail
  have hTri := hs.corner_turn s i j k
  have hSides := hs.other_sides s i j k l
  rw [orient_swap_last] at hBad
  exact (Projection.mem_triangle_iff hTri).mpr ⟨by linarith, hSides.1.le, hSides.2.le⟩

theorem Stable.raw_injective {K : ℕ} {δ : ℝ} (hs : Stable K δ) (hd : 0 < δ) :
    Function.Injective (fun x : Fin 6 × Fin K => vertex δ x.1 x.2) := by
  intro a b he
  obtain ⟨g, i⟩ := a
  obtain ⟨g', j⟩ := b
  change vertex δ g i = vertex δ g' j at he
  have hg : g = g' := by
    by_contra hn
    have hf := hs.separated g g' hn i j
    rw [he] at hf
    simpa [squareDistance] using hf
  subst g'
  have hi := (hs.positive_den g i).ne'
  have hj := (hs.positive_den g j).ne'
  have hF : (numerator g).1 / denominator δ g i = (numerator g).1 / denominator δ g j := congrArg Prod.fst he
  have hS : (numerator g).2 / denominator δ g i = (numerator g).2 / denominator δ g j := congrArg Prod.snd he
  have hn : (numerator g).1 ≠ 0 ∨ (numerator g).2 ≠ 0 := by fin_cases g <;> norm_num [numerator]
  have hDen : denominator δ g i = denominator δ g j := by
    rcases hn with hn | hn
    · field_simp [hi, hj] at hF
      exact hF.symm
    · field_simp [hi, hj] at hS
      exact hS.symm
  have hw : δ * (i.val : ℝ) = δ * (j.val : ℝ) := by
    by_cases hSmall : g.val < 3
    · rw [denominator, denominator, if_pos hSmall, if_pos hSmall] at hDen
      linarith only [hDen]
    · rw [denominator, denominator, if_neg hSmall, if_neg hSmall] at hDen
      linarith only [hDen]
  have hIdx : i = j := Fin.ext (Nat.cast_injective (mul_left_cancel₀ hd.ne' hw))
  exact Prod.ext rfl hIdx

end ConvexLean.HexagonCoordinates
