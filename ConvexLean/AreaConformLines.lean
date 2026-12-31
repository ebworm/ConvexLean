import ConvexLean.AreaConformGeometry

/-! A shared interval on a supporting line admits at most one side in each direction. -/
namespace ConvexLean.AreaPointLocation

open Cost (Counted)

noncomputable section

inductive SupportingLine where
  | vertical (x : ℝ)
  | graph (slope intercept : ℝ)

def SupportingLine.pointAt (line : SupportingLine) (t : ℝ) : Point :=
  match line with
  | .vertical x => (x, t)
  | .graph m b => (t, m * t + b)

def SupportingLine.axis (line : SupportingLine) : Point :=
  match line with
  | .vertical _ => (0, 1)
  | .graph m _ => (1, m)

theorem SupportingLine.sub_points (line : SupportingLine) (s t : ℝ) :
    line.pointAt t - line.pointAt s = (t - s) • line.axis := by
  cases line <;> ext <;> simp [SupportingLine.pointAt, SupportingLine.axis] <;> ring

theorem SupportingLine.between (line : SupportingLine) {s t r : ℝ} (hs : s < t) (hr : t < r) :
    line.pointAt t ∈ openSegment ℝ (line.pointAt s) (line.pointAt r) := by
  let u := (r - t) / (r - s)
  let v := (t - s) / (r - s)
  have h : 0 < r - s := sub_pos.mpr (hs.trans hr)
  refine ⟨u, v, div_pos (sub_pos.mpr hr) h, div_pos (sub_pos.mpr hs) h, ?_, ?_⟩
  · dsimp [u, v]; field_simp <;> ring
  · cases line <;> unfold SupportingLine.pointAt u v <;> ext <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      field_simp <;> ring

structure AlignedSide (line : SupportingLine) where
  triangle : Triangle
  start : ℝ
  finish : ℝ
  hStart : triangle.a = line.pointAt start
  hFinish : triangle.b = line.pointAt finish

def alignSide (T : Triangle) : Counted (Σ line, AlignedSide line) :=
  if h : T.a.1 = T.b.1 then
    ⟨⟨SupportingLine.vertical T.a.1, ⟨T, T.a.2, T.b.2, Prod.ext rfl rfl, Prod.ext h.symm rfl⟩⟩, 12⟩
  else
    let m := (T.b.2 - T.a.2) / (T.b.1 - T.a.1)
    let b := T.a.2 - m * T.a.1
    let w : AlignedSide (SupportingLine.graph m b) := ⟨T, T.a.1, T.b.1, Prod.ext rfl (by
      change T.a.2 = m * T.a.1 + b
      unfold b
      ring), Prod.ext rfl (by
      change T.b.2 = m * T.b.1 + b
      have hm : m * (T.b.1 - T.a.1) = T.b.2 - T.a.2 := div_mul_cancel₀ _ (sub_ne_zero.mpr (fun he => h he.symm))
      rw [mul_sub] at hm
      unfold b
      linarith)⟩
    ⟨⟨SupportingLine.graph m b, w⟩, 20⟩

theorem alignSide_verified (T : Triangle) : (alignSide T).out.2.triangle = T ∧ (alignSide T).steps ≤ 20 := by
  by_cases h : T.a.1 = T.b.1
  · rw [alignSide, dite_eq_left h]
    exact ⟨rfl, (by decide : (12 : ℕ) ≤ 20)⟩
  · rw [alignSide, dite_eq_right h]
    exact ⟨rfl, (le_rfl : (20 : ℕ) ≤ 20)⟩

private def Triangle.rotate (T : Triangle) : Triangle :=
  ⟨T.b, T.c, T.a, by rw [← orient_cycle T.a T.b T.c]; exact T.positive⟩

def alignTriangle (T : Triangle) : Counted (List (Σ line, AlignedSide line)) :=
  let first := alignSide T
  let second := alignSide T.rotate
  let third := alignSide T.rotate.rotate
  ⟨[first.out, second.out, third.out], first.steps + second.steps + third.steps + 8⟩

theorem alignTriangle_steps (T : Triangle) : (alignTriangle T).steps ≤ 68 := by
  have ha := (alignSide_verified T).2
  have hb := (alignSide_verified T.rotate).2
  have hc := (alignSide_verified T.rotate.rotate).2
  change (alignSide T).steps + (alignSide T.rotate).steps + (alignSide T.rotate.rotate).steps + 8 ≤ 68
  omega

theorem AlignedSide.ne {line : SupportingLine} (side : AlignedSide line) : side.start ≠ side.finish := by
  intro h
  exact side.triangle.ne_ab (by rw [side.hStart, side.hFinish, h])

theorem AlignedSide.point_mem {line : SupportingLine} (side : AlignedSide line) {t : ℝ}
    (hLo : min side.start side.finish < t) (hHi : t < max side.start side.finish) :
    line.pointAt t ∈ openSegment ℝ side.triangle.a side.triangle.b := by
  rw [side.hStart, side.hFinish]
  rcases lt_or_gt_of_ne side.ne with he | he
  · rw [min_eq_left he.le] at hLo
    rw [max_eq_right he.le] at hHi
    exact line.between hLo hHi
  · rw [min_eq_right he.le] at hLo
    rw [max_eq_left he.le] at hHi
    rw [openSegment_symm]
    exact line.between hLo hHi

theorem AlignedSide.interiors_overlap {line : SupportingLine} (a b : AlignedSide line) {x : ℝ}
    (hA : min a.start a.finish < x ∧ x < max a.start a.finish)
    (hB : min b.start b.finish < x ∧ x < max b.start b.finish)
    (hSame : (a.start < a.finish ↔ b.start < b.finish)) : a.triangle.Overlaps b.triangle := by
  let factor := (b.finish - b.start) / (a.finish - a.start)
  have hAne : a.finish - a.start ≠ 0 := sub_ne_zero.mpr a.ne.symm
  have hPos : 0 < factor := by
    rcases lt_or_gt_of_ne a.ne with h | h
    · exact div_pos (sub_pos.mpr (hSame.mp h)) (sub_pos.mpr h)
    · have hB' : b.finish < b.start := lt_of_le_of_ne (le_of_not_gt (fun hb => h.not_ge (hSame.mpr hb).le)) b.ne.symm
      exact div_pos_of_neg_of_neg (sub_neg.mpr hB') (sub_neg.mpr h)
  have hScale : b.triangle.b - b.triangle.a = factor • (a.triangle.b - a.triangle.a) := by
    rw [a.hStart, a.hFinish, b.hStart, b.hFinish, line.sub_points, line.sub_points, smul_smul]
    have hCancel : factor * (a.finish - a.start) = b.finish - b.start := div_mul_cancel₀ _ hAne
    rw [hCancel]
  exact same_direction_sides_overlap a.triangle.positive b.triangle.positive hPos hScale
    (a.point_mem hA.1 hA.2) (b.point_mem hB.1 hB.2)

theorem at_most_two_aligned_sides {line : SupportingLine} {m : ℕ} (sides : Fin m → AlignedSide line)
    (apart : ∀ i j, i ≠ j → ¬ (sides i).triangle.Overlaps (sides j).triangle) (x : ℝ) :
    (Finset.univ.filter fun i => min (sides i).start (sides i).finish < x ∧
      x < max (sides i).start (sides i).finish).card ≤ 2 := by
  classical
  let cross := Finset.univ.filter fun i => min (sides i).start (sides i).finish < x ∧
    x < max (sides i).start (sides i).finish
  let forward : {i : Fin m // i ∈ cross} → Bool := fun i => decide ((sides i.val).start < (sides i.val).finish)
  have hInjective : Function.Injective forward := by
    intro i j hDirection
    apply Subtype.ext
    by_contra hNe
    have hSame : ((sides i.val).start < (sides i.val).finish ↔ (sides j.val).start < (sides j.val).finish) := by
      constructor
      · intro h
        have he : forward i = true := decide_eq_true h
        exact of_decide_eq_true (hDirection.symm.trans he)
      · intro h
        have he : forward j = true := decide_eq_true h
        exact of_decide_eq_true (hDirection.trans he)
    exact apart i.val j.val hNe (AlignedSide.interiors_overlap (sides i.val) (sides j.val)
      (Finset.mem_filter.mp i.property).2 (Finset.mem_filter.mp j.property).2 hSame)
  have hCard := Fintype.card_le_of_injective forward hInjective
  simpa only [Fintype.card_coe, Fintype.card_bool, cross] using hCard

end
end ConvexLean.AreaPointLocation
