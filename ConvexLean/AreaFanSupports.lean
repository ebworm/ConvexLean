import ConvexLean.AreaFanEar

/-! Support inequalities are strict at the interior of a cavity. -/
namespace ConvexLean.AreaPointLocation

noncomputable section

private def dotLinear (d : Point) : Point →ₗ[ℝ] ℝ where
  toFun := dot d
  map_add' := by intro a b; unfold dot; simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' := by
    intro r a
    unfold dot
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
    ring

theorem interior_below_support {n : ℕ} (P : Input n) (center d : Point) (b : Fin n)
    (hInterior : center ∈ interior (convexHull ℝ (Set.range P.pt)))
    (hNonzero : d ≠ 0) (hSupports : ∀ u, dot d (P.pt u) ≤ dot d (P.pt b)) : dot d center < dot d (P.pt b) := by
  let bound := dot d (P.pt b)
  let half := {x : Point | dot d x ≤ bound}
  have hHull : convexHull ℝ (Set.range P.pt) ⊆ half :=
    convexHull_min (by rintro _ ⟨u, rfl⟩; exact hSupports u) (convex_halfSpace_le (dotLinear d).isLinear bound)
  have hm := (interior_mono hHull) hInterior
  have hCenter : dot d center ≤ bound := interior_subset hm
  apply lt_of_le_of_ne hCenter
  intro hEq
  let beyond := center + d
  have hSquare : 0 < d.1 ^ 2 + d.2 ^ 2 := by
    by_cases hx : d.1 = 0
    · have hy : d.2 ≠ 0 := fun hy => hNonzero (Prod.ext hx hy)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
  have hBeyond : bound < dot d beyond := by
    rw [← hEq]
    have he : dot d beyond = dot d center + (d.1 ^ 2 + d.2 ^ 2) := by
      unfold beyond dot
      simp only [Prod.fst_add, Prod.snd_add]
      ring
    rw [he]
    exact lt_add_of_pos_right _ hSquare
  have hClosure := segment_subset_closure_openSegment (left_mem_segment ℝ center beyond)
  obtain ⟨z, hz, hSeg⟩ := mem_closure_iff_nhds.mp hClosure _ (isOpen_interior.mem_nhds hm)
  obtain ⟨r, s, _, hs, hSum, rfl⟩ := hSeg
  have hCalc : dot d (r • center + s • beyond) = r * dot d center + s * dot d beyond := by
    unfold dot
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hLt : bound < dot d (r • center + s • beyond) := calc
    _ = r * bound + s * bound := by rw [← add_mul, hSum, one_mul]
    _ < r * bound + s * dot d beyond := by
      linarith only [mul_lt_mul_of_pos_left hBeyond hs]
    _ = _ := by rw [hCalc, hEq]
  exact hLt.not_ge (interior_subset hz)

/-- A direction exposes a unique vertex among the input points. -/
def StrictSupport {n : ℕ} (P : Input n) (b : Fin n) (d : Point) : Prop :=
  ∀ u, u ≠ b → dot d (P.pt u) < dot d (P.pt b)

theorem StrictSupport.interior_lt {n : ℕ} {P : Input n} {b u : Fin n} {d center : Point}
    (h : StrictSupport P b d) (hu : u ≠ b)
    (hInterior : center ∈ interior (convexHull ℝ (Set.range P.pt))) : dot d center < dot d (P.pt b) := by
  have hNonzero : d ≠ 0 := by
    intro hd
    have hLt := h u hu
    simp [hd, dot] at hLt
  apply interior_below_support P center d b hInterior hNonzero
  intro v
  rcases eq_or_ne v b with rfl | hv
  · exact le_rfl
  · exact (h v hv).le

private theorem strict_support_above {n : ℕ} (P : Input n)
    (hx : Function.Injective fun v => (P.pt v).1) (a b above : Fin n) (d : Point)
    (ha : dot d (P.pt a) < dot d (P.pt above)) (hb : dot d (P.pt b) < dot d (P.pt above)) :
    ∃ c direction, c ≠ a ∧ c ≠ b ∧ StrictSupport P c direction := by
  let Q : Input n := ⟨fun v => (dot d (P.pt v), (P.pt v).1), fun _ _ h => hx (congrArg Prod.snd h)⟩
  let score := fun v => ((sheared Q).pt v).1
  obtain ⟨c, _, hMax⟩ := (Finset.univ : Finset (Fin n)).exists_max_image score ⟨above, Finset.mem_univ _⟩
  have hA : score a < score c := (sheared_x_lt Q a above ha).trans_le (hMax above (Finset.mem_univ _))
  have hB : score b < score c := (sheared_x_lt Q b above hb).trans_le (hMax above (Finset.mem_univ _))
  let direction : Point := (d.1 + shearCoefficient Q, d.2)
  have hScore (i : Fin n) : dot direction (P.pt i) = score i := by
    change (d.1 + shearCoefficient Q) * (P.pt i).1 + d.2 * (P.pt i).2 =
      d.1 * (P.pt i).1 + d.2 * (P.pt i).2 + shearCoefficient Q * (P.pt i).1
    ring
  refine ⟨c, direction, fun h => hA.ne (congrArg score h.symm), fun h => hB.ne (congrArg score h.symm), ?_⟩
  intro v hv
  rw [hScore, hScore]
  exact lt_of_le_of_ne (hMax v (Finset.mem_univ _)) (fun e => hv (sheared_x_injective Q e))

theorem three_strict_supports_of_planar_span {n : ℕ} (P : Input n)
    (hx : Function.Injective fun v => (P.pt v).1) (hn : 2 ≤ n)
    (hSpan : ∀ a b : Fin n, a ≠ b → ∃ v, orient (P.pt a) (P.pt b) (P.pt v) ≠ 0) :
    ∃ (a b c : Fin n) (da db dc : Point), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      StrictSupport P a da ∧ StrictSupport P b db ∧ StrictSupport P c dc := by
  classical
  let zero : Fin n := ⟨0, by omega⟩
  let one : Fin n := ⟨1, by omega⟩
  let X : Fin n → ℝ := fun v => (P.pt v).1
  have hUniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨zero, Finset.mem_univ _⟩
  obtain ⟨a, _, hMin⟩ := (Finset.univ : Finset (Fin n)).exists_min_image X hUniv
  obtain ⟨b, _, hMax⟩ := (Finset.univ : Finset (Fin n)).exists_max_image X hUniv
  have hab : a ≠ b := by
    intro he
    have hEq (v : Fin n) : X v = X a := le_antisymm ((hMax v (Finset.mem_univ _)).trans_eq (congrArg X he.symm))
      (hMin v (Finset.mem_univ _))
    have hIds := congrArg Fin.val (hx ((hEq zero).trans (hEq one).symm))
    change 0 = 1 at hIds
    omega
  obtain ⟨v, hOri⟩ := hSpan a b hab
  let normal : Point := ((P.pt a).2 - (P.pt b).2, (P.pt b).1 - (P.pt a).1)
  have hDot (u : Fin n) : dot normal (P.pt u) - dot normal (P.pt a) = orient (P.pt a) (P.pt b) (P.pt u) := by
    unfold dot normal orient
    simp only
    ring
  have hAlong : dot normal (P.pt a) = dot normal (P.pt b) := by
    unfold dot normal
    simp only
    ring
  have hAbove : ∃ d : Point, dot d (P.pt a) < dot d (P.pt v) ∧ dot d (P.pt b) < dot d (P.pt v) := by
    rcases lt_or_gt_of_ne hOri with hNeg | hPos
    · have hnDot (u : Fin n) : dot (-normal) (P.pt u) = -dot normal (P.pt u) := by
        change (-normal.1) * (P.pt u).1 + (-normal.2) * (P.pt u).2 =
          -(normal.1 * (P.pt u).1 + normal.2 * (P.pt u).2)
        ring
      refine ⟨-normal, ?_, ?_⟩ <;> rw [hnDot, hnDot] <;> linarith [hDot v]
    · exact ⟨normal, by linarith [hDot v], by linarith [hDot v]⟩
  obtain ⟨d, hDa, hDb⟩ := hAbove
  obtain ⟨c, dc, hca, hcb, hDc⟩ := strict_support_above P hx a b v d hDa hDb
  refine ⟨a, b, c, (-1, 0), (1, 0), dc, hab, hca.symm, hcb.symm, ?_, ?_, hDc⟩
  · intro u hu
    have hLt := lt_of_le_of_ne (hMin u (Finset.mem_univ _)) (fun e => hu (hx e.symm))
    change (P.pt a).1 < (P.pt u).1 at hLt
    simp only [dot, neg_mul, one_mul, zero_mul, add_zero, neg_lt_neg_iff]
    exact hLt
  · intro u hu
    have hLt := lt_of_le_of_ne (hMax u (Finset.mem_univ _)) (fun e => hu (hx e))
    simpa only [dot, one_mul, zero_mul, add_zero] using hLt

theorem three_strict_supports {n : ℕ} (P : Input n)
    (hx : Function.Injective fun v => (P.pt v).1) (hGP : Projection.GeneralPosition P) (hn : 3 ≤ n) :
    ∃ (a b c : Fin n) (da db dc : Point), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      StrictSupport P a da ∧ StrictSupport P b db ∧ StrictSupport P c dc := by
  classical
  apply three_strict_supports_of_planar_span P hx (by omega)
  intro a b hab
  have hThird : ∃ v : Fin n, v ≠ a ∧ v ≠ b := by
    by_contra! hTwo
    have hSub : (Finset.univ : Finset (Fin n)) ⊆ {a, b} := by
      intro v _
      rcases eq_or_ne v a with rfl | h
      · simp
      · simp [hTwo v h]
    have hCard := Finset.card_le_card hSub
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_pair hab] at hCard
    omega
  obtain ⟨v, hva, hvb⟩ := hThird
  exact ⟨v, hGP a b v hab hva.symm hvb.symm⟩

open scoped BigOperators

theorem radial_fan_has_ear {n : ℕ} (P : Input n) (center : Point) (next : Equiv.Perm (Fin n))
    (hx : Function.Injective fun v => (P.pt v).1) (hGP : Projection.GeneralPosition P) (hn : 3 ≤ n)
    (hInterior : center ∈ interior (convexHull ℝ (Set.range P.pt)))
    (hCycle : ∀ u, next (next (next u)) ≠ u) (angle : Fin n → ℝ) (half : ℝ)
    (hPos : ∀ u, 0 ≤ angle u) (hSum : ∑ u, angle u = 2 * half)
    (hTriangles : ∀ u, 0 < orient center (P.pt u) (P.pt (next u)))
    (hAngles : ∀ u, (∑ v ∈ turnWindow next u, angle v) ≤ half →
      0 < orient center (P.pt (next.symm u)) (P.pt (next u))) :
    ∃ u, FanEar center (P.pt (next.symm u)) (P.pt u) (P.pt (next u)) := by
  obtain ⟨a, b, c, da, db, dc, hab, hac, hbc, hA, hB, hC⟩ := three_strict_supports P hx hGP hn
  have hNext (u : Fin n) : next u ≠ u := fun h => hCycle u (by simpa only [h])
  have hPrev (u : Fin n) : next.symm u ≠ u := fun h => hNext u ((congrArg next h).symm.trans (next.apply_symm_apply u))
  have hSupport (u : Fin n) (hu : u ∈ ({a, b, c} : Finset (Fin n))) : ∃ d, StrictSupport P u d := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact ⟨da, hA⟩
    · exact ⟨db, hB⟩
    · exact ⟨dc, hC⟩
  obtain ⟨u, _, hEar⟩ := three_exposed_corners_have_ear next hCycle P.pt center angle half hPos hSum hTriangles
    hAngles hab hac hbc (by
      intro v hv
      obtain ⟨d, hd⟩ := hSupport v hv
      exact ⟨d, hd.interior_lt (hNext v) hInterior, hd _ (hPrev v), hd _ (hNext v)⟩)
  exact ⟨u, hEar⟩

end
end ConvexLean.AreaPointLocation
