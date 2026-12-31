import ConvexLean.AreaFanSupports
import Mathlib.Analysis.LocallyConvex.Separation

/-! A positively oriented cycle of rays cannot lie in a closed half-plane. -/
namespace ConvexLean.AreaPointLocation

theorem radial_cycle_not_in_halfspace {V : Type*} [Fintype V] [Nonempty V]
    (P : V → Point) (center d : Point) (next : Equiv.Perm V) (hD : d ≠ 0)
    (hTurns : ∀ u, 0 < orient center (P u) (P (next u))) :
    ∃ u, dot d (P u - center) < 0 := by
  by_contra! hHalf
  let x (u : V) := dot d (P u - center)
  let y (u : V) := dot (-d.2, d.1) (P u - center)
  have hxHalf (u : V) : 0 ≤ x u := hHalf u
  have hSquare : 0 < d.1 ^ 2 + d.2 ^ 2 := by
    by_cases hx : d.1 = 0
    · have hy : d.2 ≠ 0 := fun hy => hD (Prod.ext hx hy)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
  have hDet (u v : V) : x u * y v - y u * x v = (d.1 ^ 2 + d.2 ^ 2) * orient center (P u) (P v) := by
    unfold x y dot orient
    simp only [Prod.fst_sub, Prod.snd_sub]
    ring
  have hPos (u : V) : 0 < x u := by
    apply lt_of_le_of_ne (hxHalf u)
    intro hZero
    have hAfter : 0 < x u * y (next u) - y u * x (next u) := by
      rw [hDet]
      exact mul_pos hSquare (hTurns u)
    have hBefore : 0 < x (next.symm u) * y u - y (next.symm u) * x u := by
      rw [hDet]
      exact mul_pos hSquare (by simpa only [next.apply_symm_apply] using hTurns (next.symm u))
    simp only [← hZero, zero_mul, sub_zero, mul_zero, zero_sub] at hBefore hAfter
    have hy : 0 ≤ y u := by
      by_contra! hNeg
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (hxHalf (next.symm u)) hNeg.le)) hBefore
    exact (not_lt_of_ge (neg_nonpos.mpr (mul_nonneg hy (hxHalf (next u))))) hAfter
  let slope (u : V) := y u / x u
  obtain ⟨u, _, hMax⟩ := (Finset.univ : Finset V).exists_max_image slope Finset.univ_nonempty
  have hLT : slope u < slope (next u) := by
    apply (div_lt_div_iff₀ (hPos u) (hPos (next u))).mpr
    apply sub_pos.mp
    rw [mul_comm (y (next u)) (x u), hDet]
    exact mul_pos hSquare (hTurns u)
  exact hLT.not_ge (hMax _ (Finset.mem_univ _))

theorem radial_cycle_center_interior {V : Type*} [Fintype V] [Nonempty V]
    (P : V → Point) (center : Point) (next : Equiv.Perm V)
    (hTurns : ∀ u, 0 < orient center (P u) (P (next u)))
    (hHull : (interior (convexHull ℝ (Set.range P))).Nonempty) : center ∈ interior (convexHull ℝ (Set.range P)) := by
  by_contra hOutside
  obtain ⟨f, hNonzero, hLower⟩ := geometric_hahn_banach_of_nonempty_interior_point
    (convex_convexHull ℝ (Set.range P)) hOutside hHull
  let d : Point := (-(f (1, 0)), -(f (0, 1)))
  have hDot (z : Point) : dot d z = -f z := by
    have hBasis : z = z.1 • ((1, 0) : Point) + z.2 • ((0, 1) : Point) := by
      ext <;> simp
    conv_rhs => rw [hBasis]
    simp only [map_add, map_smul, smul_eq_mul, d, dot]
    ring
  have hD : d ≠ 0 := by
    intro he
    apply hNonzero
    apply ContinuousLinearMap.ext
    intro z
    have hz := hDot z
    rw [he] at hz
    simpa [dot] using hz.symm
  obtain ⟨u, hu⟩ := radial_cycle_not_in_halfspace P center d next hD hTurns
  rw [hDot, map_sub] at hu
  have hLe := hLower (P u) (subset_convexHull ℝ _ (Set.mem_range_self u))
  linarith

theorem radial_cycle_spans_plane {n : ℕ} (P : Input n) (center : Point) (next : Equiv.Perm (Fin n))
    (hTurn : ∀ i, 0 < orient center (P.pt i) (P.pt (next i))) (a b : Fin n) (hab : a ≠ b) :
    ∃ v, orient (P.pt a) (P.pt b) (P.pt v) ≠ 0 := by
  by_contra! hCollinear
  letI : Nonempty (Fin n) := ⟨a⟩
  let normal : Point := ((P.pt a).2 - (P.pt b).2, (P.pt b).1 - (P.pt a).1)
  have hNormal : normal ≠ 0 := by
    intro h
    have hY : (P.pt a).2 - (P.pt b).2 = 0 := congrArg Prod.fst h
    have hX : (P.pt b).1 - (P.pt a).1 = 0 := congrArg Prod.snd h
    exact hab (P.distinct (Prod.ext (sub_eq_zero.mp hX).symm (sub_eq_zero.mp hY)))
  have hConst (u : Fin n) : dot normal (P.pt u - center) = dot normal (P.pt a - center) := by
    apply sub_eq_zero.mp
    calc
      _ = orient (P.pt a) (P.pt b) (P.pt u) := by
        unfold dot normal orient
        simp only [Prod.fst_sub, Prod.snd_sub]
        ring
      _ = 0 := hCollinear u
  rcases le_total 0 (dot normal (P.pt a - center)) with h | h
  · obtain ⟨u, hu⟩ := radial_cycle_not_in_halfspace P.pt center normal next hNormal hTurn
    rw [hConst] at hu
    exact hu.not_ge h
  · obtain ⟨u, hu⟩ := radial_cycle_not_in_halfspace P.pt center (-normal) next (neg_ne_zero.mpr hNormal) hTurn
    have hDot : dot (-normal) (P.pt u - center) = -dot normal (P.pt u - center) := by
      change (-normal.1) * ((P.pt u).1 - center.1) + (-normal.2) * ((P.pt u).2 - center.2) =
        -(normal.1 * ((P.pt u).1 - center.1) + normal.2 * ((P.pt u).2 - center.2))
      ring
    rw [hDot, hConst] at hu
    exact hu.not_ge (neg_nonneg.mpr h)

theorem input_convexHull_interior_of_triangle {n : ℕ} (P : Input n) {a b c : Fin n}
    (hTurn : orient (P.pt a) (P.pt b) (P.pt c) ≠ 0) :
    (interior (convexHull ℝ (Set.range P.pt))).Nonempty := by
  have hMember (v : Fin n) : P.pt v ∈ convexHull ℝ (Set.range P.pt) :=
    subset_convexHull ℝ _ (Set.mem_range_self v)
  have extend {u v w : Fin n} (ht : 0 < orient (P.pt u) (P.pt v) (P.pt w)) :
      (interior (convexHull ℝ (Set.range P.pt))).Nonempty := by
    let triangle : Triangle := ⟨P.pt u, P.pt v, P.pt w, ht⟩
    have hSub : triangle.closed ⊆ convexHull ℝ (Set.range P.pt) := by
      apply convexHull_min _ (convex_convexHull _ _)
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact hMember u
      · exact hMember v
      · exact hMember w
    exact triangle.interior_nonempty.mono (interior_mono hSub)
  rcases lt_or_gt_of_ne hTurn with ht | ht
  · apply extend (u := b) (v := a) (w := c)
    rw [orient_swap]
    exact neg_pos.mpr ht
  · exact extend ht

theorem input_convexHull_interior_nonempty {n : ℕ} (P : Input n) (hGP : Projection.GeneralPosition P) (hn : 3 ≤ n) :
    (interior (convexHull ℝ (Set.range P.pt))).Nonempty := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  have hab : a ≠ b := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  have hac : a ≠ c := fun h => (by decide : (0 : ℕ) ≠ 2) (congrArg Fin.val h)
  have hbc : b ≠ c := fun h => (by decide : (1 : ℕ) ≠ 2) (congrArg Fin.val h)
  exact input_convexHull_interior_of_triangle P (hGP a b c hab hac hbc)

theorem radial_input_center_interior {n : ℕ} (P : Input n) (hGP : Projection.GeneralPosition P) (hn : 3 ≤ n)
    (center : Point) (next : Equiv.Perm (Fin n)) (hTurns : ∀ u, 0 < orient center (P.pt u) (P.pt (next u))) :
    center ∈ interior (convexHull ℝ (Set.range P.pt)) := by
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact radial_cycle_center_interior P.pt center next hTurns (input_convexHull_interior_nonempty P hGP hn)

theorem radial_input_center_interior_of_cycle {n : ℕ} (P : Input n) (hn : 2 ≤ n)
    (center : Point) (next : Equiv.Perm (Fin n)) (hTurns : ∀ u, 0 < orient center (P.pt u) (P.pt (next u))) :
    center ∈ interior (convexHull ℝ (Set.range P.pt)) := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  letI : Nonempty (Fin n) := ⟨a⟩
  have hab : a ≠ b := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  obtain ⟨c, hc⟩ := radial_cycle_spans_plane P center next hTurns a b hab
  exact radial_cycle_center_interior P.pt center next hTurns (input_convexHull_interior_of_triangle P hc)

end ConvexLean.AreaPointLocation
