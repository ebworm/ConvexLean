import ConvexLean.AreaFanTriangle

/-! Positive separated triangles around one vertex have a common boundary orbit. -/
namespace ConvexLean.AreaPointLocation

open Projection (triangle mem_interior_triangle_iff)
open Function
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V]

private def orbit (next : V → V) (u : V) : Finset V :=
  (Finset.univ : Finset V).filter fun v => ∃ k : ℕ, (next^[k]) u = v

private theorem orbit_mem (next : V → V) (u v : V) : v ∈ orbit next u ↔ ∃ k : ℕ, (next^[k]) u = v := by
  classical
  simp [orbit]

private theorem orbit_step (next : V → V) (u : V) {v : V} (hv : v ∈ orbit next u) : next v ∈ orbit next u := by
  obtain ⟨k, rfl⟩ := (orbit_mem next u v).mp hv
  exact (orbit_mem next _ _).mpr ⟨k + 1, by rw [Function.iterate_succ_apply']⟩

private def rayHeight (center : Point) (slope : ℝ) (q : Point) : ℝ :=
  q.2 - center.2 - slope * (q.1 - center.1)

private theorem ray_determinant (center : Point) (slope : ℝ) (a b : Point) :
    (a.1 - center.1) * rayHeight center slope b - (b.1 - center.1) * rayHeight center slope a = orient center a b := by
  unfold rayHeight orient
  ring

private theorem orbit_has_both_sides (P : V → Point) (p : Point) (slope : ℝ) (next : V → V)
    (turn : ∀ v, 0 < orient p (P v) (P (next v))) (hne : ∀ v, rayHeight p slope (P v) ≠ 0) (u : V) :
    (∃ v ∈ orbit next u, 0 < rayHeight p slope (P v)) ∧ (∃ v ∈ orbit next u, rayHeight p slope (P v) < 0) := by
  let x (v : V) := (P v).1 - p.1
  let h (v : V) := rayHeight p slope (P v)
  have hNonempty : (orbit next u).Nonempty := ⟨u, (orbit_mem next u u).mpr ⟨0, rfl⟩⟩
  have hDet (v : V) : 0 < x v * h (next v) - x (next v) * h v := by
    simpa only [x, h, ray_determinant] using turn v
  constructor
  · by_contra! hLower
    have hNeg (v : V) (hv : v ∈ orbit next u) : 0 < -h v :=
      neg_pos.mpr (lt_of_le_of_ne (hLower v hv) (hne v))
    obtain ⟨v, hv, hMax⟩ := (orbit next u).exists_max_image (fun v => x v / (-h v)) hNonempty
    have hNext := orbit_step next u hv
    have he : x v / (-h v) < x (next v) / (-h (next v)) := by
      apply (div_lt_div_iff₀ (hNeg v hv) (hNeg (next v) hNext)).mpr
      rw [mul_neg, mul_neg, neg_lt_neg_iff]
      exact sub_pos.mp (hDet v)
    exact he.not_ge (hMax (next v) hNext)
  · by_contra! hUpper
    have hPos (v : V) (hv : v ∈ orbit next u) : 0 < h v :=
      lt_of_le_of_ne (hUpper v hv) (hne v).symm
    obtain ⟨v, hv, hMin⟩ := (orbit next u).exists_min_image (fun v => x v / h v) hNonempty
    have hNext := orbit_step next u hv
    have he : x (next v) / h (next v) < x v / h v :=
      (div_lt_div_iff₀ (hPos (next v) hNext) (hPos v hv)).mpr (sub_pos.mp (hDet v))
    exact he.not_ge (hMin (next v) hNext)

private theorem orbit_crosses_ray (P : V → Point) (p : Point) (slope : ℝ) (next : V → V)
    (turn : ∀ v, 0 < orient p (P v) (P (next v))) (hne : ∀ v, rayHeight p slope (P v) ≠ 0) (u : V) :
    ∃ v ∈ orbit next u, rayHeight p slope (P v) < 0 ∧ 0 < rayHeight p slope (P (next v)) := by
  let h (v : V) := rayHeight p slope (P v)
  obtain ⟨low, hLow, hl⟩ := (orbit_has_both_sides P p slope next turn hne u).2
  obtain ⟨j, hFirst⟩ := (orbit_mem next u low).mp hLow
  obtain ⟨high, hHigh, hh⟩ := (orbit_has_both_sides P p slope next turn hne low).1
  obtain ⟨k, hk⟩ := (orbit_mem next low high).mp hHigh
  have hExists : ∃ k : ℕ, 0 < h ((next^[k]) low) := ⟨k, hk.symm ▸ hh⟩
  have hFound := Nat.find_spec hExists
  cases hIndex : Nat.find hExists with
  | zero =>
    rw [hIndex] at hFound
    exact (lt_asymm hl hFound).elim
  | succ index =>
    let v := (next^[index]) low
    have hNotHigh := Nat.find_min hExists (show index < Nat.find hExists by rw [hIndex]; omega)
    have hv : h v < 0 := lt_of_le_of_ne (le_of_not_gt hNotHigh) (hne v)
    have hNext : 0 < h (next v) := by
      rwa [hIndex, Function.iterate_succ_apply'] at hFound
    have hReach : v ∈ orbit next u := (orbit_mem next u v).mpr ⟨index + j, by rw [Function.iterate_add_apply, hFirst]⟩
    exact ⟨v, hReach, hv, hNext⟩

private theorem inward_on_ray {p a b : Point} {slope : ℝ} (hTurn : 0 < orient p a b)
    (hA : rayHeight p slope a < 0) (hB : 0 < rayHeight p slope b) :
    ∃ U : Set ℝ, IsOpen U ∧ (0 : ℝ) ∈ U ∧
      ∀ t ∈ U, 0 < t → p + t • ((1, slope) : Point) ∈ interior (triangle p a b) := by
  let along (t : ℝ) := p + t • ((1, slope) : Point)
  have hCont : Continuous (fun t => orient a b (along t)) := by unfold orient along; fun_prop
  let U := {t : ℝ | 0 < orient a b (along t)}
  have hOpen : IsOpen U := isOpen_lt continuous_const hCont
  have hZero : (0 : ℝ) ∈ U := by
    change 0 < orient a b (along 0)
    simpa only [along, zero_smul, add_zero, ← orient_cycle p a b] using hTurn
  refine ⟨U, hOpen, hZero, fun t ht hp => (mem_interior_triangle_iff hTurn).mpr ⟨?_, ht, ?_⟩⟩
  · have hOrient : orient p a (along t) = t * (-rayHeight p slope a) := by
      unfold orient along rayHeight
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    change 0 < orient p a (along t)
    rw [hOrient]
    exact mul_pos hp (neg_pos.mpr hA)
  · have hOrient : orient b p (along t) = t * rayHeight p slope b := by
      unfold orient along rayHeight
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    change 0 < orient b p (along t)
    rw [hOrient]
    exact mul_pos hp hB

theorem cavity_successors_reach_shared_side [Nonempty V] (P : V → Point) (p : Point) (slope : ℝ) (next : V → V)
    (hTurn : ∀ v, 0 < orient p (P v) (P (next v)))
    (hne : ∀ v, (P v).2 - p.2 ≠ slope * ((P v).1 - p.1))
    (hSep : ∀ u v, u ≠ v → Disjoint (interior (triangle p (P u) (P (next u))))
      (interior (triangle p (P v) (P (next v))))) :
    ∃ cut : V, ∀ u : V, ∃ k : ℕ, (next^[k]) u = cut := by
  have hHeight (v : V) : rayHeight p slope (P v) ≠ 0 := sub_ne_zero.mpr (hne v)
  obtain ⟨u⟩ := ‹Nonempty V›
  obtain ⟨cut, _, hc, hcNext⟩ := orbit_crosses_ray P p slope next hTurn hHeight u
  refine ⟨cut, fun v => ?_⟩
  obtain ⟨other, hReach, ho, hoNext⟩ := orbit_crosses_ray P p slope next hTurn hHeight v
  have he : other = cut := by
    by_contra hDifferent
    obtain ⟨U, hU, h0U, hInsideU⟩ := inward_on_ray (hTurn other) ho hoNext
    obtain ⟨W, hW, h0W, hInsideW⟩ := inward_on_ray (hTurn cut) hc hcNext
    have hLim : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by
      rw [closure_Ioi]
      exact Set.mem_Ici.mpr (le_rfl : (0 : ℝ) ≤ 0)
    obtain ⟨t, ht, hp⟩ := mem_closure_iff_nhds.mp hLim _ ((hU.inter hW).mem_nhds ⟨h0U, h0W⟩)
    exact Set.disjoint_left.mp (hSep other cut hDifferent) (hInsideU t ht.1 hp) (hInsideW t ht.2 hp)
  exact he ▸ (orbit_mem next v other).mp hReach

theorem cavity_successors_one_cycle [Nonempty V] (P : V → Point) (p : Point) (next : Equiv.Perm V)
    (hTurn : ∀ v, 0 < orient p (P v) (P (next v)))
    (hSep : ∀ u v, u ≠ v → Disjoint (interior (triangle p (P u) (P (next u))))
      (interior (triangle p (P v) (P (next v))))) :
    ∃ start : V, ∀ u : V, ∃ k : ℕ, (next^[k]) u = start := by
  classical
  let excluded := (Finset.univ : Finset V).image (fun v => ((P v).2 - p.2) / ((P v).1 - p.1))
  obtain ⟨s, _, hs⟩ := (Set.Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).exists_notMem_finset excluded
  apply cavity_successors_reach_shared_side P p s next hTurn _ hSep
  intro v he
  have hx : (P v).1 - p.1 ≠ 0 := by
    intro hx
    rw [hx, mul_zero] at he
    have hp : P v = p := Prod.ext (sub_eq_zero.mp hx) (sub_eq_zero.mp he)
    have hPos := hTurn v
    rw [hp] at hPos
    simp [orient] at hPos
  exact hs (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, (div_eq_iff hx).mpr he⟩)

end
end ConvexLean.AreaPointLocation
