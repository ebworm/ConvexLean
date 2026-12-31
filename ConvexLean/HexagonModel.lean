import ConvexLean.HexagonFeasible
import ConvexLean.Boundary
import Mathlib.Data.Fintype.Prod

/-! The six-group construction after shearing and perturbing to general position. -/

namespace ConvexLean.HexagonCoordinates

open scoped List

noncomputable section

def siteEquiv (K : ℕ) : (Fin 6 × Fin K) ≃ Fin (6 * K) := Fintype.equivFinOfCardEq (by simp)

def radialInput {K : ℕ} (δ : ℝ) (hs : Stable K δ) (hd : 0 < δ) : Input (6 * K) :=
  ⟨fun z => let x := (siteEquiv K).symm z; vertex δ x.1 x.2,
    (hs.raw_injective hd).comp (siteEquiv K).symm.injective⟩

theorem radialInput_site {K : ℕ} {δ : ℝ} (hs : Stable K δ) (hd : 0 < δ) (x : Fin 6 × Fin K) :
    (radialInput δ hs hd).pt (siteEquiv K x) = vertex δ x.1 x.2 := by
  simp [radialInput]

structure Model (K : ℕ) (δ : ℝ) (P : Input (6 * K)) : Prop where
  distinct_x : Function.Injective fun v => (P.pt v).1
  generalPosition : Projection.GeneralPosition P
  preserves_turn : ∀ x y z : Fin 6 × Fin K,
    0 < orient (vertex δ x.1 x.2) (vertex δ y.1 y.2) (vertex δ z.1 z.2) →
    0 < orient (P.pt (siteEquiv K x)) (P.pt (siteEquiv K y)) (P.pt (siteEquiv K z))
  leftmost_group : ∀ (g : Fin 6), g ≠ 2 → ∀ i j : Fin K,
    (P.pt (siteEquiv K (2, i))).1 < (P.pt (siteEquiv K (g, j))).1

theorem exists_model (K : ℕ) : ∃ δ > 0, Stable K δ ∧ ∃ P, Model K δ P := by
  obtain ⟨δ, hd, hs⟩ := exists_stable K
  let R := radialInput δ hs hd
  let S := sheared R
  have hx : Function.Injective fun v => (S.pt v).1 := sheared_x_injective R
  obtain ⟨ε, he, hOrder⟩ := CrossingBound.exists_preserving_perturbation S hx
  let P := CrossingBound.perturb S hx ε
  refine ⟨δ, hd, hs, P, hx, CrossingBound.perturb_generalPosition S hx he hOrder, ?_, ?_⟩
  · intro x y z ht
    have hR : 0 < orient (R.pt (siteEquiv K x)) (R.pt (siteEquiv K y)) (R.pt (siteEquiv K z)) := by
      simpa only [R, radialInput_site] using ht
    have hS : 0 < orient (S.pt (siteEquiv K x)) (S.pt (siteEquiv K y)) (S.pt (siteEquiv K z)) := by
      simpa only [S, sheared, orient_shear] using hR
    have hab : siteEquiv K x ≠ siteEquiv K y := by
      intro heq
      rw [heq] at hS
      simp [orient] at hS
    have hac : siteEquiv K x ≠ siteEquiv K z := by
      intro heq
      rw [heq] at hS
      simp [orient] at hS
    exact CrossingBound.perturb_preserves_left_turn S hx hOrder hab hac hS
  · intro g hg i j
    apply sheared_x_lt R
    simpa only [R, radialInput_site] using hs.leftmost g hg i j

def sites {K : ℕ} (indices : Fin 6 → Fin K) : Fin 6 → Fin (6 * K) :=
  fun j => siteEquiv K (canonicalGroup j, indices (canonicalGroup j))

def canonicalList {K : ℕ} (indices : Fin 6 → Fin K) : List (Fin (6 * K)) :=
  (List.finRange 6).map (sites indices)

theorem canonicalList_length {K : ℕ} (indices : Fin 6 → Fin K) : (canonicalList indices).length = 6 := by
  simp [canonicalList]

theorem site_mem_canonicalList {K : ℕ} (indices : Fin 6 → Fin K) (g : Fin 6) :
    siteEquiv K (g, indices g) ∈ canonicalList indices := by
  unfold canonicalList
  apply List.mem_map.mpr
  have hr : Function.Surjective canonicalGroup := by unfold Function.Surjective; decide
  obtain ⟨p, hp⟩ := hr g
  exact ⟨p, List.mem_finRange p, by simp [sites, hp]⟩

theorem Model.canonical_ccw {K : ℕ} {δ : ℝ} {P : Input (6 * K)} (M : Model K δ P)
    (hs : Stable K δ) (hd : 0 < δ) {indices : Fin 6 → Fin K} (hFit : fits indices) : CCW P (canonicalList indices) := by
  intro a b c hSub
  obtain ⟨xs, hxs, hxe⟩ := List.sublist_map_iff.mp hSub
  obtain ⟨u, ys, rfl, rfl, hy⟩ := List.map_eq_cons_iff.mp hxe.symm
  obtain ⟨v, zs, rfl, rfl, hz⟩ := List.map_eq_cons_iff.mp hy
  obtain ⟨w, rfl, rfl⟩ := List.map_eq_singleton_iff.mp hz
  have hOrd := (List.pairwise_lt_finRange 6).sublist hxs
  have huv := (List.pairwise_cons.mp hOrd).1 v (by simp)
  have hvw := (List.pairwise_cons.mp (List.pairwise_cons.mp hOrd).2).1 w (by simp)
  exact M.preserves_turn _ _ _ (hs.canonical_turns hd hFit u v w huv hvw)

theorem Model.good_convex {K : ℕ} {δ : ℝ} {P : Input (6 * K)} (M : Model K δ P)
    (hs : Stable K δ) (hd : 0 < δ) {indices : Fin 6 → Fin K} (hFit : fits indices) :
    InConvexPosition (pts P (canonicalList indices).toFinset) :=
  position_of_ccw (M.canonical_ccw hs hd hFit) (by rw [canonicalList_length]; decide)

theorem Model.failed_not_convex {K : ℕ} {δ : ℝ} {P : Input (6 * K)} (M : Model K δ P)
    (hs : Stable K δ) (hd : 0 < δ) {indices : Fin 6 → Fin K} (hFail : ¬ fits indices) :
    ¬ InConvexPosition (pts P (canonicalList indices).toFinset) := by
  classical
  obtain ⟨s, hBad⟩ := not_forall.mp hFail
  let a : Fin 6 × Fin K := (corner s, indices (corner s))
  let b : Fin 6 × Fin K := (nextCorner s, indices (nextCorner s))
  let c : Fin 6 × Fin K := (thirdCorner s, indices (thirdCorner s))
  let z : Fin 6 × Fin K := (midpointGroup s, indices (midpointGroup s))
  let pt (x : Fin 6 × Fin K) := P.pt (siteEquiv K x)
  have hTri : 0 < orient (pt a) (pt b) (pt c) := M.preserves_turn a b c (hs.corner_turn s a.2 b.2 c.2)
  have hNeg := (hs.side_sign hd s a.2 b.2 z.2).2.mpr (Nat.lt_of_not_ge hBad)
  rw [orient_swap_last] at hNeg
  have hLeft : 0 < orient (pt a) (pt b) (pt z) := M.preserves_turn a b z (by linarith only [hNeg])
  have hSides := hs.other_sides s a.2 b.2 c.2 z.2
  have hIn : pt z ∈ Projection.triangle (pt a) (pt b) (pt c) :=
    (Projection.mem_triangle_iff hTri).mpr ⟨hLeft.le, (M.preserves_turn b c z hSides.1).le,
      (M.preserves_turn c a z hSides.2).le⟩
  let S := pts P (canonicalList indices).toFinset
  have hMem (g : Fin 6) : pt (g, indices g) ∈ S :=
    ⟨siteEquiv K (g, indices g), List.mem_toFinset.mpr (site_mem_canonicalList indices g), rfl⟩
  have hDistinct (x y : Fin 6 × Fin K) (h : x.1 ≠ y.1) : pt x ≠ pt y := by
    intro he
    exact h (congrArg Prod.fst ((siteEquiv K).injective (P.distinct he)))
  have ha : pt a ∈ S \ {pt z} := by
    refine ⟨hMem (corner s), hDistinct a z ?_⟩
    intro he
    have hh := congrArg Fin.val he
    change s.val = s.val + 3 at hh
    omega
  have hb : pt b ∈ S \ {pt z} := by
    refine ⟨hMem (nextCorner s), hDistinct b z ?_⟩
    intro he
    have hh := congrArg Fin.val he
    change (s.val + 1) % 3 = s.val + 3 at hh
    omega
  have hc : pt c ∈ S \ {pt z} := by
    refine ⟨hMem (thirdCorner s), hDistinct c z ?_⟩
    intro he
    have hh := congrArg Fin.val he
    change (s.val + 2) % 3 = s.val + 3 at hh
    omega
  have hSubset : ({pt a, pt b, pt c} : Set Point) ⊆ S \ {pt z} := by
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  intro hPosition
  have hExcluded := (position_iff S).mp hPosition (pt z) (hMem (midpointGroup s))
  exact hExcluded (convexHull_mono hSubset hIn)

theorem Model.convex_iff {K : ℕ} {δ : ℝ} {P : Input (6 * K)} (M : Model K δ P)
    (hs : Stable K δ) (hd : 0 < δ) (indices : Fin 6 → Fin K) :
    InConvexPosition (pts P (canonicalList indices).toFinset) ↔ fits indices := by
  constructor
  · intro hp
    by_contra hBad
    exact M.failed_not_convex hs hd hBad hp
  · exact M.good_convex hs hd

end
end ConvexLean.HexagonCoordinates
