import ConvexLean.EmptySparseApplications
import ConvexLean.ExposedSubsets

/-! In convex position every subset is empty. A three-point core with
arbitrary remaining vertices then gives the linear worst-case bit length
of the exact empty-polygon count in Section 9.1. -/

noncomputable section
namespace ConvexLean.EmptyCountBitWidth

open Set
open EmptyDagSolve (actualPolygons mem_actualPolygons)
open Projection (GeneralPosition)

variable {n : ℕ}

private theorem extreme_outside_interior {S : Set Point} {x : Point}
    (hExtreme : x ∈ S.extremePoints ℝ) : x ∉ interior S := by
  intro hInterior
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hInterior)
  let lo : Point := (x.1 - r/2, x.2)
  let hi : Point := (x.1 + r/2, x.2)
  have hlo : lo ∈ S := hBall (by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, dist_self, max_lt_iff]
    constructor
    · change |x.1 - r/2 - x.1| < r
      rw [abs_lt]
      constructor <;> linarith
    · exact hr)
  have hhi : hi ∈ S := hBall (by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, dist_self, max_lt_iff]
    constructor
    · change |x.1 + r/2 - x.1| < r
      rw [abs_lt]
      constructor <;> linarith
    · exact hr)
  have hMiddle : x ∈ openSegment ℝ lo hi := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    apply Prod.ext
    · change (1/2 : ℝ)*(x.1-r/2) + (1/2 : ℝ)*(x.1+r/2) = x.1
      ring
    · change (1/2 : ℝ)*x.2 + (1/2 : ℝ)*x.2 = x.2
      ring
  have hEq := hExtreme.2 hlo hhi hMiddle
  have hFirst := congrArg Prod.fst hEq
  change x.1 - r/2 = x.1 at hFirst
  linarith

theorem subsets_empty (P : Input n) (hPosition : InConvexPosition (pts P Finset.univ))
    (s : Finset (Fin n)) : InEmptyConvexPosition P s := by
  have hSubset : pts P s ⊆ pts P Finset.univ := by
    rintro z ⟨i, hi, rfl⟩
    exact ⟨i, Finset.mem_univ i, rfl⟩
  constructor
  · apply (position_iff _).mpr
    intro x hx hHull
    have hSmall : pts P s \ {x} ⊆ pts P Finset.univ \ {x} :=
      fun y hy => ⟨hSubset hy.1, hy.2⟩
    exact (position_iff _).mp hPosition x (hSubset hx) (convexHull_mono hSmall hHull)
  · intro z hz
    have hFinite : (pts P Finset.univ).Finite := (Finset.finite_toSet _).image P.pt
    have hX : P.pt z ∈ (convexHull ℝ (pts P Finset.univ)).extremePoints ℝ := by
      rw [(position_iff_extreme _ hFinite).mp hPosition]
      exact ⟨z, Finset.mem_univ z, rfl⟩
    exact extreme_outside_interior hX (interior_mono (convexHull_mono hSubset) hz)

theorem actualPolygons_convexPosition (P : Input n)
    (hPosition : InConvexPosition (pts P Finset.univ)) (s : Finset (Fin n)) :
    s ∈ actualPolygons P ↔ 3 ≤ s.card := by
  rw [mem_actualPolygons]
  exact ⟨And.left, fun h => ⟨h, subsets_empty P hPosition s⟩⟩

theorem exact_count (P : Input n) (hGP : GeneralPosition P)
    (hPosition : InConvexPosition (pts P Finset.univ)) :
    (EmptySparseMeasured.count P hGP).out = ∑ k ∈ Finset.Icc 3 n, n.choose k := by
  classical
  let layer (k : ℕ) := (Finset.univ : Finset (Fin n)).powersetCard k
  have hPartition : actualPolygons P = (Finset.Icc 3 n).biUnion layer := by
    ext s
    rw [actualPolygons_convexPosition P hPosition, Finset.mem_biUnion]
    constructor
    · intro hs
      exact ⟨s.card, Finset.mem_Icc.mpr ⟨hs, by simpa using s.card_le_univ⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
    · rintro ⟨k, hk, hs⟩
      rw [(Finset.mem_powersetCard.mp hs).2]
      exact (Finset.mem_Icc.mp hk).1
  have hDisjoint : ((Finset.Icc 3 n : Finset ℕ) : Set ℕ).PairwiseDisjoint layer := by
    intro a ha b hb hab
    refine Finset.disjoint_left.mpr fun s hA hB => hab ?_
    exact (Finset.mem_powersetCard.mp hA).2.symm.trans (Finset.mem_powersetCard.mp hB).2
  rw [EmptySparseMeasured.count_correct, hPartition, Finset.card_biUnion hDisjoint]
  simp [layer, Finset.card_powersetCard]

theorem count_lower (P : Input n) (hGP : GeneralPosition P)
    (hPosition : InConvexPosition (pts P Finset.univ)) (hn : 3 ≤ n) :
    2^(n-3) ≤ (EmptySparseMeasured.count P hGP).out := by
  classical
  let tail : Fin (n - 3) ↪ Fin n :=
    ⟨fun i => ⟨i.val + 3, by have hi := i.isLt; omega⟩,
      fun i j he => Fin.ext (by have h := congrArg Fin.val he; change i.val + 3 = j.val + 3 at h; omega)⟩
  let first : Fin 3 ↪ Fin n :=
    ⟨fun i => ⟨i.val, i.isLt.trans_le hn⟩, fun i j h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)⟩
  let core := (Finset.univ : Finset (Fin 3)).map first
  let extend (s : Finset (Fin (n-3))) := core ∪ s.map tail
  have hInto (s : Finset (Fin (n-3))) :
      extend s ∈ actualPolygons P := by
    apply (actualPolygons_convexPosition P hPosition _).mpr
    have hCore : core.card = 3 := by simp [core]
    exact hCore.symm ▸ Finset.card_le_card (Finset.subset_union_left : core ⊆ extend s)
  have hFree (i : Fin (n-3)) : tail i ∉ core := by
    intro hi
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hi
    have hEq := congrArg Fin.val ha
    change a.val = i.val + 3 at hEq
    have := a.isLt
    omega
  have hRecover (s : Finset (Fin (n-3))) (i : Fin (n-3)) : tail i ∈ extend s ↔ i ∈ s := by
    rw [Finset.mem_union]
    exact ⟨fun h => h.elim (fun he => (hFree i he).elim) (fun he =>
      let ⟨j, hj, hEq⟩ := Finset.mem_map.mp he
      tail.injective hEq ▸ hj), fun hi => Or.inr (Finset.mem_map.mpr ⟨i, hi, rfl⟩)⟩
  have hInjective : Function.Injective extend := by
    intro s t hEq
    ext i
    rw [← hRecover s i, ← hRecover t i, hEq]
  have hCard := Finset.card_le_card_of_injOn extend
    (fun s (_ : s ∈ (Finset.univ : Finset (Fin (n-3))).powerset) => hInto s) hInjective.injOn
  rw [EmptySparseMeasured.count_correct]
  simpa using hCard

/-- For n at least three the count is positive and its binary length is
between n-2 and n+1. The unit-rate counting bounds count arithmetic
operations on these possibly long integers. -/
theorem binaryLength_bounds (P : Input n) (hGP : GeneralPosition P)
    (hPosition : InConvexPosition (pts P Finset.univ)) (hn : 3 ≤ n) :
    let value := (EmptySparseMeasured.count P hGP).out
    0 < value ∧ n-2 ≤ value.log2 + 1 ∧ value.log2 + 1 ≤ n+1 := by
  let value := (EmptySparseMeasured.count P hGP).out
  have hLower : 2^(n-3) ≤ value := count_lower P hGP hPosition hn
  have hPositive : 0 < value := (Nat.two_pow_pos _).trans_le hLower
  have hUpper : value ≤ 2^n := EmptySparseMeasured.count_le_pow P hGP
  have hl := (Nat.le_log2 hPositive.ne').mpr hLower
  have hu := (Nat.le_log2 (Nat.two_pow_pos n).ne').mpr ((Nat.log2_self_le hPositive.ne').trans hUpper)
  rw [Nat.log2_two_pow] at hu
  change n-3 ≤ value.log2 at hl
  change value.log2 ≤ n at hu
  change 0 < value ∧ n-2 ≤ value.log2 + 1 ∧ value.log2 + 1 ≤ n+1
  exact ⟨hPositive, by omega, by omega⟩

/-- Integer samples of the parabola furnish such configurations for all sizes. -/
def parabola (n : ℕ) : Input n where
  pt i := ((i.val : ℝ), (i.val : ℝ)^2)
  distinct := by
    intro i j h
    apply Fin.ext
    have hX := congrArg Prod.fst h
    change (i.val : ℝ) = (j.val : ℝ) at hX
    exact_mod_cast hX

theorem parabola_generalPosition (n : ℕ) : GeneralPosition (parabola n) := by
  intro a b c hab hac hbc
  let x : ℝ := a.val
  let y : ℝ := b.val
  let z : ℝ := c.val
  have hxy : y-x ≠ 0 := sub_ne_zero.mpr (fun he => hab (Fin.ext (by
    exact_mod_cast (show (a.val : ℝ) = (b.val : ℝ) from he.symm))))
  have hxz : z-x ≠ 0 := sub_ne_zero.mpr (fun he => hac (Fin.ext (by
    exact_mod_cast (show (a.val : ℝ) = (c.val : ℝ) from he.symm))))
  have hyz : z-y ≠ 0 := sub_ne_zero.mpr (fun he => hbc (Fin.ext (by
    exact_mod_cast (show (b.val : ℝ) = (c.val : ℝ) from he.symm))))
  change orient (x, x^2) (y, y^2) (z, z^2) ≠ 0
  rw [show orient (x, x^2) (y, y^2) (z, z^2) = (y-x)*(z-x)*(z-y) by unfold orient; ring]
  exact mul_ne_zero (mul_ne_zero hxy hxz) hyz

theorem parabola_convexPosition (n : ℕ) : InConvexPosition (pts (parabola n) Finset.univ) := by
  apply ExposedSubsets.position_of_exposed
  intro p hp
  let x : ℝ := p.val
  refine ⟨(2*x, -1), ?_⟩
  intro q hq hNe
  let y : ℝ := q.val
  have hNeR : y-x ≠ 0 := sub_ne_zero.mpr (fun he => hNe (Fin.ext (by
    exact_mod_cast (show (q.val : ℝ) = (p.val : ℝ) from he))))
  have hSquare := sq_pos_of_ne_zero hNeR
  change 2*x*y + (-1)*y^2 < 2*x*x + (-1)*x^2
  nlinarith only [hSquare]

theorem exists_linear_bit_count (n : ℕ) (hn : 3 ≤ n) :
    ∃ (P : Input n) (hGP : GeneralPosition P),
      InConvexPosition (pts P Finset.univ) ∧
        let value := (EmptySparseMeasured.count P hGP).out
        0 < value ∧ n-2 ≤ value.log2 + 1 ∧ value.log2 + 1 ≤ n+1 :=
  ⟨parabola n, parabola_generalPosition n, parabola_convexPosition n,
    binaryLength_bounds _ _ (parabola_convexPosition n) hn⟩

end ConvexLean.EmptyCountBitWidth
