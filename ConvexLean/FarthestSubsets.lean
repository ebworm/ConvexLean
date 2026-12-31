import ConvexLean.ExposedSubsets

/-! Strictly farthest sites and largest convex subsets. -/
namespace ConvexLean.ExposedSubsets

open scoped Topology

noncomputable section

variable {n : ℕ} {P : Input n}

def squareNorm (x : Point) : ℝ := x.1 ^ 2 + x.2 ^ 2
def squareDistance (z x : Point) : ℝ := squareNorm (z - x)

def StrictFarthest (P : Input n) (S : Finset (Fin n)) (p : Fin n) (z : Point) : Prop :=
  ∀ q ∈ S, q ≠ p → squareDistance z (P.pt q) < squareDistance z (P.pt p)

def AllFarthest (P : Input n) (S : Finset (Fin n)) : Prop := ∀ p ∈ S, ∃ z, StrictFarthest P S p z

private theorem convex_squareDistance_lt (z : Point) (d : ℝ) : Convex ℝ {q | squareDistance z q < d} := by
  intro a ha b hb r s hr hs hSum
  change squareDistance z a < d at ha
  change squareDistance z b < d at hb
  change squareDistance z (r • a + s • b) < d
  have hEval : squareDistance z (r • a + s • b) =
      r * squareDistance z a + s * squareDistance z b - r * s * squareDistance a b := by
    unfold squareDistance squareNorm
    change (z.1 - (r * a.1 + s * b.1)) ^ 2 + (z.2 - (r * a.2 + s * b.2)) ^ 2 =
      r * ((z.1 - a.1) ^ 2 + (z.2 - a.2) ^ 2) + s * ((z.1 - b.1) ^ 2 + (z.2 - b.2) ^ 2) -
      r * s * ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2)
    rw [show s = 1 - r by linarith]
    ring
  have hNonneg : 0 ≤ r * s * squareDistance a b := mul_nonneg (mul_nonneg hr hs) (by unfold squareDistance squareNorm; positivity)
  rw [hEval]
  refine (sub_le_self _ hNonneg).trans_lt ?_
  rcases hr.eq_or_lt with he | hPos
  · have hsOne : s = 1 := by linarith
    simpa [← he, hsOne] using hb
  · calc
      _ < r * d + s * d := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ha hPos) (mul_le_mul_of_nonneg_left hb.le hs)
      _ = d := by rw [← add_mul, hSum, one_mul]

theorem position_of_farthest {S : Finset (Fin n)} (h : AllFarthest P S) : InConvexPosition (pts P S) := by
  apply (position_iff _).mpr
  rintro _ ⟨p, hp, rfl⟩ hIn
  obtain ⟨z, hz⟩ := h p hp
  let inside := {q | squareDistance z q < squareDistance z (P.pt p)}
  have hSub : pts P S \ {P.pt p} ⊆ inside := by
    rintro _ ⟨⟨q, hq, rfl⟩, hne⟩
    exact hz q hq (fun he => hne (by simp [he]))
  have hContr := convexHull_min hSub (convex_squareDistance_lt z _) hIn
  exact (lt_irrefl (squareDistance z (P.pt p))) hContr

theorem squareDistance_on_ray (u p q : Point) (t : ℝ) :
    squareDistance ((-t) • u) p - squareDistance ((-t) • u) q =
      2 * t * (score u p - score u q) + squareNorm p - squareNorm q := by
  unfold squareDistance squareNorm score
  change ((-t) * u.1 - p.1) ^ 2 + ((-t) * u.2 - p.2) ^ 2 -
    (((-t) * u.1 - q.1) ^ 2 + ((-t) * u.2 - q.2) ^ 2) = _
  ring

def root (u p q : Point) : ℝ := (squareNorm q - squareNorm p) / (2 * (score u p - score u q))

def farthestWitness (P : Input n) (vertices : List (Fin n)) (p : Fin n) (u : Point) : Point :=
  let t := (vertices.map fun q => root u (P.pt p) (P.pt q)).foldl max 0 + 1
  (-t) • u

private theorem fold_max_ge (xs : List ℝ) (base : ℝ) (x : ℝ) (hx : x ∈ xs) : x ≤ xs.foldl max base := by
  have hBase (ys : List ℝ) (b : ℝ) : b ≤ ys.foldl max b := by
    induction ys generalizing b with
    | nil => exact le_rfl
    | cons a as ih => exact (le_max_left b a).trans (ih (max b a))
  induction xs generalizing base with
  | nil => simp at hx
  | cons a as ih =>
    rcases List.mem_cons.mp hx with rfl | ht
    · exact (le_max_right base x).trans (hBase as (max base x))
    · exact ih (max base a) ht

theorem farthestWitness_correct (vs : List (Fin n)) (p : Fin n) (u : Point)
    (h : Exposes P vs.toFinset p u) : StrictFarthest P vs.toFinset p (farthestWitness P vs p u) := by
  intro q hq hNe
  have hPos := sub_pos.mpr (h q hq hNe)
  let xs := vs.map fun q => root u (P.pt p) (P.pt q)
  have hRoot : root u (P.pt p) (P.pt q) ≤ xs.foldl max 0 := fold_max_ge xs 0 _
    (List.mem_map.mpr ⟨q, List.mem_toFinset.mp hq, rfl⟩)
  have hStrict : root u (P.pt p) (P.pt q) < xs.foldl max 0 + 1 := by linarith
  have hTimes := (div_lt_iff₀ (mul_pos zero_lt_two hPos)).mp hStrict
  rw [← sub_pos]
  change 0 < squareDistance ((-(xs.foldl max 0 + 1)) • u) (P.pt p) -
    squareDistance ((-(xs.foldl max 0 + 1)) • u) (P.pt q)
  rw [squareDistance_on_ray]
  linarith [hTimes]

theorem farthest_of_exposed {vs : List (Fin n)} (h : AllExposed P vs.toFinset) : AllFarthest P vs.toFinset := by
  intro p hp
  obtain ⟨u, hu⟩ := h p hp
  exact ⟨farthestWitness P vs p u, farthestWitness_correct vs p u hu⟩

def farthestCell (P : Input n) (S : Finset (Fin n)) (p : Fin n) : Set Point :=
  {z | ∀ q ∈ S, squareDistance z (P.pt q) ≤ squareDistance z (P.pt p)}

theorem interior_farthestCell_iff {S : Finset (Fin n)} {p : Fin n} {z : Point} :
    z ∈ interior (farthestCell P S p) ↔ StrictFarthest P S p z := by
  constructor
  · intro hz q hq hNe
    have hBest : squareDistance z (P.pt q) ≤ squareDistance z (P.pt p) := interior_subset hz q hq
    rcases hBest.eq_or_lt with hTie | hStrict
    · exfalso
      let d := P.pt p - P.pt q
      have hNorm : 0 < squareNorm d := by
        have hNe' : P.pt p ≠ P.pt q := fun he => hNe (P.distinct he).symm
        by_cases hx : (P.pt p).1 = (P.pt q).1
        · have hy : (P.pt p).2 ≠ (P.pt q).2 := fun hy => hNe' (Prod.ext hx hy)
          change 0 < ((P.pt p).1 - (P.pt q).1) ^ 2 + ((P.pt p).2 - (P.pt q).2) ^ 2
          exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hy))
        · change 0 < ((P.pt p).1 - (P.pt q).1) ^ 2 + ((P.pt p).2 - (P.pt q).2) ^ 2
          exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hx)) (sq_nonneg _)
      obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
      let t := ε / (2 * (1 + ‖d‖))
      have ht : 0 < t := by dsimp [t]; positivity
      let y := z + t • d
      have hy : y ∈ Metric.ball z ε := by
        rw [Metric.mem_ball, dist_eq_norm, show y - z = t • d by dsimp [y]; abel, norm_smul, Real.norm_of_nonneg ht.le]
        dsimp only [t]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg d]
      have hyBest : squareDistance y (P.pt q) ≤ squareDistance y (P.pt p) := hBall hy q hq
      have hDelta : squareDistance y (P.pt p) - squareDistance y (P.pt q) = -(2 * t * squareNorm d) := by
        unfold squareDistance squareNorm at hTie ⊢
        change (z.1 - (P.pt q).1) ^ 2 + (z.2 - (P.pt q).2) ^ 2 =
          (z.1 - (P.pt p).1) ^ 2 + (z.2 - (P.pt p).2) ^ 2 at hTie
        dsimp only [y, d]
        change (z.1 + t * ((P.pt p).1 - (P.pt q).1) - (P.pt p).1) ^ 2 +
            (z.2 + t * ((P.pt p).2 - (P.pt q).2) - (P.pt p).2) ^ 2 -
          ((z.1 + t * ((P.pt p).1 - (P.pt q).1) - (P.pt q).1) ^ 2 +
            (z.2 + t * ((P.pt p).2 - (P.pt q).2) - (P.pt q).2) ^ 2) =
          -(2 * t * (((P.pt p).1 - (P.pt q).1) ^ 2 + ((P.pt p).2 - (P.pt q).2) ^ 2))
        linear_combination -hTie
      exact (not_le_of_gt (mul_pos (mul_pos zero_lt_two ht) hNorm)) (by linarith)
    · exact hStrict
  · intro hz
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.eventually_all.mpr
    intro q
    by_cases hq : q ∈ S
    · by_cases he : q = p
      · exact Filter.Eventually.of_forall (fun _ _ => he ▸ le_rfl)
      · have hContinuous (u : Point) : Continuous (fun y => squareDistance y u) := by unfold squareDistance squareNorm; fun_prop
        have hNear : ∀ᶠ x in 𝓝 z, squareDistance x (P.pt q) < squareDistance x (P.pt p) :=
          (isOpen_lt (hContinuous _) (hContinuous _)).mem_nhds (hz q hq he)
        exact hNear.mono (fun _ hx _ => hx.le)
    · exact Filter.Eventually.of_forall (fun _ h => (hq h).elim)

theorem run_maximum_farthest (P : Input n) (method : StartWindows.TestMethod) :
    let out := (FastOrdinary.run P method).out
    AllFarthest P out.toFinset ∧ ∀ S, AllFarthest P S → S.card ≤ out.length := by
  have h := FastOrdinary.run_optimal P method
  exact ⟨farthest_of_exposed (exposed_of_ccw h.order h.nodup), fun S hS => h.best S (position_of_farthest hS)⟩

end
end ConvexLean.ExposedSubsets
