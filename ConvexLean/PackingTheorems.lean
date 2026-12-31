import ConvexLean.EdgeMultiplicities
import ConvexLean.SteepCrossings
import ConvexLean.PackingAlgebra

/-! Applying the planar inequality and the common-support charge to the same
weighted graph of internal chain edges. -/

namespace ConvexLean.CrossingBound

open scoped BigOperators

variable {n m h D : ℕ} {P : Input n}

noncomputable def ChainFamily.usedEdges (F : ChainFamily P m) : Finset (Edge n) := by
  classical
  exact Finset.univ.filter fun e => (F.uses e).Nonempty

theorem ChainFamily.mem_usedEdges (F : ChainFamily P m) {e : Edge n} :
    e ∈ F.usedEdges ↔ (F.uses e).Nonempty := by
  classical
  simp [ChainFamily.usedEdges]

theorem weighted_crossing_charge (F : ChainFamily P m) (hD : 0 < D)
    (hx : Function.Injective fun i => (P.pt i).1) (hGP : Projection.GeneralPosition P)
    (hDepth : F.DepthAtMost D) (E : Finset (Edge n)) (uses : Edge n → Finset (Fin m))
    (hUses : ∀ e i, i ∈ uses e → e ∈ F.edges i) :
    (∑ ef ∈ crossingPairs P E, ((uses ef.1).card : ℝ) / D * (((uses ef.2).card : ℝ) / D)) ≤
      (n + 2 * ((m : ℝ) / D)) * ((m : ℝ) / D) := by
  have hNat := steepTerms_card_bound F E uses hUses hx hGP hDepth
  rw [steepTerms_card] at hNat
  have hReal : (∑ ef ∈ steepPairs P E, ((uses ef.1).card : ℝ) * (uses ef.2).card) ≤
      (m : ℝ) * (n * (D : ℝ) + 2 * m) := by exact_mod_cast hNat
  have hD₀ : 0 < (D : ℝ) := by exact_mod_cast hD
  rw [crossing_weights_reorient hGP E (fun e => ((uses e).card : ℝ) / D)]
  calc
    _ = (∑ ef ∈ steepPairs P E, ((uses ef.1).card : ℝ) * (uses ef.2).card) / (D : ℝ) ^ 2 := by
      rw [div_eq_mul_inv (∑ ef ∈ steepPairs P E, ((uses ef.1).card : ℝ) * (uses ef.2).card), Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ef _
      field_simp [hD₀.ne'] <;> ring
    _ ≤ (m : ℝ) * (n * (D : ℝ) + 2 * m) / (D : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hReal (by positivity)
    _ = _ := by field_simp [hD₀.ne'] <;> ring

theorem ChainFamily.packing_inequalities (F : ChainFamily P m) (hD : 0 < D) (hh : 2 ≤ h)
    (hx : Function.Injective fun i => (P.pt i).1) (hLength : ∀ i, (F.edges i).length = h)
    (hDepth : F.GapDepthAtMost D) :
    ∃ C : ℝ, C ≤ (n + 2 * ((m : ℝ) / D)) * ((m : ℝ) / D) ∧
      (∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 →
        ρ ^ 2 * ((h - 2) * ((m : ℝ) / D)) ≤ 3 * ρ * n + ρ ^ 4 * C) := by
  classical
  obtain ⟨ε, hε, hOrder⟩ := exists_preserving_perturbation P hx
  let Q := perturb P hx ε
  obtain ⟨F', _, _, hEdges⟩ := F.perturbed hx hOrder
  have hGP := perturb_generalPosition P hx hε hOrder
  have hDepth' := F.depth_perturbed hDepth hx hε hOrder F' hEdges
  let E := F.usedEdges
  let z (e : Edge n) : ℝ := ((F.uses e).card : ℝ) / D
  have hD₀ : 0 < (D : ℝ) := by exact_mod_cast hD
  have hZ (e : Edge n) : 0 ≤ z e ∧ z e ≤ 1 := by
    have hMul : ((F.uses e).card : ℝ) ≤ (D : ℝ) := by exact_mod_cast F.edge_multiplicity_le hDepth e
    refine ⟨by dsimp [z]; positivity, (div_le_iff₀ hD₀).mpr (by simpa using hMul)⟩
  have hUse (e : Edge n) (i : Fin m) (hi : i ∈ F.uses e) : e ∈ F'.edges i := by
    rw [hEdges]
    exact F.uses_mem_edges e i hi
  have hRight (e : Edge n) (he : e ∈ E) : (Q.pt e.1).1 < (Q.pt e.2).1 := by
    obtain ⟨i, hi⟩ := F.mem_usedEdges.mp he
    exact (F'.increasing i).rightward e (hUse e i hi)
  let C := ∑ ef ∈ crossingPairs Q E, z ef.1 * z ef.2
  have hC : C ≤ (n + 2 * ((m : ℝ) / D)) * ((m : ℝ) / D) :=
    weighted_crossing_charge F' hD hx hGP hDepth' E F.uses hUse
  have hTotal : (∑ e ∈ E, z e) = ((h : ℝ) - 2) * ((m : ℝ) / D) := by
    have hCast : (∑ e : Edge n, ((F.uses e).card : ℝ)) = ((h - 2 : ℕ) : ℝ) * m := by
      exact_mod_cast F.total_multiplicity hLength
    have he : ∑ e ∈ E, ((F.uses e).card : ℝ) = ∑ e : Edge n, ((F.uses e).card : ℝ) := by
      simp only [E, ChainFamily.usedEdges, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : (F.uses e).Nonempty
      · simp [he]
      · simp [Finset.not_nonempty_iff_eq_empty.mp he]
    change ∑ e ∈ E, ((F.uses e).card : ℝ) / D = _
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, he, hCast, Nat.cast_sub hh]
    norm_num <;> ring
  refine ⟨C, hC, ?_⟩
  intro ρ hρ hρ'
  rw [← hTotal]
  exact weighted_planar_uniform_of_generalPosition Q E hx hGP hRight z hZ ρ ⟨hρ, hρ'⟩

theorem ChainFamily.packing_ratio_cases (F : ChainFamily P m) (hm : 0 < m) (hD : 0 < D) (hh : 3 ≤ h)
    (hx : Function.Injective fun i => (P.pt i).1) (hLength : ∀ i, (F.edges i).length = h)
    (hDepth : F.GapDepthAtMost D) :
    let M := (m : ℝ) / D
    (h : ℝ) * M < 18 * n ∨
      (M ≤ n ∧ (h : ℝ) ^ 3 * M ^ 2 ≤ 5832 * (n : ℝ) ^ 3) ∨
      ((n : ℝ) < M ∧ (h : ℝ) ^ 3 * M ≤ 5832 * (n : ℝ) ^ 2) := by
  obtain ⟨C, hC, hPlanar⟩ := F.packing_inequalities hD (by omega) hx hLength hDepth
  have hn : 0 < n := Nat.zero_lt_of_lt (F.first ⟨0, hm⟩).isLt
  have hM : 0 < (m : ℝ) / D := div_pos (by exact_mod_cast hm) (by exact_mod_cast hD)
  exact PackingAlgebra.packing_cases (by exact_mod_cast hn) (by exact_mod_cast hh) hM rfl hC hPlanar

theorem ChainFamily.direct_eighth (F : ChainFamily P n) (hD : 0 < D) (hh : 2 ≤ h)
    (hx : Function.Injective fun i => (P.pt i).1) (hLength : ∀ i, (F.edges i).length = h)
    (hDepth : F.GapDepthAtMost D) {u : ℝ} (hu : 1 ≤ u) (hCube : (n : ℝ) = u ^ 3) :
    (h : ℝ) ≤ 8 * D * u := by
  obtain ⟨C, hC, hPlanar⟩ := F.packing_inequalities hD hh hx hLength hDepth
  exact PackingAlgebra.direct_bound hu hCube (by exact_mod_cast hD) (fun _ => rfl) hC hPlanar

/-- Some finite mark hits the number of original chain occurrences asserted
in Corollary 7.3, expressed using a positive cube root of the input size. -/
theorem ChainFamily.exists_eighth_mark (F : ChainFamily P n) (hn : 0 < n) (hh : 2 ≤ h)
    (hx : Function.Injective fun i => (P.pt i).1) (hLength : ∀ i, (F.edges i).length = h)
    {u : ℝ} (hu : 1 ≤ u) (hCube : (n : ℝ) = u ^ 3) :
    ∃ p t, GapMidpoint (pairSlopes P) t ∧ (h : ℝ) / (8 * u) ≤ ((F.cover p t).card : ℝ) := by
  obtain ⟨p, t, hGap, hPos, hDepth⟩ := F.exists_max_gap_depth hn (fun i => by simpa [hLength i] using hh)
  have hc := F.direct_eighth hPos hh hx hLength hDepth hu hCube
  have hu₀ : 0 < u := lt_of_lt_of_le zero_lt_one hu
  exact ⟨p, t, hGap, (div_le_iff₀ (by positivity)).mpr (by simpa [mul_assoc, mul_comm, mul_left_comm] using hc)⟩

end ConvexLean.CrossingBound
