import ConvexLean.AnchorRemote

/-! Choose common perturbation scales for every anchor and visible witness. -/

namespace ConvexLean.AnchorArc

open DyadicWitnesses Filter
open scoped Topology

noncomputable section

variable {H : ℕ}

abbrev TerrainVertex (H : ℕ) := Fin (2 ^ H)
abbrev Site (H : ℕ) := TerrainVertex H ⊕ (TerrainVertex H × Fin 3)

def arcIndex (i : TerrainVertex H) (right : Bool) : ℝ := 2 * (i.val : ℝ) + if right then 2 else 1

def arcEndpoint (scale : ℝ) (i : TerrainVertex H) (right : Bool) : Point :=
  point (2 ^ H) scale (arcIndex i right)

theorem arcIndex_bounds (i : TerrainVertex H) (right : Bool) :
    0 ≤ arcIndex i right ∧ arcIndex i right ≤ 2 * (2 : ℝ) ^ H := by
  have h : (i.val : ℝ) + 1 ≤ 2 ^ H := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  have h0 : 0 ≤ (i.val : ℝ) := by positivity
  cases right <;> simp only [arcIndex, Bool.false_eq_true, ite_false, ite_true] <;> constructor <;> linarith

theorem arcIndex_pair (i : TerrainVertex H) : arcIndex i false < arcIndex i true := by simp [arcIndex]

theorem arcIndex_separate {i j : TerrainVertex H} (h : i < j) (u v : Bool) : arcIndex i u < arcIndex j v := by
  have h' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (Nat.succ_le_of_lt h : i.val + 1 ≤ j.val)
  cases u <;> cases v <;> simp only [arcIndex, Bool.false_eq_true, ite_false, ite_true] <;> linarith

def witnessPentagon (scale : ℝ) (i : TerrainVertex H) (w : Witness H) : Fin 5 → Point :=
  pentagon (2 ^ H) scale (arcIndex i false) (arcIndex i true)
    (remotePoint w.left) (remotePoint w.middle) (remotePoint w.right)

structure PentagonsStable (H : ℕ) (scale : ℝ) : Prop where
  shallow : ∀ (i : TerrainVertex H) (right : Bool) (z : TerrainVertex H),
    (arcEndpoint scale i right).1 < (remotePoint z).1 ∧ slope (arcEndpoint scale i right) (remotePoint z) < 1
  turns : ∀ (i : TerrainVertex H) (w : Witness H), AllLeftTurns (witnessPentagon scale i w)
  outside : ∀ (i : TerrainVertex H) (w : Witness H) (z : TerrainVertex H), z ≠ w.left → z ≠ w.middle → z ≠ w.right →
    remotePoint z ∉ convexHull ℝ (Set.range (witnessPentagon scale i w))

private theorem eventually_all_fin {V : Type*} [Fintype V] {p : V → ℝ → Prop}
    (h : ∀ v, ∀ᶠ x in 𝓝 (0 : ℝ), p v x) : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ v, p v x :=
  (finite_eventually Finset.univ p (fun v _ => h v)).mono (fun _ hx v => hx v (Finset.mem_univ _))

theorem eventually_pentagons (H : ℕ) :
    ∀ᶠ scale in 𝓝 (0 : ℝ), 0 < scale → PentagonsStable H scale := by
  have hShallow : ∀ᶠ scale in 𝓝 (0 : ℝ), ∀ (i : TerrainVertex H) (right : Bool) (v : TerrainVertex H),
      (arcEndpoint scale i right).1 < (remotePoint v).1 ∧ slope (arcEndpoint scale i right) (remotePoint v) < 1 := by
    apply eventually_all_fin; intro i
    apply eventually_all_fin; intro right
    apply eventually_all_fin; intro v
    exact eventual_shallow _ _ (remote_positive v) ((remote_shallow v).trans (by norm_num))
  have hTurn : ∀ᶠ scale in 𝓝 (0 : ℝ), ∀ (i : TerrainVertex H) (w : Witness H),
      0 < scale → AllLeftTurns (witnessPentagon scale i w) := by
    apply eventually_all_fin; intro i
    apply eventually_all_fin; intro w
    exact eventually_pentagon_turns (by positivity) (arcIndex_bounds i false).1 (arcIndex_pair i) (arcIndex_bounds i true).2
      (remote_positive w.left) (remote_positive w.middle) (remote_positive w.right)
      ((remote_shallow w.left).trans (by norm_num)) ((remote_shallow w.middle).trans (by norm_num))
      ((remote_shallow w.right).trans (by norm_num)) (witness_quad_turns w)
  have hOut : ∀ᶠ scale in 𝓝 (0 : ℝ), ∀ (i : TerrainVertex H) (w : Witness H) (z : TerrainVertex H),
      z ≠ w.left → z ≠ w.middle → z ≠ w.right → remotePoint z ∉ convexHull ℝ (Set.range (witnessPentagon scale i w)) := by
    apply eventually_all_fin; intro i
    apply eventually_all_fin; intro w
    apply eventually_all_fin; intro z
    by_cases h : z ≠ w.left ∧ z ≠ w.middle ∧ z ≠ w.right
    · exact (eventual_remote_exclusion _ _ _ (witness_quad_outside w z h)).mono (fun _ h' _ _ _ => h')
    · exact Eventually.of_forall (fun _ h₁ h₂ h₃ => (h ⟨h₁, h₂, h₃⟩).elim)
  filter_upwards [hShallow,hTurn,hOut] with scale h₁ h₂ h₃ hs
  exact ⟨h₁,fun i w => h₂ i w hs,h₃⟩

theorem choose_pentagons (H : ℕ) : ∃ scale > 0, PentagonsStable H scale := by
  obtain ⟨scale,hs,h⟩ := exists_positive_of_eventually_zero (eventually_pentagons H)
  exact ⟨scale,hs,h hs⟩

def placement (scale offset : ℝ) : Site H → Point
  | .inl z => remotePoint z
  | .inr (i, role) =>
    if role = 0 then arcEndpoint scale i false
    else if role = 1 then twin (arcEndpoint scale i true) offset
    else arcEndpoint scale i true

def hexSites (i : TerrainVertex H) (w : Witness H) : Fin 6 → Site H :=
  ![.inr (i, 0), .inl w.left, .inl w.middle, .inl w.right, .inr (i, 1), .inr (i, 2)]

theorem placement_hexSites (scale offset : ℝ) (i : TerrainVertex H) (w : Witness H) :
    placement scale offset ∘ hexSites i w = hexagon (arcEndpoint scale i false)
      (remotePoint w.left) (remotePoint w.middle) (remotePoint w.right) (arcEndpoint scale i true) offset := by
  funext j
  fin_cases j <;> simp [placement, hexSites, hexagon]

theorem placement_continuous (scale : ℝ) (z : Site H) : Continuous (fun offset => placement scale offset z) := by
  cases z with
  | inl z => exact continuous_const
  | inr z =>
    obtain ⟨i, j⟩ := z
    fin_cases j <;> simp [placement, twin] <;> constructor <;> fun_prop

theorem pent_rival_arc_excluded {scale : ℝ} (hs : 0 < scale) (h : PentagonsStable H scale)
    {i j : TerrainVertex H} (hij : i ≠ j) (right : Bool) (w : Witness H) :
    arcEndpoint scale j right ∉ convexHull ℝ (Set.range (witnessPentagon scale i w)) := by
  have hm : 0 < (2 : ℝ) ^ H := by positivity
  rcases lt_or_gt_of_ne hij with hl | hr
  · exact later_arc_outside hm hs (arcIndex_bounds i true).1 (arcIndex_separate hl true right)
      (arcIndex_bounds j right).2 (h.shallow j right w.right).1
      ((h.shallow i true w.right).2.trans (by norm_num)) (h.turns i w)
  · exact earlier_arc_outside hm hs (arcIndex_separate hr right false) (arcIndex_pair i) (arcIndex_bounds i true).2
      (h.shallow i true w.left).1 (h.shallow i true w.middle).1 (h.shallow i true w.right).1

theorem placement_zero_outside {scale : ℝ} (hs : 0 < scale) (h : PentagonsStable H scale)
    (i : TerrainVertex H) (w : Witness H) {z : Site H} (hz : z ∉ Set.range (hexSites i w)) :
    placement scale 0 z ∉ convexHull ℝ (Set.range (placement scale 0 ∘ hexSites i w)) := by
  rw [placement_hexSites, hexagon_limit_range]
  change placement scale 0 z ∉ convexHull ℝ (Set.range (witnessPentagon scale i w))
  cases z with
  | inl v =>
    refine h.outside i w v (fun he => hz ⟨1, ?_⟩) (fun he => hz ⟨2, ?_⟩) (fun he => hz ⟨3, ?_⟩)
    all_goals simp [hexSites, he]
  | inr near =>
    obtain ⟨j, role⟩ := near
    have hNe : i ≠ j := by
      rintro rfl
      fin_cases role
      · exact hz ⟨0, rfl⟩
      · exact hz ⟨4, rfl⟩
      · exact hz ⟨5, rfl⟩
    fin_cases role
    · simpa [placement] using pent_rival_arc_excluded hs h hNe false w
    · simpa [placement, twin] using pent_rival_arc_excluded hs h hNe true w
    · simpa [placement] using pent_rival_arc_excluded hs h hNe true w

structure HexagonsStable (H : ℕ) (scale offset : ℝ) : Prop where
  turns : ∀ (i : TerrainVertex H) (w : Witness H), AllLeftTurns (placement scale offset ∘ hexSites i w)
  outside : ∀ (i : TerrainVertex H) (w : Witness H) (z : Site H), z ∉ Set.range (hexSites i w) →
    placement scale offset z ∉ convexHull ℝ (Set.range (placement scale offset ∘ hexSites i w))

theorem eventually_hexagons {scale : ℝ} (hs : 0 < scale) (h : PentagonsStable H scale) :
    ∀ᶠ offset in 𝓝 (0 : ℝ), 0 < offset → HexagonsStable H scale offset := by
  have hTurn : ∀ᶠ offset in 𝓝 (0 : ℝ), ∀ (i : TerrainVertex H) (w : Witness H), 0 < offset →
      AllLeftTurns (placement scale offset ∘ hexSites i w) := by
    apply eventually_all_fin; intro i
    apply eventually_all_fin; intro w
    have hm : 0 < (2 : ℝ) ^ H := by positivity
    have hSD := steep_secant hm hs (arcIndex_bounds i false).1 (arcIndex_pair i) (arcIndex_bounds i true).2
    have hSX := x_order hm hs (arcIndex_pair i) (arcIndex_bounds i true).2
    have hh := eventually_hexagon_turns (h.turns i w) hSX ((by norm_num : (1 : ℝ) < 2).trans hSD)
      (h.shallow i true w.left).1 (h.shallow i true w.middle).1 (h.shallow i true w.right).1
      (h.shallow i true w.left).2 (h.shallow i true w.middle).2 (h.shallow i true w.right).2
    exact hh.mono fun offset ht hPos => by rw [placement_hexSites]; exact ht hPos
  have hOutside : ∀ᶠ offset in 𝓝 (0 : ℝ), ∀ (i : TerrainVertex H) (w : Witness H) (z : Site H),
      z ∉ Set.range (hexSites i w) →
      placement scale offset z ∉ convexHull ℝ (Set.range (placement scale offset ∘ hexSites i w)) := by
    apply eventually_all_fin; intro i
    apply eventually_all_fin; intro w
    apply eventually_all_fin; intro z
    by_cases hz : z ∈ Set.range (hexSites i w)
    · exact Eventually.of_forall (fun _ hn => (hn hz).elim)
    · have h0 := placement_zero_outside hs h i w hz
      exact (eventually_outside_hull (fun offset => placement scale offset ∘ hexSites i w)
        (fun offset => placement scale offset z) 0
        (fun j => (placement_continuous scale (hexSites i w j)).continuousAt)
        (placement_continuous scale z).continuousAt h0).mono (fun _ h' _ => h')
  filter_upwards [hTurn,hOutside] with offset h₁ h₂ hOffset
  exact ⟨fun i w => h₁ i w hOffset,h₂⟩

theorem choose_hexagons {scale : ℝ} (hs : 0 < scale) (h : PentagonsStable H scale) :
    ∃ offset > 0, HexagonsStable H scale offset := by
  obtain ⟨offset,hOffset,h'⟩ := exists_positive_of_eventually_zero (eventually_hexagons hs h)
  exact ⟨offset,hOffset,h' hOffset⟩

end
end ConvexLean.AnchorArc
