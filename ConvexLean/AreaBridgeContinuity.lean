import ConvexLean.AreaUpperCull

/-! The unique bridge abscissa is continuous even where the two contacts
change together or an exposed upper face is coplanar. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

theorem spatialBridge_abscissa_continuous {n : Nat} (lift : Fin n → Lift)
    (hX : StrictMono fun v => (lift v).1.1) (L R : Finset (Fin n)) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r)
    (bridge : ℝ → SpatialBridge (Fin n))
    (hValid : ∀ y, (bridge y).left ∈ L ∧ (bridge y).right ∈ R ∧
      value ((bridge y).abscissa, y) (lift (bridge y).left) = value ((bridge y).abscissa, y) (lift (bridge y).right) ∧
      ∀ w ∈ L ∪ R, value ((bridge y).abscissa, y) (lift w) ≤ value ((bridge y).abscissa, y) (lift (bridge y).left)) :
    Continuous (fun y => (bridge y).abscissa) := by
  rw [Metric.continuous_iff]
  intro y ε hε
  let x := (bridge y).abscissa
  let u := (bridge y).left
  let v := (bridge y).right
  obtain ⟨hu, hv, hTie, hMax⟩ := hValid y
  obtain ⟨hLeft, hRight⟩ := spatialBridge_partition lift hX y hSep (bridge y) hu hv hTie hMax
  let f (w : Lift) (t : ℝ) := value (x - ε, t) w
  let g (w : Lift) (t : ℝ) := value (x + ε, t) w
  have hF (w : Lift) : Continuous (f w) := by unfold f value; fun_prop
  have hG (w : Lift) : Continuous (g w) := by unfold g value; fun_prop
  have hLeftAt (w : Lift) (hw : w ∈ lift '' (R : Set (Fin n))) : f w y < f (lift u) y := by
    obtain ⟨i, hi, rfl⟩ := hw
    exact hLeft (x - ε) (sub_lt_self _ hε) i hi
  have hRightAt (w : Lift) (hw : w ∈ lift '' (L : Set (Fin n))) : g w y < g (lift v) y := by
    obtain ⟨i, hi, rfl⟩ := hw
    exact hRight (x + ε) (lt_add_of_pos_right _ hε) i hi
  obtain ⟨a, ha, hLower⟩ := finiteStrict_margin ((Finset.finite_toSet R).image lift) f hF (lift u) y hLeftAt
  obtain ⟨b, hb, hUpper⟩ := finiteStrict_margin ((Finset.finite_toSet L).image lift) g hG (lift v) y hRightAt
  refine ⟨min a b, lt_min ha hb, fun t ht => ?_⟩
  have ht' : |t - y| < min a b := by simpa [Real.dist_eq] using ht
  have hNearA := ht'.trans_le (min_le_left a b)
  have hNearB := ht'.trans_le (min_le_right a b)
  obtain ⟨htL, htR, htTie, htMax⟩ := hValid t
  obtain ⟨htLeft, htRight⟩ := spatialBridge_partition lift hX t hSep (bridge t) htL htR htTie htMax
  have hA : x - ε < (bridge t).abscissa := by
    by_contra! hOutside
    have hCap := hLower t hNearA (lift (bridge t).right) ⟨(bridge t).right, htR, rfl⟩
    rcases hOutside.lt_or_eq with hLt | he
    · exact hCap.not_ge (htRight (x - ε) hLt u hu).le
    · have h := (htMax u (Finset.mem_union_left _ hu)).trans_eq htTie
      change value (x - ε, t) (lift (bridge t).right) < value (x - ε, t) (lift u) at hCap
      rw [← he] at hCap
      exact hCap.not_ge h
  have hB : (bridge t).abscissa < x + ε := by
    by_contra! hOutside
    have hCap := hUpper t hNearB (lift (bridge t).left) ⟨(bridge t).left, htL, rfl⟩
    rcases hOutside.lt_or_eq with hLt | he
    · exact hCap.not_ge (htLeft (x + ε) hLt v hv).le
    · have h := htMax v (Finset.mem_union_right _ hv)
      change value (x + ε, t) (lift (bridge t).left) < value (x + ε, t) (lift v) at hCap
      rw [he] at hCap
      exact hCap.not_ge h
  change dist (bridge t).abscissa x < ε
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hA, hB]

end ConvexLean.AreaEnvelope
