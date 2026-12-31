import ConvexLean.AreaIndexedSeamGap

/-! For a retained site, weak optimizers are exactly the closure of its
strict optimizers. This transfers strict gap decisions to all weak
slices in the open ordinate interval. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open AreaBuckets (StrictSupport)

theorem upperWeakCell_eq_closure_strict (S : Set Lift) (u : Lift) (strict : Point)
    (hStrict : StrictSupport S u strict) : Cell Set.univ S u = closure {q | StrictSupport S u q} := by
  apply Set.Subset.antisymm
  · intro q hq
    apply (closure_mono ?_) (segment_subset_closure_openSegment (left_mem_segment ℝ q strict))
    rintro _ ⟨a, b, ha, hb, hab, rfl⟩ w hw hNe
    have hA := hq.2 w hw
    have hB := hStrict w hw hNe
    have hValue (z : Lift) : value (a • q + b • strict) z = a * value q z + b * value strict z := by
      unfold value
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination -z.2 * hab
    rw [hValue, hValue]
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hA ha.le) (mul_lt_mul_of_pos_left hB hb)
  · apply closure_minimal _ (cell_closed isClosed_univ S u)
    intro q hq
    refine ⟨trivial, fun w hw => ?_⟩
    rcases eq_or_ne w u with rfl | hNe
    · exact le_rfl
    · exact (hq w hw hNe).le

theorem upperWeakCell_of_strict_on_open (S T : Set Lift) (u : Lift) (strip : Set Point) (hOpen : IsOpen strip)
    (witness : Point) (hWitness : StrictSupport S u witness)
    (hImp : ∀ q ∈ strip, StrictSupport S u q → StrictSupport T u q) :
    strip ∩ Cell Set.univ S u ⊆ Cell Set.univ T u := by
  intro q hq
  have hClosure : q ∈ closure {q | StrictSupport S u q} := (upperWeakCell_eq_closure_strict S u witness hWitness) ▸ hq.2
  by_contra hOut
  let U := strip ∩ (Cell Set.univ T u)ᶜ
  have hU : IsOpen U := hOpen.inter (cell_closed isClosed_univ T u).isOpen_compl
  obtain ⟨r, hr, hStrict⟩ := mem_closure_iff_nhds.mp hClosure U (hU.mem_nhds ⟨hq.1, hOut⟩)
  have hT := hImp r hr.1 hStrict
  apply hr.2
  refine ⟨trivial, fun s hs => ?_⟩
  rcases eq_or_ne s u with rfl | hNe
  · exact le_rfl
  · exact (hT s hs hNe).le

theorem upperWeakCell_excluded_by_open (S : Set Lift) (u : Lift) (strip : Set Point) (hOpen : IsOpen strip)
    (witness : Point) (hWitness : StrictSupport S u witness)
    (hNo : ∀ q ∈ strip, ¬ StrictSupport S u q) : Disjoint strip (Cell Set.univ S u) := by
  refine Set.disjoint_left.mpr fun q hq hCell => ?_
  have hClosure : q ∈ closure {q | StrictSupport S u q} := (upperWeakCell_eq_closure_strict S u witness hWitness) ▸ hCell
  obtain ⟨r, hr, hStrict⟩ := mem_closure_iff_nhds.mp hClosure strip (hOpen.mem_nhds hq)
  exact hNo r hr hStrict

theorem upperWeakCell_on_gap (S T : Set Lift) (hSub : S ⊆ T) (u : Lift)
    (strip : Set Point) (hOpen : IsOpen strip) (sample parentWitness : Point)
    (hs : StrictSupport S u sample) (hp : StrictSupport T u parentWitness)
    (hConst : ∀ q ∈ strip, StrictSupport S u q → (StrictSupport T u q ↔ StrictSupport T u sample)) :
    ∀ q ∈ strip, q ∈ Cell Set.univ T u ↔ q ∈ Cell Set.univ S u ∧ StrictSupport T u sample := by
  intro q hq
  constructor
  · intro hParent
    refine ⟨⟨trivial, fun w hw => hParent.2 w (hSub hw)⟩, ?_⟩
    by_contra hNoSample
    have hNoAt (r : Point) (hr : r ∈ strip) (hStrict : StrictSupport T u r) : False :=
      hNoSample ((hConst r hr (fun w hw hNe => hStrict w (hSub hw) hNe)).mp hStrict)
    exact Set.disjoint_left.mp (upperWeakCell_excluded_by_open T u strip hOpen parentWitness hp hNoAt) hq hParent
  · rintro ⟨hLocal, hKeep⟩
    exact upperWeakCell_of_strict_on_open S T u strip hOpen sample hs
      (fun r hr hStrict => (hConst r hr hStrict).mpr hKeep) ⟨hq, hLocal⟩

theorem childWeakCell_on_seamGap {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (L R : Finset (Fin n)) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r)
    (bridge : ℝ → SpatialBridge (Fin n))
    (hValid : ∀ y, (bridge y).left ∈ L ∧ (bridge y).right ∈ R ∧
      value ((bridge y).abscissa, y) (lift (bridge y).left) = value ((bridge y).abscissa, y) (lift (bridge y).right) ∧
      ∀ w ∈ L ∪ R, value ((bridge y).abscissa, y) (lift w) ≤ value ((bridge y).abscissa, y) (lift (bridge y).left))
    (owner : Fin n) (isLeft : Bool) (strip : Set Point) (hConvex : Convex ℝ strip) (hOpen : IsOpen strip)
    (hOwner : owner ∈ if isLeft then L else R)
    (hGap : ∀ q ∈ strip, (if isLeft then (bridge q.2).left else (bridge q.2).right) ≠ owner)
    (sample parentWitness : Point) (hInside : sample ∈ strip)
    (hSample : StrictSupport (lift '' (↑(if isLeft then L else R) : Set (Fin n))) (lift owner) sample)
    (hParent : StrictSupport (lift '' (↑(L ∪ R) : Set (Fin n))) (lift owner) parentWitness) :
    ∀ q ∈ strip, q ∈ Cell Set.univ (lift '' (↑(L ∪ R) : Set (Fin n))) (lift owner) ↔
      q ∈ Cell Set.univ (lift '' (↑(if isLeft then L else R) : Set (Fin n))) (lift owner) ∧
      StrictSupport (lift '' (↑(L ∪ R) : Set (Fin n))) (lift owner) sample := by
  cases isLeft with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hOwner hGap hSample ⊢
    refine upperWeakCell_on_gap _ _ ?_ (lift owner) strip hOpen sample parentWitness hSample hParent ?_
    · rintro _ ⟨i, hi, rfl⟩
      exact ⟨i, Finset.mem_union_right _ hi, rfl⟩
    · intro q hq hQ
      exact upperRight_seamGap lift hX L R hSep bridge hValid owner hOwner strip hConvex hGap q sample hq hInside hQ hSample
  | true =>
    simp only [ite_true] at hOwner hGap hSample ⊢
    refine upperWeakCell_on_gap _ _ ?_ (lift owner) strip hOpen sample parentWitness hSample hParent ?_
    · rintro _ ⟨i, hi, rfl⟩
      exact ⟨i, Finset.mem_union_left _ hi, rfl⟩
    · intro q hq hQ
      exact upperLeft_seamGap lift hX L R hSep bridge hValid owner hOwner strip hConvex hGap q sample hq hInside hQ hSample

end ConvexLean.AreaEnvelope
