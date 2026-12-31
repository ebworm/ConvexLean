import ConvexLean.AreaUpperMarkerStrip
import ConvexLean.AreaUpperContactObservation
import ConvexLean.AreaUpperInactiveObservation

/-! A retained row's one-sided physical write is exact on its entire
window, whether clipped, copied, or omitted. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open AreaBuckets (StrictSupport)

theorem UpperMarkerStrip.pair_at {n : Nat} {lift : Fin n → Lift} {L R : Finset (Fin n)}
    {bridge : ℝ → SpatialBridge (Fin n)} {owner left right : Fin n} {lo upper : ℝ}
    (h : UpperMarkerStrip lift L R bridge owner left right lo upper)
    (y : ℝ) (hy : ((bridge y).left, (bridge y).right) = (left, right)) : upperPairAt lift (L ∪ R) left right y := by
  have hLeft : (bridge y).left = left := congrArg Prod.fst hy
  have hRight : (bridge y).right = right := congrArg Prod.snd hy
  have hBest := (h.valid y).2.2.2
  rw [h.line_at y, hLeft, hRight] at hBest
  exact hBest

theorem UpperMarkerStrip.fixed_probe {n : Nat} {lift : Fin n → Lift} {L R : Finset (Fin n)}
    {bridge : ℝ → SpatialBridge (Fin n)} {owner left right : Fin n} {lo upper : ℝ}
    (h : UpperMarkerStrip lift L R bridge owner left right lo upper) (δ : ℝ) (hδ : 0 < δ) :
    ∃ y ∈ Set.Ioo lo (lo + δ), y ∈ Set.Ioo lo upper ∧
      OrdinaryUpperBridge lift (L ∪ R) ⟨left, right, (bridgeLine (lift left) (lift right)).eval y⟩ y := by
  obtain ⟨y, hy, hInside, hPair, hOrdinary⟩ := h.near_probe δ hδ
  have hLeft : (bridge y).left = left := congrArg Prod.fst hPair
  have hRight : (bridge y).right = right := congrArg Prod.snd hPair
  unfold OrdinaryUpperBridge at hOrdinary
  rw [h.line_at y, hLeft, hRight] at hOrdinary
  exact ⟨y, hy, hInside, hOrdinary⟩

theorem upperEmptyObservation_exact {V : Type*} (lift : V → Lift) (S : Set Lift) (owner : V)
    (lo upper : ℝ) (witness : Point) (hWitness : StrictSupport S (lift owner) witness)
    (hNo : ∀ y ∈ Set.Ioo lo upper, ∀ x, ¬ StrictSupport S (lift owner) (x, y)) :
    ∀ y ∈ Set.Ioo lo upper, UpperSliceObservation lift S owner none y := by
  let strip := {q : Point | q.2 ∈ Set.Ioo lo upper}
  have hOpen : IsOpen strip := isOpen_Ioo.preimage continuous_snd
  have hDisjoint := upperWeakCell_excluded_by_open S (lift owner) strip hOpen witness hWitness
    (fun q hq => by simpa only [Prod.mk.eta] using hNo q.2 hq q.1)
  intro y hy x hOpt
  exact Set.disjoint_left.mp hDisjoint (show (x, y) ∈ strip from hy) ⟨trivial, hOpt⟩

theorem UpperMarkerStrip.left_write {n : Nat} {lift : Fin n → Lift} {L R : Finset (Fin n)}
    {bridge : ℝ → SpatialBridge (Fin n)} {owner left right : Fin n} {lo upper : ℝ}
    (h : UpperMarkerStrip lift L R bridge owner left right lo upper) (hX : StrictMono fun v => (lift v).1.1)
    (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r) (hOwner : owner ∈ L) (p : BoundaryPiece (Fin n)) (hSpan : lo < upper)
    (hChild : ∀ y ∈ Set.Ioo lo upper, WithinEnd p.endsAt y ∧ BoundarySlice lift (lift '' (L : Set (Fin n))) owner p y)
    (hOther : ∀ y ∈ Set.Ioo lo upper, ((bridge y).left, (bridge y).right) = (left, right) →
      ∃ rp, BoundarySlice lift (lift '' (R : Set (Fin n))) right rp y)
    (hDomain : Set.Ioo lo upper ⊆ upperOrdinateDomain (lift '' (L : Set (Fin n))) (lift owner) ∨
      Disjoint (Set.Ioo lo upper) (upperOrdinateDomain (lift '' (L : Set (Fin n))) (lift owner)))
    (witness : Point) (hWitness : StrictSupport (lift '' (↑(L ∪ R) : Set (Fin n))) (lift owner) witness) :
    let kept := (classifySeamLeftAfter p right (bridgeLine (lift left) (lift right)) lo).out.filter (fun q => positiveWidthAfter q lo)
    ∀ y ∈ Set.Ioo lo upper, UpperSliceObservation lift (lift '' (↑(L ∪ R) : Set (Fin n))) owner kept y := by
  by_cases he : owner = left
  · subst owner
    exact contactLeftWrite_exact lift hX L R hSep left right h.left_mem h.right_mem p lo upper
      (fun y hy => (hChild y hy).2) (fun y hy => hOther y hy (h.contact_left hSep y hy))
      (fun y hy => h.pair_at y (h.contact_left hSep y hy)) h.fixed_probe
  rcases hDomain with hAll | hEmpty
  · exact quietLeftWrite_exact lift hX L R hSep bridge h.valid left right owner hOwner p lo upper
      (h.quiet_left hSep hOwner he) (fun y hy => (hChild y hy).2) hAll witness hWitness h.near_probe
  · have hNo (y : ℝ) (hy : y ∈ Set.Ioo lo upper) (x : ℝ) :
        ¬ StrictSupport (lift '' (↑(L ∪ R) : Set (Fin n))) (lift owner) (x, y) := by
      intro hStrict
      apply Set.disjoint_left.mp hEmpty hy
      refine ⟨x, ?_⟩
      rintro _ ⟨i, hi, rfl⟩ hNe
      exact hStrict _ ⟨i, Finset.mem_union_left _ hi, rfl⟩ hNe
    obtain ⟨near, hNear, hPair⟩ := h.near_pair
    let rad := min near (upper - lo)
    have hRad : 0 < rad := lt_min hNear (sub_pos.mpr hSpan)
    have hIn (y : ℝ) (hy : y ∈ Set.Ioo lo (lo + rad)) : y ∈ Set.Ioo lo upper :=
      ⟨hy.1, hy.2.trans_le (by dsimp [rad]; linarith only [min_le_right near (upper - lo)])⟩
    have hSeam (y : ℝ) (hy : y ∈ Set.Ioo lo (lo + rad)) : upperPairAt lift (L ∪ R) left right y :=
      h.pair_at y (hPair y ⟨hy.1, hy.2.trans_le (by dsimp [rad]; linarith only [min_le_left near (upper - lo)])⟩)
    have hRejected := rejectLeftMarkerWrite lift hX L R hSep left right owner h.left_mem h.right_mem hOwner p lo rad hRad
      (fun y hy => hChild y (hIn y hy)) hSeam (fun y hy => hNo y (hIn y hy))
    dsimp only
    rw [hRejected]
    exact upperEmptyObservation_exact lift _ owner lo upper witness hWitness hNo

theorem UpperMarkerStrip.right_write {n : Nat} {lift : Fin n → Lift} {L R : Finset (Fin n)}
    {bridge : ℝ → SpatialBridge (Fin n)} {owner left right : Fin n} {lo upper : ℝ}
    (h : UpperMarkerStrip lift L R bridge owner left right lo upper) (hX : StrictMono fun v => (lift v).1.1)
    (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r) (hOwner : owner ∈ R) (p : BoundaryPiece (Fin n)) (hSpan : lo < upper)
    (hChild : ∀ y ∈ Set.Ioo lo upper, WithinEnd p.endsAt y ∧ BoundarySlice lift (lift '' (R : Set (Fin n))) owner p y)
    (hOther : ∀ y ∈ Set.Ioo lo upper, ((bridge y).left, (bridge y).right) = (left, right) →
      ∃ lp, BoundarySlice lift (lift '' (L : Set (Fin n))) left lp y)
    (hDomain : Set.Ioo lo upper ⊆ upperOrdinateDomain (lift '' (R : Set (Fin n))) (lift owner) ∨
      Disjoint (Set.Ioo lo upper) (upperOrdinateDomain (lift '' (R : Set (Fin n))) (lift owner)))
    (witness : Point) (hWitness : StrictSupport (lift '' (↑(L ∪ R) : Set (Fin n))) (lift owner) witness) :
    let kept := (classifySeamRightAfter p left (bridgeLine (lift left) (lift right)) lo).out.filter (fun q => positiveWidthAfter q lo)
    ∀ y ∈ Set.Ioo lo upper, UpperSliceObservation lift (lift '' (↑(L ∪ R) : Set (Fin n))) owner kept y := by
  by_cases he : owner = right
  · subst owner
    exact contactRightWrite_exact lift hX L R hSep left right h.left_mem h.right_mem p lo upper
      (fun y hy => (hChild y hy).2) (fun y hy => hOther y hy (h.contact_right hSep y hy))
      (fun y hy => h.pair_at y (h.contact_right hSep y hy)) h.fixed_probe
  rcases hDomain with hAll | hEmpty
  · exact quietRightWrite_exact lift hX L R hSep bridge h.valid left right owner hOwner p lo upper
      (h.quiet_right hSep hOwner he) (fun y hy => (hChild y hy).2) hAll witness hWitness h.near_probe
  · have hNo (y : ℝ) (hy : y ∈ Set.Ioo lo upper) (x : ℝ) :
        ¬ StrictSupport (lift '' (↑(L ∪ R) : Set (Fin n))) (lift owner) (x, y) := by
      intro hStrict
      apply Set.disjoint_left.mp hEmpty hy
      refine ⟨x, ?_⟩
      rintro _ ⟨i, hi, rfl⟩ hNe
      exact hStrict _ ⟨i, Finset.mem_union_right _ hi, rfl⟩ hNe
    obtain ⟨near, hNear, hPair⟩ := h.near_pair
    let rad := min near (upper - lo)
    have hRad : 0 < rad := lt_min hNear (sub_pos.mpr hSpan)
    have hIn (y : ℝ) (hy : y ∈ Set.Ioo lo (lo + rad)) : y ∈ Set.Ioo lo upper :=
      ⟨hy.1, hy.2.trans_le (by dsimp [rad]; linarith only [min_le_right near (upper - lo)])⟩
    have hSeam (y : ℝ) (hy : y ∈ Set.Ioo lo (lo + rad)) : upperPairAt lift (L ∪ R) left right y :=
      h.pair_at y (hPair y ⟨hy.1, hy.2.trans_le (by dsimp [rad]; linarith only [min_le_left near (upper - lo)])⟩)
    have hRejected := rejectRightMarkerWrite lift hX L R hSep left right owner h.left_mem h.right_mem hOwner p lo rad hRad
      (fun y hy => hChild y (hIn y hy)) hSeam (fun y hy => hNo y (hIn y hy))
    dsimp only
    rw [hRejected]
    exact upperEmptyObservation_exact lift _ owner lo upper witness hWitness hNo

end ConvexLean.AreaEnvelope
