import ConvexLean.AreaUpperContactWrite
import ConvexLean.AreaUpperMarkerWrite
import ConvexLean.AreaUpperCapTapeSpec

/-! A bridge contact is strict on both child sides throughout an
unchanged contact strip. A quiet row inherits one strict-domain
decision throughout its strip. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open AreaBuckets (StrictSupport)

theorem ordinaryBridge_parent_domains {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (L R : Finset (Fin n)) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r) (left right : Fin n) (hl : left ∈ L) (hr : right ∈ R)
    (y : ℝ) (hBest : upperPairAt lift (L ∪ R) left right y)
    (hOnly : OrdinaryUpperBridge lift (L ∪ R) ⟨left, right, (bridgeLine (lift left) (lift right)).eval y⟩ y) :
    y ∈ upperOrdinateDomain (lift '' (↑(L ∪ R) : Set (Fin n))) (lift left) ∧
      y ∈ upperOrdinateDomain (lift '' (↑(L ∪ R) : Set (Fin n))) (lift right) := by
  let x := (bridgeLine (lift left) (lift right)).eval y
  let b : SpatialBridge (Fin n) := ⟨left, right, x⟩
  have hTie := bridgeLine_tie (lift left) (lift right) (hX (hSep left hl right hr)).ne y
  have hLift : Function.Injective lift := fun _ _ he => hX.injective (congrArg (fun w : Lift => w.1.1) he)
  obtain ⟨hStrictLeft, hStrictRight⟩ := ordinaryBridge_strict_children lift hX L R hSep left right hl hr y hBest hOnly
  constructor
  · obtain ⟨δ, hδ, hNear⟩ := strictSupport_horizontal_near ((Finset.finite_toSet L).image lift) (lift left) x y hStrictLeft
    let z := x - δ / 2
    have hAb : |z - x| < δ := by
      rw [show z - x = -(δ / 2) by dsimp [z]; ring, abs_neg, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ
    have hLocal (i : Fin n) (hi : i ∈ L) (hNe : i ≠ left) := hNear z hAb (lift i) ⟨i, hi, rfl⟩ (fun h => hNe (hLift h))
    have hParent := (mergedStrict_left_at lift hX y L R hSep b hl hr hTie hBest left hl z hLocal).mpr
      (show z < b.abscissa by dsimp [z, b]; linarith only [hδ])
    refine ⟨z, ?_⟩
    rintro _ ⟨i, hi, rfl⟩ hNe
    exact hParent i hi (fun he => hNe (congrArg lift he))
  · obtain ⟨δ, hδ, hNear⟩ := strictSupport_horizontal_near ((Finset.finite_toSet R).image lift) (lift right) x y hStrictRight
    let z := x + δ / 2
    have hAb : |z - x| < δ := by
      rw [show z - x = δ / 2 by dsimp [z]; ring, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ
    have hLocal (i : Fin n) (hi : i ∈ R) (hNe : i ≠ right) := hNear z hAb (lift i) ⟨i, hi, rfl⟩ (fun h => hNe (hLift h))
    have hParent := (mergedStrict_right_at lift hX y L R hSep b hl hr hTie hBest right hr z hLocal).mpr
      (show b.abscissa < z by dsimp [z, b]; linarith only [hδ])
    refine ⟨z, ?_⟩
    rintro _ ⟨i, hi, rfl⟩ hNe
    exact hParent i hi (fun he => hNe (congrArg lift he))

theorem UpperMarkerStrip.constant_contact_domain {n : Nat} {lift : Fin n → Lift} {L R : Finset (Fin n)}
    {bridge : ℝ → SpatialBridge (Fin n)} {owner left right : Fin n} {lo upper : ℝ}
    (h : UpperMarkerStrip lift L R bridge owner left right lo upper)
    (hX : StrictMono fun v => (lift v).1.1) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r)
    (hFixed : ∀ y ∈ Set.Ioo lo upper, ((bridge y).left, (bridge y).right) = (left, right))
    (hTurn : ∀ w ∈ L ∪ R, w ≠ left → w ≠ right → orient (lift left).1 (lift right).1 (lift w).1 ≠ 0) :
    Set.Ioo lo upper ⊆ upperOrdinateDomain (lift '' (↑(L ∪ R) : Set (Fin n))) (lift left) ∧
      Set.Ioo lo upper ⊆ upperOrdinateDomain (lift '' (↑(L ∪ R) : Set (Fin n))) (lift right) := by
  have hBoth (y : ℝ) (hy : y ∈ Set.Ioo lo upper) := by
    let a := (lo + y) / 2
    let b := (y + upper) / 2
    have ha : a ∈ Set.Ioo lo upper := ⟨by dsimp [a]; linarith only [hy.1], by dsimp [a]; linarith only [hy.1, hy.2]⟩
    have hb : b ∈ Set.Ioo lo upper := ⟨by dsimp [b]; linarith only [hy.1, hy.2], by dsimp [b]; linarith only [hy.2]⟩
    have hMiddle : y ∈ Set.Ioo a b := ⟨by dsimp [a]; linarith only [hy.1], by dsimp [b]; linarith only [hy.2]⟩
    have hOrdinary := upperBridge_ordinary_inside lift hX L R hSep left right h.left_mem h.right_mem a b y hMiddle
      (h.pair_at a (hFixed a ha)) (h.pair_at b (hFixed b hb)) hTurn
    exact ordinaryBridge_parent_domains lift hX L R hSep left right h.left_mem h.right_mem y (h.pair_at y (hFixed y hy)) hOrdinary
  exact ⟨fun y hy => (hBoth y hy).1, fun y hy => (hBoth y hy).2⟩

private theorem upperQuietDomain_constant (S T : Set Lift) (hSub : S ⊆ T) (u : Lift) (lo upper : ℝ) (hSpan : lo < upper)
    (hChild : Set.Ioo lo upper ⊆ upperOrdinateDomain S u ∨ Disjoint (Set.Ioo lo upper) (upperOrdinateDomain S u))
    (hSame : ∀ a b : Point, a.2 ∈ Set.Ioo lo upper → b.2 ∈ Set.Ioo lo upper → StrictSupport S u a → StrictSupport S u b →
      (StrictSupport T u a ↔ StrictSupport T u b)) :
    Set.Ioo lo upper ⊆ upperOrdinateDomain T u ∨ Disjoint (Set.Ioo lo upper) (upperOrdinateDomain T u) := by
  have hChildStrict (q : Point) (hq : StrictSupport T u q) : StrictSupport S u q := fun w hw hNe => hq w (hSub hw) hNe
  rcases hChild with hAll | hNone
  · let middle := (lo + upper) / 2
    have hMiddle : middle ∈ Set.Ioo lo upper := ⟨by dsimp [middle]; linarith, by dsimp [middle]; linarith⟩
    obtain ⟨x, hx⟩ := hAll hMiddle
    by_cases hKeep : StrictSupport T u (x, middle)
    · refine Or.inl fun y hy => ?_
      obtain ⟨z, hz⟩ := hAll hy
      exact ⟨z, (hSame (x, middle) (z, y) hMiddle hy hx hz).mp hKeep⟩
    · refine Or.inr (Set.disjoint_left.mpr fun y hy ⟨z, hz⟩ => ?_)
      exact hKeep ((hSame (x, middle) (z, y) hMiddle hy hx (hChildStrict (z, y) hz)).mpr hz)
  · refine Or.inr (Set.disjoint_left.mpr fun y hy ⟨x, hx⟩ => ?_)
    exact Set.disjoint_left.mp hNone hy ⟨x, hChildStrict (x, y) hx⟩

theorem UpperMarkerStrip.left_domain_constant {n : Nat} {lift : Fin n → Lift} {L R : Finset (Fin n)}
    {bridge : ℝ → SpatialBridge (Fin n)} {owner left right : Fin n} {lo upper : ℝ}
    (h : UpperMarkerStrip lift L R bridge owner left right lo upper)
    (hX : StrictMono fun v => (lift v).1.1) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r) (hOwner : owner ∈ L) (hSpan : lo < upper)
    (hChild : Set.Ioo lo upper ⊆ upperOrdinateDomain (lift '' (L : Set (Fin n))) (lift owner) ∨
      Disjoint (Set.Ioo lo upper) (upperOrdinateDomain (lift '' (L : Set (Fin n))) (lift owner)))
    (hTurn : ∀ w ∈ L ∪ R, w ≠ left → w ≠ right → orient (lift left).1 (lift right).1 (lift w).1 ≠ 0) :
    let domain := upperOrdinateDomain (lift '' (↑(L ∪ R) : Set (Fin n))) (lift owner)
    Set.Ioo lo upper ⊆ domain ∨ Disjoint (Set.Ioo lo upper) domain := by
  by_cases he : owner = left
  · subst owner
    exact Or.inl (h.constant_contact_domain hX hSep (h.contact_left hSep) hTurn).1
  · have hSub : lift '' (L : Set (Fin n)) ⊆ lift '' (↑(L ∪ R) : Set (Fin n)) := by
      rintro _ ⟨i, hi, rfl⟩
      exact ⟨i, Finset.mem_union_left _ hi, rfl⟩
    have hConvex : Convex ℝ {q : Point | q.2 ∈ Set.Ioo lo upper} :=
      (convex_Ioo lo upper).linear_preimage (LinearMap.snd ℝ ℝ ℝ)
    exact upperQuietDomain_constant _ _ hSub (lift owner) lo upper hSpan hChild
      (upperLeft_seamGap lift hX L R hSep bridge h.valid owner hOwner _ hConvex (fun q hq => h.quiet_left hSep hOwner he q.2 hq))

theorem UpperMarkerStrip.right_domain_constant {n : Nat} {lift : Fin n → Lift} {L R : Finset (Fin n)}
    {bridge : ℝ → SpatialBridge (Fin n)} {owner left right : Fin n} {lo upper : ℝ}
    (h : UpperMarkerStrip lift L R bridge owner left right lo upper)
    (hX : StrictMono fun v => (lift v).1.1) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r) (hOwner : owner ∈ R) (hSpan : lo < upper)
    (hChild : Set.Ioo lo upper ⊆ upperOrdinateDomain (lift '' (R : Set (Fin n))) (lift owner) ∨
      Disjoint (Set.Ioo lo upper) (upperOrdinateDomain (lift '' (R : Set (Fin n))) (lift owner)))
    (hTurn : ∀ w ∈ L ∪ R, w ≠ left → w ≠ right → orient (lift left).1 (lift right).1 (lift w).1 ≠ 0) :
    let domain := upperOrdinateDomain (lift '' (↑(L ∪ R) : Set (Fin n))) (lift owner)
    Set.Ioo lo upper ⊆ domain ∨ Disjoint (Set.Ioo lo upper) domain := by
  by_cases he : owner = right
  · subst owner
    exact Or.inl (h.constant_contact_domain hX hSep (h.contact_right hSep) hTurn).2
  · have hSub : lift '' (R : Set (Fin n)) ⊆ lift '' (↑(L ∪ R) : Set (Fin n)) := by
      rintro _ ⟨i, hi, rfl⟩
      exact ⟨i, Finset.mem_union_right _ hi, rfl⟩
    have hConvex : Convex ℝ {q : Point | q.2 ∈ Set.Ioo lo upper} :=
      (convex_Ioo lo upper).linear_preimage (LinearMap.snd ℝ ℝ ℝ)
    exact upperQuietDomain_constant _ _ hSub (lift owner) lo upper hSpan hChild
      (fun a b ha hb hA hB => upperRight_seamGap lift hX L R hSep bridge h.valid owner hOwner _ hConvex
        (fun q hq => h.quiet_right hSep hOwner he q.2 hq) a b ha hb hA hB)

theorem UpperMarkerStrip.domain_constant {n : Nat} {lift : Fin n → Lift} {L R : Finset (Fin n)}
    {bridge : ℝ → SpatialBridge (Fin n)} {owner left right : Fin n} {lo upper : ℝ}
    (h : UpperMarkerStrip lift L R bridge owner left right lo upper)
    (hX : StrictMono fun v => (lift v).1.1) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r) (hOwner : owner ∈ L ∪ R) (hSpan : lo < upper)
    (rows : Array (BoundaryCursorData (Fin n))) (leftCaps rightCaps : List (UpperMergeMarker n))
    (hCapLeft : UpperChildCapTape lift L rows leftCaps) (hCapRight : UpperChildCapTape lift R rows rightCaps)
    (hNoLeft : ∀ y ∈ Set.Ioo lo upper, (⟨y, .childCap owner⟩ : UpperMergeMarker n) ∉ leftCaps)
    (hNoRight : ∀ y ∈ Set.Ioo lo upper, (⟨y, .childCap owner⟩ : UpperMergeMarker n) ∉ rightCaps)
    (hTurn : ∀ w ∈ L ∪ R, w ≠ left → w ≠ right → orient (lift left).1 (lift right).1 (lift w).1 ≠ 0) :
    let domain := upperOrdinateDomain (lift '' (↑(L ∪ R) : Set (Fin n))) (lift owner)
    Set.Ioo lo upper ⊆ domain ∨ Disjoint (Set.Ioo lo upper) domain := by
  rcases Finset.mem_union.mp hOwner with hLeft | hRight
  · exact h.left_domain_constant hX hSep hLeft hSpan (hCapLeft.domain_gap lift L rows leftCaps owner hLeft lo upper hNoLeft) hTurn
  · exact h.right_domain_constant hX hSep hRight hSpan (hCapRight.domain_gap lift R rows rightCaps owner hRight lo upper hNoRight) hTurn

end ConvexLean.AreaEnvelope
