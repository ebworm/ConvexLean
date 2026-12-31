import ConvexLean.AreaBridgeContinuity
import ConvexLean.AreaMergedWitnesses
import ConvexLean.AreaSeamGap

/-! On an ordinate strip that contains no contact of a child site, the
decision to preserve or discard its strict cell is constant. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open AreaBuckets (StrictSupport)

theorem upperLeft_seamGap {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (L R : Finset (Fin n)) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r)
    (bridge : ℝ → SpatialBridge (Fin n))
    (hValid : ∀ y, (bridge y).left ∈ L ∧ (bridge y).right ∈ R ∧
      value ((bridge y).abscissa, y) (lift (bridge y).left) = value ((bridge y).abscissa, y) (lift (bridge y).right) ∧
      ∀ w ∈ L ∪ R, value ((bridge y).abscissa, y) (lift w) ≤ value ((bridge y).abscissa, y) (lift (bridge y).left))
    (owner : Fin n) (hOwner : owner ∈ L) (strip : Set Point) (hStrip : Convex ℝ strip)
    (hNoContact : ∀ q ∈ strip, (bridge q.2).left ≠ owner)
    (a b : Point) (ha : a ∈ strip) (hb : b ∈ strip)
    (hA : StrictSupport (lift '' (L : Set (Fin n))) (lift owner) a)
    (hB : StrictSupport (lift '' (L : Set (Fin n))) (lift owner) b) :
    StrictSupport (lift '' (↑(L ∪ R) : Set (Fin n))) (lift owner) a ↔
      StrictSupport (lift '' (↑(L ∪ R) : Set (Fin n))) (lift owner) b := by
  have hLift : Function.Injective lift := fun _ _ he => hX.injective (congrArg (fun z : Lift => z.1.1) he)
  have hContinuous := spatialBridge_abscissa_continuous lift hX L R hSep bridge hValid
  have hNoTie (q : Point) (hq : q ∈ strip) (hStrict : StrictSupport (lift '' (L : Set (Fin n))) (lift owner) q) :
      q.1 ≠ (bridge q.2).abscissa := by
    intro he
    obtain ⟨hLeft, _, _, hMax⟩ := hValid q.2
    have hLt := hStrict (lift (bridge q.2).left) ⟨(bridge q.2).left, hLeft, rfl⟩ (fun h => hNoContact q hq (hLift h))
    have hEq : ((bridge q.2).abscissa, q.2) = q := Prod.ext he.symm rfl
    exact hLt.not_ge (by simpa only [hEq] using hMax owner (Finset.mem_union_left _ hOwner))
  have hSide := strictSupport_sameSeamSide _ (lift owner) strip hStrip (fun y => (bridge y).abscissa)
    hContinuous hNoTie a b ha hb hA hB
  have hAt (q : Point) (hStrict : StrictSupport (lift '' (L : Set (Fin n))) (lift owner) q) :
      StrictSupport (lift '' (↑(L ∪ R) : Set (Fin n))) (lift owner) q ↔ q.1 < (bridge q.2).abscissa := by
    obtain ⟨hLeft, hRight, hTie, hMax⟩ := hValid q.2
    have hLocal (w : Fin n) (hw : w ∈ L) (hNe : w ≠ owner) : value q (lift w) < value q (lift owner) :=
      hStrict _ ⟨w, hw, rfl⟩ (fun h => hNe (hLift h))
    have hEq := mergedStrict_left_at lift hX q.2 L R hSep (bridge q.2) hLeft hRight hTie hMax owner hOwner q.1 hLocal
    constructor
    · intro h
      exact hEq.mp (fun w hw hn => h _ ⟨w, hw, rfl⟩ (fun he => hn (hLift he)))
    · intro h w hw hn
      obtain ⟨i, hi, rfl⟩ := hw
      exact hEq.mpr h i hi (fun he => hn (congrArg lift he))
  exact (hAt a hA).trans (hSide.trans (hAt b hB).symm)

theorem upperRight_seamGap {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (L R : Finset (Fin n)) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r)
    (bridge : ℝ → SpatialBridge (Fin n))
    (hValid : ∀ y, (bridge y).left ∈ L ∧ (bridge y).right ∈ R ∧
      value ((bridge y).abscissa, y) (lift (bridge y).left) = value ((bridge y).abscissa, y) (lift (bridge y).right) ∧
      ∀ w ∈ L ∪ R, value ((bridge y).abscissa, y) (lift w) ≤ value ((bridge y).abscissa, y) (lift (bridge y).left))
    (owner : Fin n) (hOwner : owner ∈ R) (strip : Set Point) (hStrip : Convex ℝ strip)
    (hNoContact : ∀ q ∈ strip, (bridge q.2).right ≠ owner)
    (a b : Point) (ha : a ∈ strip) (hb : b ∈ strip)
    (hA : StrictSupport (lift '' (R : Set (Fin n))) (lift owner) a)
    (hB : StrictSupport (lift '' (R : Set (Fin n))) (lift owner) b) :
    StrictSupport (lift '' (↑(L ∪ R) : Set (Fin n))) (lift owner) a ↔
      StrictSupport (lift '' (↑(L ∪ R) : Set (Fin n))) (lift owner) b := by
  have hLift : Function.Injective lift := fun _ _ he => hX.injective (congrArg (fun z : Lift => z.1.1) he)
  have hContinuous := spatialBridge_abscissa_continuous lift hX L R hSep bridge hValid
  have hNoTie (q : Point) (hq : q ∈ strip) (hStrict : StrictSupport (lift '' (R : Set (Fin n))) (lift owner) q) :
      q.1 ≠ (bridge q.2).abscissa := by
    intro he
    obtain ⟨_, hRight, hTie, hMax⟩ := hValid q.2
    have hLt := hStrict (lift (bridge q.2).right) ⟨(bridge q.2).right, hRight, rfl⟩ (fun h => hNoContact q hq (hLift h))
    have hEq : ((bridge q.2).abscissa, q.2) = q := Prod.ext he.symm rfl
    exact hLt.not_ge (by simpa only [hEq] using (hMax owner (Finset.mem_union_right _ hOwner)).trans_eq hTie)
  have hNeg := (strictSupport_sameSeamSide _ (lift owner) strip hStrip (fun y => (bridge y).abscissa)
    hContinuous hNoTie a b ha hb hA hB).not
  have hSide : (bridge a.2).abscissa < a.1 ↔ (bridge b.2).abscissa < b.1 := by
    rw [not_lt, not_lt] at hNeg
    exact ⟨fun h => (hNeg.mp h.le).lt_of_ne (hNoTie b hb hB).symm,
      fun h => (hNeg.mpr h.le).lt_of_ne (hNoTie a ha hA).symm⟩
  have hAt (q : Point) (hStrict : StrictSupport (lift '' (R : Set (Fin n))) (lift owner) q) :
      StrictSupport (lift '' (↑(L ∪ R) : Set (Fin n))) (lift owner) q ↔ (bridge q.2).abscissa < q.1 := by
    obtain ⟨hLeft, hRight, hTie, hMax⟩ := hValid q.2
    have hLocal (w : Fin n) (hw : w ∈ R) (hNe : w ≠ owner) : value q (lift w) < value q (lift owner) :=
      hStrict _ ⟨w, hw, rfl⟩ (fun h => hNe (hLift h))
    have hEq := mergedStrict_right_at lift hX q.2 L R hSep (bridge q.2) hLeft hRight hTie hMax owner hOwner q.1 hLocal
    constructor
    · intro h
      exact hEq.mp (fun w hw hn => h _ ⟨w, hw, rfl⟩ (fun he => hn (hLift he)))
    · intro h w hw hn
      obtain ⟨i, hi, rfl⟩ := hw
      exact hEq.mpr h i hi (fun he => hn (congrArg lift he))
  exact (hAt a hA).trans (hSide.trans (hAt b hB).symm)

end ConvexLean.AreaEnvelope
