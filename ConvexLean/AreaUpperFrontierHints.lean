import ConvexLean.AreaBoundaryDomainCaps
import ConvexLean.AreaUpperCapRootHints
import ConvexLean.AreaUpperSampleSelection

/-! A lower strict-domain frontier is the crossing in the first
stored piece, and an upper frontier is the crossing in the last. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open AreaBuckets (StrictSupport)

private theorem boundaryPiece_frontier_root {V : Type*} (lift : V → Lift) (hLift : Function.Injective lift)
    (S : Set Lift) (hFinite : S.Finite) (owner : V) (hOwner : lift owner ∈ S)
    (hSlope : Set.InjOn (fun w : Lift => w.1.1) S) (p : BoundaryPiece V) (window : Set ℝ) (hOpen : IsOpen window)
    (y sample x : ℝ) (hy : y ∈ window) (hFrontier : y ∈ frontier (upperOrdinateDomain S (lift owner)))
    (hSlice : ∀ t ∈ window, BoundarySlice lift S owner p t) (hEnd : WithinEnd p.endsAt y)
    (hSample : BoundarySlice lift S owner p sample) (hStrict : StrictSupport S (lift owner) (x, sample)) :
    upperCapRootHint p = some y := by
  let D := upperOrdinateDomain S (lift owner)
  have hDomainOpen : IsOpen D := upperOrdinateDomain_open hFinite (lift owner)
  have hNot : y ∉ D := fun h => hFrontier.2 (hDomainOpen.interior_eq.symm ▸ h)
  have hWeak : ∃ x, p.allows y x := by
    cases hw : p.west with
    | none =>
      cases he : p.east with
      | none => exact ⟨0, hEnd, by simp [BoundaryPiece.westAllows, hw], by simp [BoundaryPiece.eastAllows, he]⟩
      | some east => exact ⟨east.line.eval y, hEnd, by simp [BoundaryPiece.westAllows, hw], by simp [BoundaryPiece.eastAllows, he]⟩
    | some west =>
      cases he : p.east with
      | none => exact ⟨west.line.eval y, hEnd, by simp [BoundaryPiece.westAllows, hw], by simp [BoundaryPiece.eastAllows, he]⟩
      | some east =>
        refine ⟨west.line.eval y, hEnd, by simp [BoundaryPiece.westAllows, hw], ?_⟩
        simp only [BoundaryPiece.eastAllows, he]
        by_contra! hBad
        have hCont (line : AffineLine) : Continuous line.eval := by unfold AffineLine.eval; fun_prop
        let away := window ∩ {t : ℝ | east.line.eval t < west.line.eval t}
        have hAway : IsOpen away := hOpen.inter (isOpen_lt (hCont east.line) (hCont west.line))
        obtain ⟨t, ht, hDomain⟩ := mem_closure_iff_nhds.mp hFrontier.1 away (hAway.mem_nhds ⟨hy, hBad⟩)
        obtain ⟨z, hStrictZ⟩ := hDomain
        have hWeakZ : p.allows t z := (hSlice t ht.1).exactAt z |>.mpr (by
          intro w hw'
          rcases eq_or_ne w (lift owner) with rfl | hNe
          · exact le_rfl
          · exact (hStrictZ w hw' hNe).le)
        exact boundary_disjoint_bounds p west east hw he z t ht.2 hWeakZ
  obtain ⟨xy, hAt⟩ := hWeak
  obtain ⟨west, east, hw, he, hMeet⟩ := boundarySlice_no_strict_meets lift S owner hOwner hSlope p y xy (hSlice y hy) hAt
    (fun z h => hNot ⟨z, h⟩)
  have hRoom := hSample.strictAllows_of_support lift hLift hStrict
  have hWidth := (hRoom.2.1 west hw).trans (hRoom.2.2 east he)
  have hDiff : east.line.slope ≠ west.line.slope := by
    intro hEq
    unfold AffineLine.eval at hMeet hWidth
    rw [hEq] at hMeet hWidth
    linarith only [hMeet, hWidth]
  exact upperCapRootHint_of_meeting p west east hw he y hDiff hMeet

private theorem frontier_before_every_strict (D : Set ℝ) (hConvex : Convex ℝ D) (hOpen : IsOpen D)
    {y sample : ℝ} (hy : y ∈ frontier D) (hSample : sample ∈ D) (hBefore : y < sample) : ∀ t ∈ D, y < t := by
  intro t ht
  by_contra! he
  exact hy.2 (hOpen.interior_eq.symm ▸ hConvex.ordConnected.out ht hSample ⟨he, hBefore.le⟩)

private theorem frontier_after_every_strict (D : Set ℝ) (hConvex : Convex ℝ D) (hOpen : IsOpen D)
    {y sample : ℝ} (hy : y ∈ frontier D) (hSample : sample ∈ D) (hAfter : sample < y) : ∀ t ∈ D, t < y := by
  intro t ht
  by_contra! he
  exact hy.2 (hOpen.interior_eq.symm ▸ hConvex.ordConnected.out hSample ht ⟨hAfter.le, he⟩)

theorem sampledClosedRow_frontier_hints {n : Nat} (lift : Fin n → Lift) (hX : Function.Injective fun v => (lift v).1.1)
    (block : Finset (Fin n)) (rows : Array (BoundaryCursorData (Fin n))) (hClosed : ClosedUpperBoundaryDirectory lift block rows)
    (i : Fin n) (hi : i ∈ block) (good : ℝ → Prop)
    (hGood : ∀ y, good y → ∃ x, StrictSupport (lift '' (block : Set (Fin n))) (lift i) (x, y)) :
    let pieces := (rows.getD i.val (emptyBoundaryCursor _)).remaining
    (∀ before p after, pieces = before ++ p :: after → ∀ q ∈ before, ∃ cap, q.endsAt = some cap) →
    (∀ p, pieces.getLast? = some p → p.endsAt = none) →
    pieces ≠ [] → UpperReversedSamples good pieces.reverse →
    ∀ y ∈ frontier (upperOrdinateDomain (lift '' (block : Set (Fin n))) (lift i)),
      pieces.head?.bind upperCapRootHint = some y ∨ pieces.getLast?.bind upperCapRootHint = some y := by
  let row := rows.getD i.val (emptyBoundaryCursor _)
  let pieces := row.remaining
  let S := lift '' (block : Set (Fin n))
  let D := upperOrdinateDomain S (lift i)
  dsimp only
  intro hCaps hLast hNonempty hSamples y hy
  have hOrder : pieces.Pairwise BoundaryPiece.endsBefore := hClosed.order i hi
  have hFinite : S.Finite := (Finset.finite_toSet block).image lift
  have hOpen : IsOpen D := upperOrdinateDomain_open hFinite (lift i)
  have hConvex : Convex ℝ D := upperOrdinateDomain_convex S (lift i)
  have hLift : Function.Injective lift := fun _ _ he => hX (congrArg (fun w : Lift => w.1.1) he)
  have hSlope : Set.InjOn (fun w : Lift => w.1.1) S := by
    rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩ he
    exact congrArg lift (hX he)
  have hSlice (before after : List (BoundaryPiece (Fin n))) (p : BoundaryPiece (Fin n)) (he : pieces = before ++ p :: after)
      (t : ℝ) (hLo : StrictlyAfterCap (before.getLast?.bind BoundaryPiece.endsAt) t) (hHi : StrictlyBeforeCap p.endsAt t) :
      WithinEnd p.endsAt t ∧ BoundarySlice lift S i p t := by
    have hPrefix : before.Pairwise BoundaryPiece.endsBefore := (List.pairwise_append.mp (he ▸ hOrder)).1
    have hRead := advanceBoundary_select_interval before after p t hPrefix (hCaps before p after he) hLo hHi
    have hRemain : (boundaryCursorAt rows t i).remaining = (advanceBoundary t pieces).out :=
      (advanceBoundaryWithPrevious_remaining t row.remaining row.previous).1
    have hHead : (boundaryCursorAt rows t i).remaining.head? = some p := by rwa [hRemain, he]
    have hEnd := boundaryCursorAt_head_end rows i t p hHead
    exact ⟨hEnd, hClosed.closed i hi t p hHead t le_rfl hEnd⟩
  obtain ⟨first, tail, hFirst⟩ := List.exists_cons_of_ne_nil hNonempty
  obtain ⟨a, ha, _, hCapA⟩ := upperReversedSamples_at_forward good [] tail first (hFirst ▸ hSamples)
  obtain ⟨xA, hxA⟩ := hGood a ha
  have hAtA := hSlice [] tail first hFirst a (by simp [StrictlyAfterCap]) hCapA
  have hNe : y ≠ a := fun he => hy.2 (hOpen.interior_eq.symm ▸ (he.symm ▸ (show a ∈ D from ⟨xA, hxA⟩)))
  rcases lt_or_gt_of_ne hNe with hBefore | hAfter
  · have hFirstHint := boundaryPiece_frontier_root lift hLift S hFinite i ⟨i, hi, rfl⟩ hSlope first (Set.Iio a) isOpen_Iio
      y a xA hBefore hy
      (fun t ht => (hSlice [] tail first hFirst t (by simp [StrictlyAfterCap]) (fun c hc => ht.trans (hCapA c hc))).2)
      (hSlice [] tail first hFirst y (by simp [StrictlyAfterCap]) (fun c hc => hBefore.trans (hCapA c hc))).1 hAtA.2 hxA
    exact Or.inl (by simpa only [hFirst, List.head?_cons, Option.bind_some] using hFirstHint)
  · have hEvery := frontier_after_every_strict D hConvex hOpen hy (show a ∈ D from ⟨xA, hxA⟩) hAfter
    have hSome : ∃ p, pieces.getLast? = some p := by
      cases he : pieces.getLast? with
      | none => exact (hNonempty (List.getLast?_eq_none_iff.mp he)).elim
      | some p => exact ⟨p, rfl⟩
    obtain ⟨last, hGet⟩ := hSome
    obtain ⟨before, hBeforeLast⟩ := List.getLast?_eq_some_iff.mp hGet
    have hEnd : last.endsAt = none := hLast last hGet
    obtain ⟨b, hb, hBeginB, hCapB⟩ := upperReversedSamples_at_forward good before [] last (hBeforeLast ▸ hSamples)
    obtain ⟨xB, hxB⟩ := hGood b hb
    have hAbove : b < y := hEvery b ⟨xB, hxB⟩
    have hLastHint := boundaryPiece_frontier_root lift hLift S hFinite i ⟨i, hi, rfl⟩ hSlope last (Set.Ioi b) isOpen_Ioi
      y b xB hAbove hy
      (fun t ht => (hSlice before [] last hBeforeLast t (fun c hc => (hBeginB c hc).trans ht) (by simp [StrictlyBeforeCap, hEnd])).2)
      (by simp [WithinEnd, hEnd]) (hSlice before [] last hBeforeLast b hBeginB hCapB).2 hxB
    apply Or.inr
    change pieces.getLast?.bind upperCapRootHint = some y
    simpa only [hGet, Option.bind_some] using hLastHint

end ConvexLean.AreaEnvelope
