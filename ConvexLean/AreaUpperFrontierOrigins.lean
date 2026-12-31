import ConvexLean.AreaUpperContactDomain
import ConvexLean.AreaUpperCapOrigins
import ConvexLean.AreaUpperSampleReplay

/-! A strict-domain frontier cannot lie inside an owner window of the
actual tape. Every such frontier is therefore an addressed request. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped Classical

private theorem upperTape_window_without_touch {n : Nat} (tape : List (UpperMergeMarker n)) (i : Fin n) (y : ℝ)
    (hSorted : tape.Pairwise (fun a b => a.ordinate ≤ b.ordinate))
    (hNo : ∀ m ∈ tape, m.ordinate = y → ¬m.job.mentions i) :
    (∃ upper > y, ∀ m ∈ tape, m.ordinate < upper → ¬m.job.mentions i) ∨
      ∃ before marker after upper, tape = (before ++ [marker]) ++ after ∧ marker.ordinate < y ∧ y < upper ∧
        ∀ m ∈ tape, m.ordinate ∈ Set.Ioo marker.ordinate upper → ¬m.job.mentions i := by
  obtain ⟨stop, hStop, hClear⟩ := upperTape_clear_right tape y hSorted
  let probe := (y + stop) / 2
  have hProbe : probe ∈ Set.Ioo y stop := ⟨by dsimp [probe]; linarith only [hStop], by dsimp [probe]; linarith only [hStop]⟩
  have hOrdinary (m : UpperMergeMarker n) (hm : m ∈ tape) : m.ordinate ≠ probe := fun he => hClear m hm (he.symm ▸ hProbe)
  rcases upperTape_owner_window tape i probe hSorted hOrdinary with hInitial | hLater
  · obtain ⟨upper, hUpper, hBefore⟩ := hInitial
    exact Or.inl ⟨upper, hProbe.1.trans hUpper, hBefore⟩
  · obtain ⟨before, marker, quiet, after, upper, hTape, hLo, hHi, hMark, _, _, _, hGap⟩ := hLater
    have hMem : marker ∈ tape := by rw [hTape]; simp
    have hTime : marker.ordinate < y := by
      rcases lt_trichotomy marker.ordinate y with hBefore | he | hAfter
      · exact hBefore
      · exact (hNo marker hMem he hMark).elim
      · exact (hClear marker hMem ⟨hAfter, hLo.trans hProbe.2⟩).elim
    refine Or.inr ⟨before, marker, quiet ++ after, upper, ?_, hTime, hProbe.1.trans hHi, hGap⟩
    simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using hTape

private theorem no_frontier_in_constant_window (D : Set ℝ) (hOpen : IsOpen D) (lo upper y : ℝ)
    (hy : y ∈ Set.Ioo lo upper) (hConst : Set.Ioo lo upper ⊆ D ∨ Disjoint (Set.Ioo lo upper) D) : y ∉ frontier D := by
  intro hF
  rcases hConst with hAll | hNone
  · exact hF.2 (hOpen.interior_eq.symm ▸ hAll hy)
  · obtain ⟨z, hz, hD⟩ := mem_closure_iff_nhds.mp hF.1 (Set.Ioo lo upper) (isOpen_Ioo.mem_nhds hy)
    exact Set.disjoint_left.mp hNone hz hD

set_option maxHeartbeats 950000 in
theorem assembledUpperRows_frontier_requested {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (sites : List (Fin n)) (L R : Finset (Fin n)) (hSet : sites.toFinset = L ∪ R) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r)
    (hTurn : ∀ a b w, a ∈ L → b ∈ R → w ∈ L ∪ R → w ≠ a → w ≠ b → orient (lift a).1 (lift b).1 (lift w).1 ≠ 0)
    (rows : Array (BoundaryCursorData (Fin n))) (leftCaps rightCaps : List (UpperMergeMarker n))
    (hCapLeft : UpperChildCapTape lift L rows leftCaps) (hCapRight : UpperChildCapTape lift R rows rightCaps)
    (seam : FullUpperSweep n) (hChain : BridgeChain seam.sweep.segments seam.seed.ordinate) (last : BridgeSegment n)
    (hLast : seam.sweep.segments.getLast? = some last) (hEnd : last.top = none)
    (hValid : ∀ t, SpatialBridge.Valid lift t sites L R (some (fullUpperBridgeAt lift seam t)))
    (i : Fin n) (hi : i ∈ L ∪ R) (y : ℝ)
    (hFrontier : y ∈ frontier (upperOrdinateDomain (lift '' (↑(L ∪ R) : Set (Fin n))) (lift i))) :
    let switches := (seamSwitchMarkers seam.seed.left seam.seed.right seam.sweep.segments).out
    let tape := (prepareUpperMergeTape leftCaps rightCaps switches).out
    ∃ marker ∈ tape, marker.ordinate = y ∧ marker.job.mentions i := by
  let switches := (seamSwitchMarkers seam.seed.left seam.seed.right seam.sweep.segments).out
  let tape := (prepareUpperMergeTape leftCaps rightCaps switches).out
  let caps := (mergeUpperMarkers leftCaps rightCaps).out
  let S := lift '' (↑(L ∪ R) : Set (Fin n))
  let D := upperOrdinateDomain S (lift i)
  have hOpen : IsOpen D := upperOrdinateDomain_open ((Finset.finite_toSet (L ∪ R)).image lift) (lift i)
  have hSwitchOrd := (seamSwitchMarkers_verified seam.sweep.segments seam.seed.ordinate hChain seam.seed.left seam.seed.right).1
  obtain ⟨hTapeOrd, hMember, _, _⟩ := prepareUpperMergeTape_verified leftCaps rightCaps switches hCapLeft.sorted
    hCapRight.sorted hSwitchOrd
  obtain ⟨hCapsOrd, hCapsMem, _, _⟩ := mergeUpperMarkers_verified leftCaps rightCaps hCapLeft.sorted hCapRight.sorted
  have hCaps (m : UpperMergeMarker n) (hm : m ∈ caps) : m.job.isSeam = false := by
    rcases (hCapsMem m).mp hm with hm | hm
    · obtain ⟨owner, _, hJob⟩ := hCapLeft.owners m hm
      simp [hJob, UpperMergeJob.isSeam]
    · obtain ⟨owner, _, hJob⟩ := hCapRight.owners m hm
      simp [hJob, UpperMergeJob.isSeam]
  have hContr (lo upper : ℝ) (left right : Fin n) (hLo : lo < y) (hHi : y < upper)
      (hGap : ∀ m ∈ tape, m.ordinate ∈ Set.Ioo lo upper → ¬m.job.mentions i)
      (hPair : ∃ radius > 0, ∀ t ∈ Set.Ioo lo (lo + radius),
        ((fullUpperBridgeAt lift seam t).left, (fullUpperBridgeAt lift seam t).right) = (left, right)) : False := by
    have hStrip := fullUpperBridge_markerStrip lift hX sites L R hSet hSep seam hChain last hLast hEnd hValid hTurn i
      left right lo upper (hLo.trans hHi) (fun m hm hY => hGap m ((hMember m).mpr (Or.inr (Or.inr hm))) hY) hPair
    have hNoLeft (t : ℝ) (ht : t ∈ Set.Ioo lo upper) : (⟨t, .childCap i⟩ : UpperMergeMarker n) ∉ leftCaps := by
      intro hm
      exact hGap _ ((hMember _).mpr (Or.inl hm)) ht rfl
    have hNoRight (t : ℝ) (ht : t ∈ Set.Ioo lo upper) : (⟨t, .childCap i⟩ : UpperMergeMarker n) ∉ rightCaps := by
      intro hm
      exact hGap _ ((hMember _).mpr (Or.inr (Or.inl hm))) ht rfl
    have hConst := hStrip.domain_constant hX hSep hi (hLo.trans hHi) rows leftCaps rightCaps hCapLeft hCapRight hNoLeft hNoRight
      (fun w hw hnL hnR => hTurn left right w hStrip.left_mem hStrip.right_mem hw hnL hnR)
    exact no_frontier_in_constant_window D hOpen lo upper y ⟨hLo, hHi⟩ hConst hFrontier
  dsimp only
  change ∃ marker ∈ tape, marker.ordinate = y ∧ marker.job.mentions i
  by_contra hNo
  have hNoAt (m : UpperMergeMarker n) (hm : m ∈ tape) (he : m.ordinate = y) : ¬m.job.mentions i :=
    fun hMentions => hNo ⟨m, hm, he, hMentions⟩
  rcases upperTape_window_without_touch tape i y hTapeOrd hNoAt with hNegative | hFinite
  · obtain ⟨upper, hUpper, hGap⟩ := hNegative
    let lo := min y seam.seed.ordinate - 1
    have hBefore : lo < min y seam.seed.ordinate := by dsimp [lo]; linarith
    have hSeed : lo < seam.seed.ordinate := hBefore.trans_le (min_le_right _ _)
    apply hContr lo upper seam.seed.left seam.seed.right (hBefore.trans_le (min_le_left _ _)) hUpper (fun m hm ht => hGap m hm ht.2)
    refine ⟨seam.seed.ordinate - lo, sub_pos.mpr hSeed, fun t ht => ?_⟩
    have hTime : t ≤ seam.seed.ordinate := by linarith only [ht.2]
    simp [fullUpperBridgeAt, hTime]
  · obtain ⟨before, marker, after, upper, hTape, hLo, hHi, hGap⟩ := hFinite
    let pair := marker.job.outgoingPair (logicalOutgoingPair before (seam.seed.left, seam.seed.right))
    exact hContr marker.ordinate upper pair.1 pair.2 hLo hHi hGap
      (physicalUpperMarker_pair_near lift seam hChain last hLast hEnd caps before after marker hCaps hCapsOrd hTape)

end ConvexLean.AreaEnvelope
