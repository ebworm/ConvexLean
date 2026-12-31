import ConvexLean.AreaUpperSegmentPair

/-! The physical pair at any job in the merged tape is the bridge
pair valid immediately after that job's ordinate. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped Classical

theorem logicalOutgoingPair_append {n : Nat} (first rest : List (UpperMergeMarker n)) (initial : Fin n × Fin n) :
    logicalOutgoingPair (first ++ rest) initial = logicalOutgoingPair rest (logicalOutgoingPair first initial) := by
  induction first generalizing initial with
  | nil => rfl
  | cons m tail ih => exact ih (m.job.outgoingPair initial)

private theorem filteredSeams_pairwise {n : Nat} (tape : List (UpperMergeMarker n))
    (h : (tape.filter (fun m => m.job.isSeam)).Pairwise (fun a b => a.ordinate < b.ordinate)) :
    tape.Pairwise (fun a b => a.job.isSeam = true → b.job.isSeam = true → a.ordinate < b.ordinate) := by
  induction tape with
  | nil => simp
  | cons m tail ih =>
    by_cases he : m.job.isSeam = true
    · simp only [List.filter_cons, ite_eq_left he] at h
      obtain ⟨hHead, hTail⟩ := List.pairwise_cons.mp h
      exact List.pairwise_cons.mpr ⟨fun b hb _ hB => hHead b (List.mem_filter.mpr ⟨hb, hB⟩), ih hTail⟩
    · simp only [List.filter_cons, ite_eq_right he] at h
      exact List.pairwise_cons.mpr ⟨fun b hb hM _ => (he hM).elim, ih h⟩

theorem logicalOutgoingPair_at_marker {n : Nat} (seam caps before after : List (UpperMergeMarker n))
    (marker : UpperMergeMarker n) (hTape : (mergeUpperMarkers seam caps).out = (before ++ [marker]) ++ after)
    (hSeam : ∀ m ∈ seam, m.job.isSeam = true) (hCaps : ∀ m ∈ caps, m.job.isSeam = false)
    (hSeamOrd : seam.Pairwise (fun a b => a.ordinate < b.ordinate))
    (hCapsOrd : caps.Pairwise (fun a b => a.ordinate ≤ b.ordinate)) (initial : Fin n × Fin n) :
    marker.job.outgoingPair (logicalOutgoingPair before initial) =
      logicalOutgoingPair (upperTapeBefore seam marker.ordinate) initial := by
  let tape := (mergeUpperMarkers seam caps).out
  let throughMarker := before ++ [marker]
  have hWeak : seam.Pairwise (fun a b => a.ordinate ≤ b.ordinate) := hSeamOrd.imp (fun h => h.le)
  have hSort := (mergeUpperMarkers_verified seam caps hWeak hCapsOrd).1
  have hPrecedence := mergeUpperMarkers_seam_precedence seam caps hSeam hCaps hWeak hCapsOrd
  have hStrict : tape.Pairwise (fun a b => a.job.isSeam = true → b.job.isSeam = true → a.ordinate < b.ordinate) := by
    apply filteredSeams_pairwise
    rwa [mergeUpperMarkers_seam_filter seam caps hSeam hCaps]
  have hPrecAlong : ((before ++ [marker]) ++ after).Pairwise
      (fun a b => a.ordinate = b.ordinate → a.job.isSeam = false → b.job.isSeam = false) := by
    rw [← hTape]
    exact hPrecedence
  have hStrictAlong : ((before ++ [marker]) ++ after).Pairwise
      (fun a b => a.job.isSeam = true → b.job.isSeam = true → a.ordinate < b.ordinate) := by
    rw [← hTape]
    exact hStrict
  have hOrder := List.pairwise_append.mp (hTape ▸ hSort)
  have hMember : marker ∈ throughMarker := by simp [throughMarker]
  have hPreceding : ∀ m ∈ throughMarker, m.ordinate ≤ marker.ordinate := by
    intro m hm
    rcases List.mem_append.mp hm with hB | hM
    · exact (List.pairwise_append.mp hOrder.1).2.2 m hB marker (by simp)
    · have he := List.mem_singleton.mp hM
      exact he ▸ le_rfl
  have hNoSeam (m : UpperMergeMarker n) (hm : m ∈ after) (hy : m.ordinate ≤ marker.ordinate) : m.job.isSeam = false := by
    have hTime := le_antisymm (hOrder.2.2 marker hMember m hm) hy
    cases he : marker.job.isSeam with
    | false => exact (List.pairwise_append.mp hPrecAlong).2.2 marker hMember m hm hTime he
    | true =>
      cases hM : m.job.isSeam with
      | false => rfl
      | true => exact False.elim (((List.pairwise_append.mp hStrictAlong).2.2 marker hMember m hm he hM).not_ge hTime.ge)
  have hAllBefore : throughMarker.filter (fun m => decide (m.ordinate ≤ marker.ordinate)) = throughMarker :=
    List.filter_eq_self.mpr (fun m hm => decide_eq_true_eq.mpr (hPreceding m hm))
  let trailing := after.filter (fun m => decide (m.ordinate ≤ marker.ordinate))
  have hEmpty : trailing.filter (fun m => m.job.isSeam) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro m hm
    obtain ⟨hAfter, hTime⟩ := List.mem_filter.mp hm
    simp [hNoSeam m hAfter (decide_eq_true_eq.mp hTime)]
  have hTrailing (pair : Fin n × Fin n) : logicalOutgoingPair trailing pair = pair := by
    rw [logicalOutgoingPair_filter, hEmpty]
    rfl
  have hAt : upperTapeBefore tape marker.ordinate = throughMarker ++ trailing := by
    rw [upperTapeBefore_eq_filter tape _ hSort]
    rw [show tape = throughMarker ++ after from hTape, List.filter_append, hAllBefore]
  have hOut := logicalOutgoingPair_merge_cut seam caps hSeam hCaps hWeak hCapsOrd marker.ordinate initial
  change logicalOutgoingPair (upperTapeBefore tape marker.ordinate) initial = _ at hOut
  rw [hAt, logicalOutgoingPair_append, hTrailing] at hOut
  simpa only [throughMarker, logicalOutgoingPair_append, logicalOutgoingPair] using hOut

theorem physicalUpperMarker_pair_near {n : Nat} (lift : Fin n → Lift) (run : FullUpperSweep n)
    (hChain : BridgeChain run.sweep.segments run.seed.ordinate) (last : BridgeSegment n)
    (hLast : run.sweep.segments.getLast? = some last) (hTop : last.top = none)
    (caps before after : List (UpperMergeMarker n)) (marker : UpperMergeMarker n)
    (hCaps : ∀ m ∈ caps, m.job.isSeam = false)
    (hCapsOrd : caps.Pairwise (fun a b => a.ordinate ≤ b.ordinate))
    (hTape : (mergeUpperMarkers (seamSwitchMarkers run.seed.left run.seed.right run.sweep.segments).out caps).out =
      (before ++ [marker]) ++ after) :
    let pair := marker.job.outgoingPair (logicalOutgoingPair before (run.seed.left, run.seed.right))
    ∃ radius > 0, ∀ t ∈ Set.Ioo marker.ordinate (marker.ordinate + radius),
      ((fullUpperBridgeAt lift run t).left, (fullUpperBridgeAt lift run t).right) = pair := by
  let seam := (seamSwitchMarkers run.seed.left run.seed.right run.sweep.segments).out
  have hPair := logicalOutgoingPair_at_marker seam caps before after marker hTape
    (seamSwitchMarkers_isSeam run.seed.left run.seed.right run.sweep.segments) hCaps (seamSwitchMarkers_strict _ _ hChain _ _) hCapsOrd (run.seed.left, run.seed.right)
  dsimp only
  rw [hPair, logicalOutgoingPair_seam_cut _ _ hChain]
  exact fullUpperPairAfter_near lift run hChain last hLast hTop marker.ordinate

end ConvexLean.AreaEnvelope

