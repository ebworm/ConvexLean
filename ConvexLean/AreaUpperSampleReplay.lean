import ConvexLean.AreaUpperObservationSamples

/-! Lift sample provenance through the actual address order, including
the unchanged initial candidate and all positive-width observations. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped Classical

theorem upperTape_clear_right {n : Nat} (tape : List (UpperMergeMarker n)) (y : ℝ)
    (hSorted : tape.Pairwise (fun a b => a.ordinate ≤ b.ordinate)) :
    ∃ upper > y, ∀ m ∈ tape, m.ordinate ∉ Set.Ioo y upper := by
  obtain ⟨hCut, hBefore, hAfter⟩ := upperTape_cut tape y hSorted
  let front := upperTapeBefore tape y
  let tail := upperTapeAfter tape y
  have hTail : tail.Pairwise (fun a b => a.ordinate ≤ b.ordinate) := (List.pairwise_append.mp (hCut ▸ hSorted)).2.1
  have hUpper : ∃ upper > y, ∀ m ∈ tail, upper ≤ m.ordinate := by
    cases he : tail with
    | nil => exact ⟨y + 1, by linarith, by simp⟩
    | cons first rest =>
      have hf : first ∈ tail := he ▸ List.mem_cons_self
      have hf' := List.pairwise_cons.mp (he ▸ hTail)
      refine ⟨first.ordinate, hAfter first hf, fun m hm => ?_⟩
      rcases List.mem_cons.mp hm with rfl | hm
      · exact le_rfl
      · exact hf'.1 m hm
  obtain ⟨upper, hUpper, hLater⟩ := hUpper
  refine ⟨upper, hUpper, fun m hm he => ?_⟩
  rw [hCut] at hm
  rcases List.mem_append.mp hm with hm | hm
  · exact he.1.not_ge (hBefore m hm)
  · exact he.2.not_ge (hLater m hm)

theorem upperTape_clear_left {n : Nat} (tape : List (UpperMergeMarker n)) (y : ℝ)
    (hSorted : tape.Pairwise (fun a b => a.ordinate ≤ b.ordinate)) :
    ∃ lower ≤ y, ∀ m ∈ tape, lower ≤ m.ordinate := by
  cases tape with
  | nil => exact ⟨y, le_rfl, by simp⟩
  | cons first rest =>
    refine ⟨min y first.ordinate, min_le_left _ _, fun m hm => ?_⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · exact min_le_right _ _
    · exact (min_le_right _ _).trans ((List.pairwise_cons.mp hSorted).1 m hm)

theorem logicalUpperRow_samples {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (rows : Array (BoundaryCursorData (Fin n))) (i : Fin n) (tape : List (UpperMergeMarker n))
    (pair : Fin n × Fin n) (row : UpperMergedRow n) (good : ℝ → Prop) (begin finish : ℝ) (hTime : begin ≤ finish)
    (hChron : UpperWriteChronology row begin) (hRow : UpperWriteSamples good row)
    (hSorted : tape.Pairwise (fun a b => a.ordinate ≤ b.ordinate)) (hBounds : ∀ m ∈ tape, m.ordinate ∈ Set.Icc begin finish)
    (hNear : ∀ before marker after, tape = (before ++ [marker]) ++ after → marker.job.mentions i →
      let outgoing := marker.job.outgoingPair (logicalOutgoingPair before pair)
      (upperRowObservation lift isLeft rows outgoing.1 outgoing.2 i marker.ordinate).isSome = true →
      ∀ upper > marker.ordinate, ∃ t ∈ Set.Ioo marker.ordinate upper, good t) :
    UpperWriteSamples good (logicalUpperRow lift isLeft rows i tape pair row) := by
  induction tape generalizing pair row begin with
  | nil => exact hRow
  | cons first tail ih =>
    let outgoing := first.job.outgoingPair pair
    let picked := upperRowObservation lift isLeft rows outgoing.1 outgoing.2 i first.ordinate
    obtain ⟨hFirst, hTail⟩ := List.pairwise_cons.mp hSorted
    have hTick := hBounds first List.mem_cons_self
    have hAlong (m : UpperMergeMarker n) (hm : m ∈ tail) : m.ordinate ∈ Set.Icc first.ordinate finish :=
      ⟨hFirst m hm, (hBounds m (List.mem_cons_of_mem _ hm)).2⟩
    have hMore (before : List (UpperMergeMarker n)) (marker : UpperMergeMarker n) (after : List (UpperMergeMarker n))
        (hTape : tail = (before ++ [marker]) ++ after) (hMentions : marker.job.mentions i) :
        let next := marker.job.outgoingPair (logicalOutgoingPair before outgoing)
        (upperRowObservation lift isLeft rows next.1 next.2 i marker.ordinate).isSome = true →
        ∀ upper > marker.ordinate, ∃ t ∈ Set.Ioo marker.ordinate upper, good t :=
      hNear (first :: before) marker after (congrArg (List.cons first) hTape) hMentions
    have hNow := hChron.time hTick.1
    simp only [logicalUpperRow]
    by_cases hMention : first.job.mentions i
    · rw [ite_eq_left hMention]
      have hSample := appendUpperMergedRow_samples good row first.ordinate picked hNow hRow
        (hNear [] first tail rfl hMention)
      exact ih outgoing _ first.ordinate hTick.2 (appendUpperMergedRow_chronology _ _ _ hNow) hSample hTail hAlong hMore
    · rw [ite_eq_right hMention]
      exact ih outgoing row first.ordinate hTick.2 hNow hRow hTail hAlong hMore

theorem initialLogicalUpperRow_samples {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (rows : Array (BoundaryCursorData (Fin n))) (i : Fin n) (tape : List (UpperMergeMarker n)) (left right : Fin n)
    (good : ℝ → Prop) (hSorted : tape.Pairwise (fun a b => a.ordinate ≤ b.ordinate))
    (hInitial : (initialUpperObservation lift isLeft rows left right i).isSome = true → ∀ upper, ∃ y < upper, good y)
    (hNear : ∀ before marker after, tape = (before ++ [marker]) ++ after → marker.job.mentions i →
      let outgoing := marker.job.outgoingPair (logicalOutgoingPair before (left, right))
      (upperRowObservation lift isLeft rows outgoing.1 outgoing.2 i marker.ordinate).isSome = true →
      ∀ upper > marker.ordinate, ∃ t ∈ Set.Ioo marker.ordinate upper, good t) :
    UpperReversedSamples good
      ((logicalUpperRow lift isLeft rows i tape (left, right)
        (initializeUpperMergedRow lift isLeft rows left right i)).closedRev.reverse ++
       (logicalUpperRow lift isLeft rows i tape (left, right)
        (initializeUpperMergedRow lift isLeft rows left right i)).openPiece.toList).reverse := by
  let initial := initializeUpperMergedRow lift isLeft rows left right i
  let final := logicalUpperRow lift isLeft rows i tape (left, right) initial
  have hAt (t : ℝ) : UpperWriteChronology initial t := by
    have h := initializeUpperRowMerge_chronology lift isLeft rows left right t i
    rwa [initializeUpperRowMerge_lookup] at h
  have hSample : UpperWriteSamples good initial := by
    refine ⟨True.intro, fun p hp upper _ => ?_⟩
    have hExists : (initialUpperObservation lift isLeft rows left right i).isSome = true := by
      change (initialUpperObservation lift isLeft rows left right i).map (fun q => {q with endsAt := none}) = some p at hp
      cases he : initialUpperObservation lift isLeft rows left right i with
      | none => simp [he] at hp
      | some q => simp
    obtain ⟨y, hy, hGood⟩ := hInitial hExists upper
    exact ⟨y, hy, hGood, fun t ht => by cases ht⟩
  by_cases he : tape = []
  · subst tape
    exact finishedUpperMergedRow_samples good initial 0 (hAt 0) hSample
  · let markers := tape.toFinset
    have hNonempty : markers.Nonempty := by
      obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil tape he
      exact ⟨m, List.mem_toFinset.mpr hm⟩
    obtain ⟨first, hFirst, hLo⟩ := markers.exists_min_image UpperMergeMarker.ordinate hNonempty
    obtain ⟨last, hLast, hHi⟩ := markers.exists_max_image UpperMergeMarker.ordinate hNonempty
    have hBounds (m : UpperMergeMarker n) (hm : m ∈ tape) : m.ordinate ∈ Set.Icc first.ordinate last.ordinate :=
      ⟨hLo m (List.mem_toFinset.mpr hm), hHi m (List.mem_toFinset.mpr hm)⟩
    have hFinal := logicalUpperRow_samples lift isLeft rows i tape (left, right) initial good first.ordinate last.ordinate (hLo last hLast)
      (hAt first.ordinate) hSample hSorted hBounds hNear
    have hOrder := initialLogicalUpperRow_chronology lift isLeft rows i tape left right last.ordinate hSorted
      (fun m hm => (hBounds m hm).2)
    exact finishedUpperMergedRow_samples good final last.ordinate hOrder hFinal

end ConvexLean.AreaEnvelope
