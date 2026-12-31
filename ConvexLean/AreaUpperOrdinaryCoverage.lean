import ConvexLean.AreaUpperOrdinaryRead
import ConvexLean.AreaUpperNegativeReplay

/-! The initial negative replay and the finite marker replay together
cover every ordinary feasible query of the actual assembled directory. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open AreaBuckets (StrictSupport)

set_option maxHeartbeats 700000 in
theorem assembledUpperRows_ordinary_cover {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (sites : List (Fin n)) (L R : Finset (Fin n)) (hSet : sites.toFinset = L ∪ R) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r)
    (hTurn : ∀ a b w, a ∈ L → b ∈ R → w ∈ L ∪ R → w ≠ a → w ≠ b → orient (lift a).1 (lift b).1 (lift w).1 ≠ 0)
    (isLeft : Fin n → Bool) (hLeft : ∀ i ∈ L, isLeft i = true) (hRight : ∀ i ∈ R, isLeft i = false)
    (rows : Array (BoundaryCursorData (Fin n))) (hRows : rows.size = n) (leftCaps rightCaps : List (UpperMergeMarker n))
    (hClosedLeft : ClosedUpperBoundaryDirectory lift L rows) (hClosedRight : ClosedUpperBoundaryDirectory lift R rows)
    (hCapLeft : UpperChildCapTape lift L rows leftCaps) (hCapRight : UpperChildCapTape lift R rows rightCaps)
    (seam : FullUpperSweep n) (hChain : BridgeChain seam.sweep.segments seam.seed.ordinate) (last : BridgeSegment n)
    (hLast : seam.sweep.segments.getLast? = some last) (hEnd : last.top = none)
    (hValid : ∀ t, SpatialBridge.Valid lift t sites L R (some (fullUpperBridgeAt lift seam t)))
    (i : Fin n) (hi : i ∈ L ∪ R) (witness : Point)
    (hWitness : StrictSupport (lift '' (↑(L ∪ R) : Set (Fin n))) (lift i) witness) (y x : ℝ)
    (hOpt : ∀ w ∈ lift '' (↑(L ∪ R) : Set (Fin n)), value (x, y) w ≤ value (x, y) (lift i)) :
    let switches := seamSwitchMarkers seam.seed.left seam.seed.right seam.sweep.segments
    let tape := (prepareUpperMergeTape leftCaps rightCaps switches.out).out
    (∀ m ∈ tape, m.ordinate ≠ y) →
    let result := (assembleUpperRows lift isLeft rows leftCaps rightCaps seam).out
    ∃ p, (advanceBoundary y (result.rows.getD i.val (emptyBoundaryCursor _)).remaining).out.head? = some p ∧
      BoundarySlice lift (lift '' (↑(L ∪ R) : Set (Fin n))) i p y := by
  let switches := seamSwitchMarkers seam.seed.left seam.seed.right seam.sweep.segments
  let tape := (prepareUpperMergeTape leftCaps rightCaps switches.out).out
  let result := (assembleUpperRows lift isLeft rows leftCaps rightCaps seam).out
  dsimp only
  intro hy
  by_cases hSeen : ∃ m ∈ tape, m.ordinate ≤ y ∧ m.job.mentions i
  · exact assembledUpperRows_after_touch lift hX sites L R hSet hSep hTurn isLeft hLeft hRight rows hRows leftCaps rightCaps
      hClosedLeft hClosedRight hCapLeft hCapRight seam hChain last hLast hEnd hValid i hi witness hWitness y x hOpt hy hSeen
  have hSwitchOrd := (seamSwitchMarkers_verified seam.sweep.segments seam.seed.ordinate hChain seam.seed.left seam.seed.right).1
  obtain ⟨hTapeOrd, hMember, _, _⟩ := prepareUpperMergeTape_verified leftCaps rightCaps switches.out hCapLeft.sorted
    hCapRight.sorted hSwitchOrd
  have hWindow : ∃ upper > y, ∀ m ∈ tape, m.ordinate < upper → ¬m.job.mentions i := by
    rcases upperTape_owner_window tape i y hTapeOrd hy with hInitial | hLater
    · exact hInitial
    · obtain ⟨before, marker, gap, after, upper, hTape, hlo, hhi, hMentions, _, _, _, _⟩ := hLater
      exact (hSeen ⟨marker, by rw [hTape]; simp, hlo.le, hMentions⟩).elim
  obtain ⟨upper, hUpper, hNever⟩ := hWindow
  have hNoLeft (t : ℝ) (ht : t < upper) : (⟨t, .childCap i⟩ : UpperMergeMarker n) ∉ leftCaps := by
    intro hMem
    exact hNever _ ((hMember _).mpr (Or.inl hMem)) ht rfl
  have hNoRight (t : ℝ) (ht : t < upper) : (⟨t, .childCap i⟩ : UpperMergeMarker n) ∉ rightCaps := by
    intro hMem
    exact hNever _ ((hMember _).mpr (Or.inr (Or.inl hMem))) ht rfl
  have hObserved := initialUpperObservation_on_window lift hX sites L R hSet hSep hTurn isLeft hLeft hRight rows leftCaps rightCaps
    hClosedLeft hClosedRight hCapLeft hCapRight seam hChain last hLast hEnd hValid i hi witness hWitness upper y hUpper
    (fun m hm ht => hNever m ((hMember m).mpr (Or.inr (Or.inr hm))) ht) hNoLeft hNoRight
  cases hPicked : initialUpperObservation lift isLeft rows seam.seed.left seam.seed.right i with
  | none =>
    rw [hPicked] at hObserved
    exact (hObserved x hOpt).elim
  | some picked =>
    rw [hPicked] at hObserved
    have hSlice : BoundarySlice lift (lift '' (↑(L ∪ R) : Set (Fin n))) i picked y := hObserved
    have hp := ((hSlice.exactAt x).mpr hOpt).1
    let front := upperTapeBefore tape y
    let tail := upperTapeAfter tape y
    obtain ⟨hCut, hFront, hTail⟩ := upperTape_cut tape y hTapeOrd
    have hNo (m : UpperMergeMarker n) (hm : m ∈ front) : ¬m.job.mentions i :=
      hNever m (hCut.symm ▸ List.mem_append_left tail hm) ((hFront m hm).trans_lt hUpper)
    have hOrder : (front ++ tail).Pairwise (fun a b => a.ordinate ≤ b.ordinate) := hCut ▸ hTapeOrd
    obtain ⟨p, hRead, hSame⟩ := logicalUpperRow_read_before_touch lift isLeft rows i front tail seam.seed.left seam.seed.right
      y hOrder hFront hNo hTail picked hPicked
    have hRow := assembleUpperRows_lookup lift isLeft rows hRows leftCaps rightCaps seam tape rfl hTapeOrd i
    rw [hCut] at hRow
    have hHead : (advanceBoundary y (result.rows.getD i.val (emptyBoundaryCursor _)).remaining).out.head? = some p := by
      rw [hRow]
      exact hRead
    have hCursor : (boundaryCursorAt result.rows y i).remaining.head? = some p := by
      let row := result.rows.getD i.val (emptyBoundaryCursor _)
      have hRemain : (boundaryCursorAt result.rows y i).remaining = (advanceBoundary y row.remaining).out :=
        (advanceBoundaryWithPrevious_remaining y row.remaining row.previous).1
      rwa [hRemain]
    exact ⟨p, hHead, hSlice.transfer_bounds lift _ i picked p y hSame hp (boundaryCursorAt_head_end result.rows i y p hCursor)⟩

end ConvexLean.AreaEnvelope
