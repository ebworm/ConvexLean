import ConvexLean.AreaBoundaryClosedRows
import ConvexLean.AreaUpperOrdinaryCoverage
import ConvexLean.AreaUpperSampleSelection

/-! Close every selected row of the actual upper-hull merge, including its cap ordinates. -/
namespace ConvexLean.AreaEnvelope

open AreaBuckets (StrictSupport)
open scoped Classical

noncomputable section

private theorem append_closed_nil_of_no_open {n : ℕ} (row : UpperMergedRow n) (time : ℝ)
    (piece : Option (BoundaryPiece (Fin n))) (h : row.openPiece = none → row.closedRev = []) :
    (appendUpperMergedRow row time piece).out.1.openPiece = none →
      (appendUpperMergedRow row time piece).out.1.closedRev = [] := by
  cases piece with
  | none => exact h
  | some p =>
    cases he : row.openPiece with
    | none => simp [appendUpperMergedRow, he]
    | some q =>
      by_cases hSame : p.west = q.west ∧ p.east = q.east
      · simp [appendUpperMergedRow, he, hSame]
      · by_cases hBegan : row.began = some time <;> simp [appendUpperMergedRow, he, hSame, hBegan]

private theorem logicalUpperRow_closed_nil_of_no_open {n : ℕ} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (rows : Array (BoundaryCursorData (Fin n))) (i : Fin n) (tape : List (UpperMergeMarker n))
    (pair : Fin n × Fin n) (row : UpperMergedRow n) (h : row.openPiece = none → row.closedRev = []) :
    let out := logicalUpperRow lift isLeft rows i tape pair row
    out.openPiece = none → out.closedRev = [] := by
  induction tape generalizing pair row with
  | nil => exact h
  | cons m rest ih =>
    let outgoing := m.job.outgoingPair pair
    let selection := upperRowObservation lift isLeft rows outgoing.1 outgoing.2 i m.ordinate
    by_cases hm : m.job.mentions i
    · simpa only [logicalUpperRow, ite_eq_left hm] using ih outgoing _ (append_closed_nil_of_no_open row m.ordinate selection h)
    · simpa only [logicalUpperRow, ite_eq_right hm] using ih outgoing row h

theorem assembledUpperRows_shape_at {n : ℕ} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (rows : Array (BoundaryCursorData (Fin n))) (hRows : rows.size = n) (leftCaps rightCaps : List (UpperMergeMarker n))
    (seam : FullUpperSweep n) (hChain : BridgeChain seam.sweep.segments seam.seed.ordinate)
    (hLeft : leftCaps.Pairwise (fun a b => a.ordinate ≤ b.ordinate))
    (hRight : rightCaps.Pairwise (fun a b => a.ordinate ≤ b.ordinate)) (i : Fin n) :
    let row := (assembleUpperRows lift isLeft rows leftCaps rightCaps seam).out.rows.getD i.val (emptyBoundaryCursor _)
    row.previous = none ∧ row.remaining.Pairwise BoundaryPiece.endsBefore ∧
      ∀ last, row.remaining.getLast? = some last → last.endsAt = none := by
  let switches := (seamSwitchMarkers seam.seed.left seam.seed.right seam.sweep.segments).out
  let tape := (prepareUpperMergeTape leftCaps rightCaps switches).out
  let initial := initializeUpperMergedRow lift isLeft rows seam.seed.left seam.seed.right i
  let history := logicalUpperRow lift isLeft rows i tape (seam.seed.left, seam.seed.right) initial
  have hSwitchOrd := (seamSwitchMarkers_verified seam.sweep.segments seam.seed.ordinate hChain seam.seed.left seam.seed.right).1
  have hSorted := (prepareUpperMergeTape_verified leftCaps rightCaps switches hLeft hRight hSwitchOrd).1
  have hRow := assembleUpperRows_lookup lift isLeft rows hRows leftCaps rightCaps seam tape rfl hSorted i
  have hEnd : ∃ t, ∀ m ∈ tape, m.ordinate ≤ t := by
    by_cases he : tape = []
    · exact ⟨0, by simp [he]⟩
    · obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil tape he
      obtain ⟨last, _, hLast⟩ := tape.toFinset.exists_max_image UpperMergeMarker.ordinate ⟨m, List.mem_toFinset.mpr hm⟩
      exact ⟨last.ordinate, fun a ha => hLast a (List.mem_toFinset.mpr ha)⟩
  obtain ⟨t, ht⟩ := hEnd
  have hChron : UpperWriteChronology history t :=
    initialLogicalUpperRow_chronology lift isLeft rows i tape seam.seed.left seam.seed.right t hSorted ht
  have hNoOpen : history.openPiece = none → history.closedRev = [] :=
    logicalUpperRow_closed_nil_of_no_open lift isLeft rows i tape _ initial (fun _ => rfl)
  dsimp only
  rw [hRow]
  change (none : Option (BoundaryPiece (Fin n))) = none ∧
    (history.closedRev.reverse ++ history.openPiece.toList).Pairwise BoundaryPiece.endsBefore ∧ _
  refine ⟨rfl, finishedUpperMergedRow_order history t hChron, ?_⟩
  intro last hLast
  change (history.closedRev.reverse ++ history.openPiece.toList).getLast? = some last at hLast
  cases ho : history.openPiece with
  | none => simp [ho, hNoOpen ho] at hLast
  | some p =>
    have he : p = last := by simpa [ho] using hLast
    exact he ▸ hChron.openEnd p ho

set_option maxHeartbeats 650000 in
theorem assembledUpperRows_closed {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (sites : List (Fin n)) (L R : Finset (Fin n)) (hSet : sites.toFinset = L ∪ R) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r)
    (hTurn : ∀ a b w : Fin n, a ≠ b → a ≠ w → b ≠ w → orient (lift a).1 (lift b).1 (lift w).1 ≠ 0)
    (isLeft : Fin n → Bool) (hLeft : ∀ i ∈ L, isLeft i = true) (hRight : ∀ i ∈ R, isLeft i = false)
    (rows : Array (BoundaryCursorData (Fin n))) (hRows : rows.size = n) (leftCaps rightCaps : List (UpperMergeMarker n))
    (hClosedLeft : ClosedUpperBoundaryDirectory lift L rows) (hClosedRight : ClosedUpperBoundaryDirectory lift R rows)
    (hCapLeft : UpperChildCapTape lift L rows leftCaps) (hCapRight : UpperChildCapTape lift R rows rightCaps)
    (seam : FullUpperSweep n) (hChain : BridgeChain seam.sweep.segments seam.seed.ordinate) (last : BridgeSegment n)
    (hLast : seam.sweep.segments.getLast? = some last) (hEnd : last.top = none)
    (hValid : ∀ t, SpatialBridge.Valid lift t sites L R (some (fullUpperBridgeAt lift seam t)))
    (hNonempty : (L ∪ R).Nonempty) (kept : Finset (Fin n))
    (hKept : ∀ i, i ∈ kept ↔ i ∈ L ∪ R ∧ ∃ q, StrictSupport (lift '' (↑(L ∪ R) : Set (Fin n))) (lift i) q) :
    let result := (assembleUpperRows lift isLeft rows leftCaps rightCaps seam).out
    ClosedUpperBoundaryDirectory lift kept result.rows ∧
    (∀ i ∈ kept, ∀ p ∈ (result.rows.getD i.val (emptyBoundaryCursor _)).remaining,
      ∀ j ∈ pieceLabels (some p), j ∈ kept ∧ j ≠ i ∧ UpperHullEdge (lift '' (kept : Set (Fin n))) (lift i) (lift j)) ∧
    UpperEnvelopeCovered (lift '' (↑(L ∪ R) : Set (Fin n))) (lift '' (kept : Set (Fin n))) := by
  let S := lift '' (↑(L ∪ R) : Set (Fin n))
  let result := (assembleUpperRows lift isLeft rows leftCaps rightCaps seam).out
  let switches := (seamSwitchMarkers seam.seed.left seam.seed.right seam.sweep.segments).out
  let tape := (prepareUpperMergeTape leftCaps rightCaps switches).out
  let bad := (tape.map UpperMergeMarker.ordinate).toFinset
  have hSlope : Set.InjOn (fun z : Lift => z.1.1) S := by
    rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩ he
    exact congrArg lift (hX.injective he)
  have hCross (a b w : Fin n) (ha : a ∈ L) (hb : b ∈ R) (_ : w ∈ L ∪ R) (hua : w ≠ a) (hub : w ≠ b) :=
    hTurn a b w (hSep a ha b hb).ne hua.symm hub.symm
  have hGeneric : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, u ≠ v → u ≠ w → v ≠ w → orient u.1 v.1 w.1 ≠ 0 := by
    rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩ _ ⟨c, _, rfl⟩ ab ac bc
    exact hTurn a b c (fun he => ab (congrArg lift he)) (fun he => ac (congrArg lift he)) (fun he => bc (congrArg lift he))
  have hImage : lift '' (kept : Set (Fin n)) = upperStrictSites S := by
    ext z
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨hIn, hWitness⟩ := (hKept i).mp hi
      exact ⟨⟨i, hIn, rfl⟩, hWitness⟩
    · rintro ⟨⟨i, hi, rfl⟩, hWitness⟩
      exact ⟨i, (hKept i).mpr ⟨hi, hWitness⟩, rfl⟩
  have hFinite : S.Finite := (Finset.finite_toSet (L ∪ R)).image lift
  have hSpace : S.Nonempty := by obtain ⟨i, hi⟩ := hNonempty; exact ⟨lift i, i, hi, rfl⟩
  have hCover : UpperEnvelopeCovered S (lift '' (kept : Set (Fin n))) := by
    rw [hImage]
    exact upperStrictSites_covers hFinite hSpace (fun u hu v hv he => hSlope hu hv (congrArg Prod.fst he))
  have hShape (i : Fin n) := assembledUpperRows_shape_at lift isLeft rows hRows leftCaps rightCaps seam hChain
    hCapLeft.sorted hCapRight.sorted i
  have hOrd (y : ℝ) : y ∉ bad ↔ ∀ m ∈ tape, m.ordinate ≠ y := by
    constructor
    · intro h m hm he
      exact h (List.mem_toFinset.mpr (List.mem_map.mpr ⟨m, hm, he⟩))
    · intro h hm
      obtain ⟨m, hm, he⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
      exact h m hm he
  have hRow (i : Fin n) (hi : i ∈ kept) : OrdinaryBoundaryRow lift S i bad
      (result.rows.getD i.val (emptyBoundaryCursor _)).remaining := by
    obtain ⟨hIn, witness, hWitness⟩ := (hKept i).mp hi
    refine ⟨(hShape i).2.1, (hShape i).2.2, ?_, ?_, ?_⟩
    · intro before p after hPieces q hQ
      obtain ⟨cap, hCap⟩ := assembledUpperRows_prefix_caps lift isLeft rows hRows leftCaps rightCaps seam hChain
        hCapLeft.sorted hCapRight.sorted i before after p hPieces q hQ
      simp [hCap]
    · intro before p after hPieces
      have hSamples := assembledUpperRows_samples lift hX sites L R hSet hSep hCross isLeft hLeft hRight rows hRows
        leftCaps rightCaps hClosedLeft hClosedRight hCapLeft hCapRight seam hChain last hLast hEnd hValid i hIn witness hWitness
      change UpperReversedSamples (UpperOrdinaryStrictSample lift (L ∪ R) tape i)
        (result.rows.getD i.val (emptyBoundaryCursor _)).remaining.reverse at hSamples
      rw [hPieces] at hSamples
      obtain ⟨y, ⟨hY, x, hx⟩, hLo, hHi⟩ := upperReversedSamples_at_forward _ before after p hSamples
      exact ⟨(x,y), hLo, hHi, (hOrd y).mpr hY, hx⟩
    · intro y hy x hx
      exact assembledUpperRows_ordinary_cover lift hX sites L R hSet hSep hCross isLeft hLeft hRight rows hRows
        leftCaps rightCaps hClosedLeft hClosedRight hCapLeft hCapRight seam hChain last hLast hEnd hValid i hIn witness hWitness
        y x hx ((hOrd y).mp hy)
  obtain ⟨hClosed, hLabels⟩ := closedUpperBoundaryDirectory_of_ordinary lift hX.injective S hFinite hSlope kept hImage hCover
    hGeneric result.rows bad (fun i _ => (hShape i).1) hRow
  exact ⟨hClosed, hLabels, hCover⟩

end
end ConvexLean.AreaEnvelope
