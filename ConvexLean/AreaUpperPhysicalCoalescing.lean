import ConvexLean.AreaUpperAssembledReplay
import ConvexLean.AreaUpperMarkerPair
import ConvexLean.AreaBoundaryLabelMass
import ConvexLean.AreaCanonicalBoundaryLabels

/-! Every visit at a fixed ordinate sees the same outgoing pair and
child cursor. This keeps the physical output coalesced at tied events. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped Classical

def upperBoundsKey {V : Type*} (p : BoundaryPiece V) : Option (BoundaryLimit V) × Option (BoundaryLimit V) :=
  (p.west, p.east)

structure UpperWriteCoalescing {n : Nat} (expected : ℝ → Option (BoundaryPiece (Fin n))) (row : UpperMergedRow n) : Prop where
  no_closed : row.openPiece = none → row.closedRev = []
  anchor : ∀ y p, row.began = some y → row.openPiece = some p →
    ∃ q, expected y = some q ∧ upperBoundsKey p = upperBoundsKey q
  distinct : (row.openPiece.toList ++ row.closedRev).IsChain (fun a b => upperBoundsKey a ≠ upperBoundsKey b)

private theorem upperWriteCoalescing_open {n : Nat} (expected : ℝ → Option (BoundaryPiece (Fin n)))
    (p : BoundaryPiece (Fin n)) (y : ℝ) (hy : expected y = some p) :
    UpperWriteCoalescing expected ⟨[], some {p with endsAt := none}, some y, true⟩ := by
  refine ⟨(fun h => by cases h), ?_, ?_⟩
  · intro t q ht hq
    cases Option.some.inj ht
    cases Option.some.inj hq
    exact ⟨p, hy, rfl⟩
  · simp

theorem appendUpperMergedRow_coalescing {n : Nat} (expected : ℝ → Option (BoundaryPiece (Fin n)))
    (row : UpperMergedRow n) (y : ℝ) (picked : Option (BoundaryPiece (Fin n))) (hp : expected y = picked)
    (h : UpperWriteCoalescing expected row) : UpperWriteCoalescing expected (appendUpperMergedRow row y picked).out.1 := by
  cases picked with
  | none => exact ⟨h.no_closed, h.anchor, h.distinct⟩
  | some p =>
    cases he : row.openPiece with
    | none =>
      simp only [appendUpperMergedRow, he, h.no_closed he]
      exact upperWriteCoalescing_open expected p y hp
    | some old =>
      by_cases hSame : p.west = old.west ∧ p.east = old.east
      · simp only [appendUpperMergedRow, he, ite_eq_left hSame]
        refine ⟨(fun hNone => by cases hNone), fun t q ht hq => h.anchor t q ht (he.trans hq), ?_⟩
        simpa only [he] using h.distinct
      · have hNew : ¬ row.began = some y := by
          intro hy
          obtain ⟨q, hq, hKey⟩ := h.anchor y old hy he
          cases Option.some.inj (hp.symm.trans hq)
          exact hSame ⟨congrArg Prod.fst hKey.symm, congrArg Prod.snd hKey.symm⟩
        simp only [appendUpperMergedRow, he, ite_eq_right hSame, ite_eq_right hNew]
        refine ⟨(fun hNone => by cases hNone), ?_, ?_⟩
        · intro t q ht hq
          cases Option.some.inj ht
          cases Option.some.inj hq
          exact ⟨p, hp, rfl⟩
        · simp only [Option.toList_some, List.singleton_append, List.isChain_cons_cons]
          refine ⟨fun hKey => hSame ⟨congrArg Prod.fst hKey, congrArg Prod.snd hKey⟩, ?_⟩
          have hOld : (old :: row.closedRev).IsChain (fun a b => upperBoundsKey a ≠ upperBoundsKey b) := by
            simpa only [he, Option.toList_some, List.singleton_append] using h.distinct
          exact List.IsChain.imp_head (x := old) (y := {old with endsAt := some y}) (fun hNe => hNe) hOld

theorem logicalUpperRow_coalescing {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (rows : Array (BoundaryCursorData (Fin n))) (i : Fin n) (tape : List (UpperMergeMarker n))
    (initial : Fin n × Fin n) (row : UpperMergedRow n) (expected : ℝ → Option (BoundaryPiece (Fin n)))
    (hRow : UpperWriteCoalescing expected row)
    (hAt : ∀ before marker after, tape = (before ++ [marker]) ++ after →
      let outgoing := marker.job.outgoingPair (logicalOutgoingPair before initial)
      expected marker.ordinate = upperRowObservation lift isLeft rows outgoing.1 outgoing.2 i marker.ordinate) :
    UpperWriteCoalescing expected (logicalUpperRow lift isLeft rows i tape initial row) := by
  induction tape generalizing initial row with
  | nil => exact hRow
  | cons marker tail ih =>
    let next := marker.job.outgoingPair initial
    have hTail (before : List (UpperMergeMarker n)) (m : UpperMergeMarker n) (after : List (UpperMergeMarker n))
        (hTape : tail = (before ++ [m]) ++ after) :
        let outgoing := m.job.outgoingPair (logicalOutgoingPair before next)
        expected m.ordinate = upperRowObservation lift isLeft rows outgoing.1 outgoing.2 i m.ordinate :=
      hAt (marker :: before) m after (congrArg (List.cons marker) hTape)
    simp only [logicalUpperRow]
    by_cases he : marker.job.mentions i
    · rw [ite_eq_left he]
      exact ih next _ (appendUpperMergedRow_coalescing expected row marker.ordinate _ (hAt [] marker tail rfl) hRow) hTail
    · rw [ite_eq_right he]
      exact ih next row hRow hTail

theorem boundaryBoundsChange_of_chain {α β γ : Type*} (west : α → β) (east : α → γ) (pieces : List α)
    (h : pieces.IsChain (fun a b => (west a, east a) ≠ (west b, east b))) : boundaryBoundsChange west east pieces := by
  induction pieces with
  | nil => trivial
  | cons p tail ih =>
    cases tail with
    | nil => trivial
    | cons q rest =>
      obtain ⟨hNe, hTail⟩ := List.isChain_cons_cons.mp h
      refine ⟨?_, ih hTail⟩
      by_contra! hSame
      exact hNe (Prod.ext hSame.1 hSame.2)

theorem UpperWriteCoalescing.forward {n : Nat} {expected : ℝ → Option (BoundaryPiece (Fin n))}
    {row : UpperMergedRow n} (h : UpperWriteCoalescing expected row) :
    boundaryBoundsChange BoundaryPiece.west BoundaryPiece.east (row.closedRev.reverse ++ row.openPiece.toList) := by
  have hReversed : (row.openPiece.toList ++ row.closedRev).reverse.IsChain (fun a b => upperBoundsKey a ≠ upperBoundsKey b) :=
    List.isChain_reverse.mpr (h.distinct.imp (fun _ _ hNe => Ne.symm hNe))
  have hOpen : row.openPiece.toList.reverse = row.openPiece.toList := by cases row.openPiece <;> simp
  have hChain : (row.closedRev.reverse ++ row.openPiece.toList).IsChain
      (fun a b => (a.west, a.east) ≠ (b.west, b.east)) := by simpa only [List.reverse_append, hOpen, upperBoundsKey] using hReversed
  exact boundaryBoundsChange_of_chain BoundaryPiece.west BoundaryPiece.east _ hChain

theorem boundaryBoundsChange_directional {V : Type*} (lift : V → Lift) (owner : V) (pieces : List (BoundaryPiece V))
    (hCanonical : ∀ p ∈ pieces, boundaryPieceCanonical lift owner p)
    (h : boundaryBoundsChange BoundaryPiece.west BoundaryPiece.east pieces) :
    boundaryBoundsChange (fun p => p.west.map BoundaryLimit.neighbor) (fun p => p.east.map BoundaryLimit.neighbor) pieces := by
  induction pieces with
  | nil => trivial
  | cons a tail ih =>
    cases tail with
    | nil => trivial
    | cons b rest =>
      refine ⟨?_, ih (fun p hp => hCanonical p (List.mem_cons_of_mem _ hp)) h.2⟩
      by_contra! he
      obtain ⟨hw, he'⟩ := (canonicalBoundary_same_labels lift owner a b (hCanonical a List.mem_cons_self)
        (hCanonical b (by simp))).mp he
      exact h.1.elim (fun hb => hb hw) (fun hb => hb he')

theorem assembledUpperRows_bounds_change {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (rows : Array (BoundaryCursorData (Fin n))) (hRows : rows.size = n) (leftCaps rightCaps : List (UpperMergeMarker n))
    (seam : FullUpperSweep n) (hChain : BridgeChain seam.sweep.segments seam.seed.ordinate)
    (hLeft : leftCaps.Pairwise (fun a b => a.ordinate ≤ b.ordinate))
    (hRight : rightCaps.Pairwise (fun a b => a.ordinate ≤ b.ordinate))
    (hLeftCaps : ∀ m ∈ leftCaps, m.job.isSeam = false) (hRightCaps : ∀ m ∈ rightCaps, m.job.isSeam = false) (i : Fin n) :
    boundaryBoundsChange BoundaryPiece.west BoundaryPiece.east
      ((assembleUpperRows lift isLeft rows leftCaps rightCaps seam).out.rows.getD i.val (emptyBoundaryCursor _)).remaining := by
  let initial := initializeUpperMergedRow lift isLeft rows seam.seed.left seam.seed.right i
  let switches := (seamSwitchMarkers seam.seed.left seam.seed.right seam.sweep.segments).out
  let tape := (prepareUpperMergeTape leftCaps rightCaps switches).out
  let caps := (mergeUpperMarkers leftCaps rightCaps).out
  let expected (y : ℝ) :=
    let pair := upperSegmentPairAfter y seam.sweep.segments (seam.seed.left, seam.seed.right)
    upperRowObservation lift isLeft rows pair.1 pair.2 i y
  have hInit : UpperWriteCoalescing expected initial := by
    refine ⟨fun _ => rfl, (fun t p ht _ => by cases ht), ?_⟩
    have hEmpty : initial.closedRev = [] := rfl
    rw [hEmpty, List.append_nil]
    cases initial.openPiece <;> simp
  have hSwitchOrd := (seamSwitchMarkers_verified seam.sweep.segments seam.seed.ordinate hChain seam.seed.left seam.seed.right).1
  have hSorted := (prepareUpperMergeTape_verified leftCaps rightCaps switches hLeft hRight hSwitchOrd).1
  obtain ⟨hCapsOrd, hCapMem, _, _⟩ := mergeUpperMarkers_verified leftCaps rightCaps hLeft hRight
  have hCaps (m : UpperMergeMarker n) (hm : m ∈ caps) : m.job.isSeam = false :=
    ((hCapMem m).mp hm).elim (hLeftCaps m) (hRightCaps m)
  have hAt (before : List (UpperMergeMarker n)) (marker : UpperMergeMarker n) (after : List (UpperMergeMarker n))
      (hTape : tape = (before ++ [marker]) ++ after) :
      let outgoing := marker.job.outgoingPair (logicalOutgoingPair before (seam.seed.left, seam.seed.right))
      expected marker.ordinate = upperRowObservation lift isLeft rows outgoing.1 outgoing.2 i marker.ordinate := by
    have hPair := logicalOutgoingPair_at_marker switches caps before after marker hTape
      (seamSwitchMarkers_isSeam seam.seed.left seam.seed.right seam.sweep.segments) hCaps
      (seamSwitchMarkers_strict seam.sweep.segments seam.seed.ordinate hChain seam.seed.left seam.seed.right) hCapsOrd
      (seam.seed.left, seam.seed.right)
    rw [logicalOutgoingPair_seam_cut _ _ hChain] at hPair
    dsimp only [expected]
    rw [hPair]
  have hCoalesced := logicalUpperRow_coalescing lift isLeft rows i tape (seam.seed.left, seam.seed.right) initial expected hInit hAt
  have hRead := assembleUpperRows_lookup lift isLeft rows hRows leftCaps rightCaps seam tape rfl hSorted i
  rw [hRead]
  exact hCoalesced.forward

end ConvexLean.AreaEnvelope
