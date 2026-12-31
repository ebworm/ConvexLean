import ConvexLean.AreaIndexedUpperTransition
import ConvexLean.AreaBridgeStopReason

/-! Every finite stop either consumes a fixed child-directory ordinate
or belongs to a tied face with at least three vertices. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped Classical BigOperators

def upperBoundaryCaps {n : Nat} (rows : Array (BoundaryCursorData (Fin n))) : Finset ℝ :=
  Finset.univ.biUnion fun i : Fin n =>
    ((rows.getD i.val (emptyBoundaryCursor _)).remaining.filterMap BoundaryPiece.endsAt).toFinset

theorem upperBoundaryCaps_bound {n : Nat} (rows : Array (BoundaryCursorData (Fin n))) :
    (upperBoundaryCaps rows).card ≤ indexedBoundaryWork n rows := by
  apply Finset.card_biUnion_le.trans
  exact Finset.sum_le_sum fun i _ => (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)

private theorem upperBoundaryCaps_read {n : Nat} (rows : Array (BoundaryCursorData (Fin n)))
    (start y : ℝ) (owner : Fin n) (p : BoundaryPiece (Fin n))
    (hp : (boundaryCursorAt rows start owner).remaining.head? = some p) (he : p.endsAt = some y) :
    y ∈ upperBoundaryCaps rows := by
  let row := rows.getD owner.val (emptyBoundaryCursor _)
  obtain ⟨earlier, hSplit, _, _⟩ := advanceBoundaryWithPrevious_partition start row.remaining row.previous
  change row.remaining = earlier ++ (boundaryCursorAt rows start owner).remaining at hSplit
  have hMem : p ∈ row.remaining := by
    rw [hSplit]
    exact List.mem_append_right _ (List.mem_of_head? hp)
  exact Finset.mem_biUnion.mpr ⟨owner, Finset.mem_univ _, List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨p, hMem, he⟩)⟩

private theorem sideHit_two {n : Nat} (lift : Fin n → Lift) (hLift : Function.Injective lift)
    (block : Finset (Fin n)) (owner : Fin n) (hOwner : owner ∈ block)
    (p : BoundaryPiece (Fin n)) (line : AffineLine) (y : ℝ)
    (slice : BoundarySlice lift (lift '' (block : Set (Fin n))) owner p y)
    (hHit : p.SideHit line y) :
    2 ≤ (block.filter fun i => value (line.eval y, y) (lift i) = value (line.eval y, y) (lift owner)).card := by
  obtain ⟨bound, hBound, hLine⟩ := hHit
  obtain ⟨hne, ⟨i, hi, hEq⟩, hTie⟩ := hBound.elim (slice.westLabel bound) (slice.eastLabel bound)
  have hId : i = bound.neighbor := hLift hEq
  subst i
  rw [hLine] at hTie
  have hSub : ({owner, bound.neighbor} : Finset (Fin n)) ⊆
      block.filter fun i => value (line.eval y, y) (lift i) = value (line.eval y, y) (lift owner) := by
    intro i hi'
    rcases Finset.mem_insert.mp hi' with he | he
    · subst i
      exact Finset.mem_filter.mpr ⟨hOwner, rfl⟩
    · obtain rfl := Finset.mem_singleton.mp he
      exact Finset.mem_filter.mpr ⟨hi, hTie⟩
  simpa [Finset.card_pair hne.symm] using Finset.card_le_card hSub

private theorem ownFace_pos {n : Nat} (lift : Fin n → Lift) (block : Finset (Fin n))
    (owner : Fin n) (hOwner : owner ∈ block) (q : Point) :
    1 ≤ (block.filter fun i => value q (lift i) = value q (lift owner)).card :=
  Finset.card_pos.mpr ⟨owner, Finset.mem_filter.mpr ⟨hOwner, rfl⟩⟩

set_option maxHeartbeats 700000 in
theorem indexedFiniteStop_charge {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (original : Array (BoundaryCursorData (Fin n))) (s : IndexedUpperSweepState n) (L R : Finset (Fin n))
    (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r) (hLeft : ClosedUpperBoundaryDirectory lift L original)
    (hRight : ClosedUpperBoundaryDirectory lift R original) (hs : IndexedUpperInvariant lift L R original s)
    (y : ℝ) (hTop : (advanceIndexedBridge s.rows s.y (bridgeLine (lift s.left) (lift s.right)) s.left s.right).out.top = some y) :
    y ∈ upperBoundaryCaps original ∨ 3 ≤ indexedEventVolume lift L R s.left s.right (some y) := by
  let line := bridgeLine (lift s.left) (lift s.right)
  have hNe := (hSep _ hs.left_mem _ hs.right_mem).ne
  have hTie := bridgeLine_tie _ _ (hX (hSep _ hs.left_mem _ hs.right_mem)).ne s.y
  obtain ⟨δ, hδ, hNear⟩ := hs.near_support
  have hStart := hNear s.y ⟨le_rfl, by linarith only [hδ]⟩
  obtain ⟨a, ha, hSliceA⟩ := hLeft.cover s.left hs.left_mem s.y (line.eval s.y) (by
    rintro _ ⟨i, hi, rfl⟩
    exact hStart i (Finset.mem_union_left _ hi))
  obtain ⟨b, hb, hSliceB⟩ := hRight.cover s.right hs.right_mem s.y (line.eval s.y) (by
    rintro _ ⟨i, hi, rfl⟩
    exact (hStart i (Finset.mem_union_right _ hi)).trans_eq hTie)
  have haRead : (boundaryCursorAt original s.y s.left).remaining.head? = some a := by
    simpa only [boundaryCursorAt, (advanceBoundaryWithPrevious_remaining _ _ _).1] using ha
  have hbRead : (boundaryCursorAt original s.y s.right).remaining.head? = some b := by
    simpa only [boundaryCursorAt, (advanceBoundaryWithPrevious_remaining _ _ _).1] using hb
  obtain ⟨hPair, hExpected⟩ := advanceIndexedBridge_reads_with_top s.rows hs.rowsSize s.y line s.left s.right hNe a b
    (by rw [hs.tracks s.y le_rfl]; exact haRead) (by rw [hs.tracks s.y le_rfl]; exact hbRead)
  have hStopEq : (bridgeNextEvent a b line).out = some y := hExpected.symm.trans hTop
  obtain ⟨_, hProgress, _⟩ := advanceIndexedBridge_fromClosed lift hX original s.rows hs.rowsSize s.y
    (hs.tracks s.y le_rfl) L R hSep hLeft hRight s.left s.right hs.left_mem hs.right_mem hs.near_support
  have hy := (hProgress y hTop).le
  have hAllowedA : a.allows s.y (line.eval s.y) := (hSliceA.exactAt _).mpr (by
    rintro _ ⟨i, hi, rfl⟩
    exact hStart i (Finset.mem_union_left _ hi))
  have hAllowedB : b.allows s.y (line.eval s.y) := (hSliceB.exactAt _).mpr (by
    rintro _ ⟨i, hi, rfl⟩
    exact (hStart i (Finset.mem_union_right _ hi)).trans_eq hTie)
  obtain ⟨hAtA, hAtB⟩ := (advanceIndexedBridge_event s.rows s.y line s.left s.right hPair hAllowedA hAllowedB hy).mp
    (by rw [hTop]; exact le_rfl)
  rcases bridgeNextEvent_reason a b line y hStopEq with hCap | hHit
  · exact Or.inl (hCap.elim (upperBoundaryCaps_read original s.y y s.left a haRead)
      (upperBoundaryCaps_read original s.y y s.right b hbRead))
  · apply Or.inr
    have hLift : Function.Injective lift := fun _ _ he => hX.injective (congrArg (fun w : Lift => w.1.1) he)
    rcases hHit with haHit | hbHit
    · have hTwo := sideHit_two lift hLift L s.left hs.left_mem a line y
        (hLeft.closed s.left hs.left_mem s.y a haRead y hy hAtA.1) haHit
      have hOne := ownFace_pos lift R s.right hs.right_mem (line.eval y, y)
      change 3 ≤ _ + _
      exact Nat.add_le_add hTwo hOne
    · have hTwo := sideHit_two lift hLift R s.right hs.right_mem b line y
        (hRight.closed s.right hs.right_mem s.y b hbRead y hy hAtB.1) hbHit
      have hOne := ownFace_pos lift L s.left hs.left_mem (line.eval y, y)
      change 3 ≤ _ + _
      exact Nat.add_le_add hOne hTwo

end ConvexLean.AreaEnvelope
