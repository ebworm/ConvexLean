import ConvexLean.AreaUpperMergeRows
import ConvexLean.AreaFullUpperSweep
import ConvexLean.AreaUpperMergeWrites

/-! Initialize the row merge on the unbounded first interval, process
its cap and seam tape, and return forward rows and cap markers. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)

def initializeUpperMergedRow {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (rows : Array (BoundaryCursorData (Fin n))) (left right owner : Fin n) : UpperMergedRow n :=
  let line := bridgeLine (lift left) (lift right)
  let row := rows.getD owner.val (emptyBoundaryCursor _)
  let initial := row.remaining.head?.bind fun piece =>
    if isLeft owner then (classifySeamLeftNegative piece right line).out else (classifySeamRightNegative piece left line).out
  let positive := initial.filter positiveWidthNegative
  ⟨[], positive.map (fun p => {p with endsAt := none}), none, positive.isSome⟩

def initializeUpperRowMerge {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (rows : Array (BoundaryCursorData (Fin n))) (left right : Fin n) : Counted (UpperRowMergeState n) :=
  let output := Array.ofFn (initializeUpperMergedRow lift isLeft rows left right)
  ⟨⟨rows, output, [], left, right⟩, 112 * n + 16⟩

theorem initializeUpperRowMerge_shape {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (rows : Array (BoundaryCursorData (Fin n))) (left right : Fin n) :
    (initializeUpperRowMerge lift isLeft rows left right).out.child = rows ∧
    (initializeUpperRowMerge lift isLeft rows left right).out.output.size = n := by
  simp [initializeUpperRowMerge]

def finishUpperMergedRows {n : Nat} : List (UpperMergedRow n) → Counted (List (BoundaryCursorData (Fin n)))
  | [] => ⟨[], 4⟩
  | row :: tail =>
    let rest := finishUpperMergedRows tail
    let pieces := row.closedRev.reverse ++ row.openPiece.toList
    ⟨⟨none, pieces⟩ :: rest.out, rest.steps + 16 * row.closedRev.length + 20⟩

theorem finishUpperMergedRows_work {n : Nat} (rows : List (UpperMergedRow n)) :
    let result := finishUpperMergedRows rows
    result.out.length = rows.length ∧ result.steps = 16 * (rows.map (fun row => row.closedRev.length)).sum +
      20 * rows.length + 4 := by
  induction rows with
  | nil => simp [finishUpperMergedRows]
  | cons row tail ih =>
    obtain ⟨hLen, hSteps⟩ := ih
    simp only [finishUpperMergedRows, List.length_cons, List.map_cons, List.sum_cons, hLen]
    exact ⟨True.intro, by omega⟩

structure AssembledUpperRows (n : Nat) where
  rows : Array (BoundaryCursorData (Fin n))
  caps : List (UpperMergeMarker n)

def assembleUpperRows {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (rows : Array (BoundaryCursorData (Fin n))) (leftCaps rightCaps : List (UpperMergeMarker n))
    (seam : FullUpperSweep n) : Counted (AssembledUpperRows n) :=
  let start := initializeUpperRowMerge lift isLeft rows seam.seed.left seam.seed.right
  let switches := seamSwitchMarkers seam.seed.left seam.seed.right seam.sweep.segments
  let tape := prepareUpperMergeTape leftCaps rightCaps switches.out
  let visited := runUpperMergeTape lift isLeft tape.out start.out
  let finish := finishUpperMergedRows visited.out.output.toList
  ⟨⟨finish.out.toArray, visited.out.capsRev.reverse⟩, start.steps + switches.steps + tape.steps + visited.steps +
    finish.steps + 8 * visited.out.capsRev.length + 8 * visited.out.output.size + 20⟩

theorem finishUpperMergedRows_mass {n : Nat} (rows : List (UpperMergedRow n)) :
    (rows.map fun row => row.closedRev.length).sum ≤
      ((finishUpperMergedRows rows).out.map fun row => row.remaining.length).sum := by
  induction rows with
  | nil => simp [finishUpperMergedRows]
  | cons row tail ih =>
    have hHere : row.closedRev.length ≤ (row.closedRev.reverse ++ row.openPiece.toList).length := by
      simp only [List.length_append, List.length_reverse]
      omega
    exact Nat.add_le_add hHere ih

set_option maxHeartbeats 550000 in
theorem assembleUpperRows_work {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (rows : Array (BoundaryCursorData (Fin n))) (hSize : rows.size = n)
    (leftCaps rightCaps : List (UpperMergeMarker n)) (seam : FullUpperSweep n)
    (hChain : BridgeChain seam.sweep.segments seam.seed.ordinate)
    (hLeft : leftCaps.Pairwise (fun p q => p.ordinate ≤ q.ordinate))
    (hRight : rightCaps.Pairwise (fun p q => p.ordinate ≤ q.ordinate)) :
    let result := assembleUpperRows lift isLeft rows leftCaps rightCaps seam
    let markers := leftCaps.length + rightCaps.length + seam.sweep.segments.length
    result.out.rows.size = n ∧ (result.out.caps.Pairwise fun a b => a.ordinate ≤ b.ordinate) ∧
      result.out.caps.length ≤ 4 * markers ∧
      result.steps ≤ 12 * indexedBoundaryWork n rows + 1488 * markers +
        16 * (result.out.rows.toList.map fun row => row.remaining.length).sum + 140 * n + 60 := by
  let start := initializeUpperRowMerge lift isLeft rows seam.seed.left seam.seed.right
  let switches := seamSwitchMarkers seam.seed.left seam.seed.right seam.sweep.segments
  let tape := prepareUpperMergeTape leftCaps rightCaps switches.out
  let visited := runUpperMergeTape lift isLeft tape.out start.out
  let finish := finishUpperMergedRows visited.out.output.toList
  obtain ⟨hInitial, hOutput⟩ := initializeUpperRowMerge_shape lift isLeft rows seam.seed.left seam.seed.right
  obtain ⟨hSorted, _, hSwitchLen, hSwitchWork⟩ := seamSwitchMarkers_verified seam.sweep.segments seam.seed.ordinate hChain
    seam.seed.left seam.seed.right
  obtain ⟨hTapeSorted, _, hTapeLen, hTapeWork⟩ := prepareUpperMergeTape_verified leftCaps rightCaps switches.out hLeft hRight hSorted
  have hStartSize : start.out.child.size = n := (congrArg Array.size hInitial).trans hSize
  obtain ⟨_, hOutputFinal, hVisit⟩ := runUpperMergeTape_work lift isLeft start.out tape.out hStartSize
  have hCaps := runUpperMergeTape_caps_bound lift isLeft start.out tape.out
  obtain ⟨hFinishLen, hFinishWork⟩ := finishUpperMergedRows_work visited.out.output.toList
  have hMass := finishUpperMergedRows_mass visited.out.output.toList
  have hOutSize : visited.out.output.size = n := hOutputFinal.trans hOutput
  change finish.out.length = visited.out.output.toList.length at hFinishLen
  simp only [Array.length_toList, hOutSize] at hFinishLen
  have hChild : indexedBoundaryWork n start.out.child = indexedBoundaryWork n rows := congrArg (indexedBoundaryWork n) hInitial
  change switches.out.length ≤ seam.sweep.segments.length at hSwitchLen
  change switches.steps ≤ 24 * seam.sweep.segments.length + 4 at hSwitchWork
  change tape.out.length = leftCaps.length + rightCaps.length + switches.out.length at hTapeLen
  change tape.steps ≤ 56 * (leftCaps.length + rightCaps.length) + 28 * switches.out.length + 12 at hTapeWork
  change visited.steps + 12 * indexedBoundaryWork n visited.out.child ≤ 12 * indexedBoundaryWork n start.out.child +
    1400 * tape.out.length + 4 at hVisit
  rw [hChild] at hVisit
  change visited.out.capsRev.length ≤ 0 + 4 * tape.out.length at hCaps
  change finish.steps = 16 * (visited.out.output.toList.map (fun row => row.closedRev.length)).sum +
    20 * visited.out.output.toList.length + 4 at hFinishWork
  simp only [Array.length_toList, hOutSize] at hFinishWork
  change (visited.out.output.toList.map fun row => row.closedRev.length).sum ≤
    (finish.out.map fun row => row.remaining.length).sum at hMass
  refine ⟨?_, ?_, ?_, ?_⟩
  · change finish.out.toArray.size = n
    simpa only [List.size_toArray] using hFinishLen
  · have hEmpty : start.out.capsRev = [] := rfl
    have hOrder := runUpperMergeTape_caps_order lift isLeft start.out tape.out (by simp [hEmpty]) hTapeSorted
      (by simp [hEmpty])
    exact List.pairwise_reverse.mpr hOrder
  · change visited.out.capsRev.reverse.length ≤ _
    rw [List.length_reverse]
    omega
  · change 112 * n + 16 + switches.steps + tape.steps + visited.steps + finish.steps +
      8 * visited.out.capsRev.length + 8 * visited.out.output.size + 20 ≤
        12 * indexedBoundaryWork n rows + 1488 * (leftCaps.length + rightCaps.length + seam.sweep.segments.length) +
        16 * (finish.out.toArray.toList.map (fun row => row.remaining.length)).sum + 140 * n + 60
    simp only [hOutSize]
    omega

end ConvexLean.AreaEnvelope
