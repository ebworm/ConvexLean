import ConvexLean.AreaUpperMergeTape
import ConvexLean.AreaAffineNegativeOrder
import ConvexLean.AreaIndexedBoundaryContacts

/-! Process the sorted tape using one indexed cursor and one output cell
per site. Nested updates only touch the previous and next seam contacts.
Consecutive equal bounds share an output piece. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)
open scoped Classical

structure UpperMergedRow (n : Nat) where
  closedRev : List (BoundaryPiece (Fin n))
  openPiece : Option (BoundaryPiece (Fin n))
  began : Option ℝ
  visible : Bool

def emptyUpperMergedRow (n : Nat) : UpperMergedRow n := ⟨[], none, none, false⟩

def appendUpperMergedRow {n : Nat} (row : UpperMergedRow n) (y : ℝ) (next : Option (BoundaryPiece (Fin n))) :
    Counted (UpperMergedRow n × Bool) :=
  match next, row.openPiece with
  | none, _ => ⟨({row with visible := false}, row.visible), 8⟩
  | some p, none => ⟨(⟨row.closedRev, some {p with endsAt := none}, some y, true⟩, true), 16⟩
  | some p, some old =>
    if p.west = old.west ∧ p.east = old.east then ⟨({row with visible := true}, !row.visible), 32⟩
    else if row.began = some y then ⟨(⟨row.closedRev, some {p with endsAt := none}, some y, true⟩, !row.visible), 40⟩
    else ⟨(⟨{old with endsAt := some y} :: row.closedRev, some {p with endsAt := none}, some y, true⟩, true), 48⟩

theorem appendUpperMergedRow_visibility {n : Nat} (row : UpperMergedRow n) (y : ℝ) (next : Option (BoundaryPiece (Fin n))) :
    (appendUpperMergedRow row y next).out.1.visible = next.isSome := by
  unfold appendUpperMergedRow
  split
  · rfl
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem appendUpperMergedRow_work {n : Nat} (row : UpperMergedRow n) (y : ℝ) (next : Option (BoundaryPiece (Fin n))) :
    (appendUpperMergedRow row y next).steps ≤ 48 := by
  unfold appendUpperMergedRow
  split
  · change 8 ≤ (48 : Nat)
    decide
  · change 16 ≤ (48 : Nat)
    decide
  · split
    · change 32 ≤ (48 : Nat)
      decide
    · split
      · change 40 ≤ (48 : Nat)
        decide
      · change 48 ≤ (48 : Nat)
        decide

private theorem classifyUpperAfter_work {V : Type*} (p : BoundaryPiece V) (other : V) (line : AffineLine) (y : ℝ) :
    (classifySeamLeftAfter p other line y).steps ≤ 76 ∧ (classifySeamRightAfter p other line y).steps ≤ 76 := by
  constructor <;> simp only [classifySeamLeftAfter, classifySeamRightAfter]
  all_goals
    split
    · change 40 ≤ (76 : Nat)
      decide
    · split
      · change 64 ≤ (76 : Nat)
        decide
      · change 76 ≤ (76 : Nat)
        decide

structure UpperRowMergeState (n : Nat) where
  child : Array (BoundaryCursorData (Fin n))
  output : Array (UpperMergedRow n)
  capsRev : List (UpperMergeMarker n)
  left : Fin n
  right : Fin n

def chooseUpperRowAfter {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (left right owner : Fin n) (y : ℝ) (row : BoundaryCursorData (Fin n)) : Counted (Option (BoundaryPiece (Fin n))) :=
  let line := bridgeLine (lift left) (lift right)
  match row.remaining.head? with
  | none => ⟨none, 4⟩
  | some p => if isLeft owner then classifySeamLeftAfter p right line y else classifySeamRightAfter p left line y

def updateUpperRowAfter {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (state : UpperRowMergeState n) (y : ℝ) (owner : Fin n) : Counted (UpperRowMergeState n) :=
  let read := seekBoundaryContacts state.child y (fun _ => false) owner
  let row := read.out.1.getD owner.val (emptyBoundaryCursor _)
  let picked := chooseUpperRowAfter lift isLeft state.left state.right owner y row
  let kept := picked.out.filter (fun p => positiveWidthAfter p y)
  let current := state.output.getD owner.val (emptyUpperMergedRow n)
  let update := appendUpperMergedRow current y kept
  let caps := if update.out.2 then ⟨y, .childCap owner⟩ :: state.capsRev else state.capsRev
  ⟨{state with child := read.out.1, output := state.output.setIfInBounds owner.val update.out.1, capsRev := caps},
    read.steps + picked.steps + update.steps + 72⟩

theorem updateUpperRowAfter_work {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (state : UpperRowMergeState n) (y : ℝ) (owner : Fin n) (hSize : state.child.size = n) :
    let result := updateUpperRowAfter lift isLeft state y owner
    result.out.child.size = n ∧ result.out.output.size = state.output.size ∧
      result.steps + 12 * indexedBoundaryWork n result.out.child ≤ 12 * indexedBoundaryWork n state.child + 344 := by
  let read := seekBoundaryContacts state.child y (fun _ => false) owner
  let row := read.out.1.getD owner.val (emptyBoundaryCursor _)
  let picked := chooseUpperRowAfter lift isLeft state.left state.right owner y row
  let kept := picked.out.filter (fun p => positiveWidthAfter p y)
  let current := state.output.getD owner.val (emptyUpperMergedRow n)
  let update := appendUpperMergedRow current y kept
  have hRead := seekBoundaryContacts_work state.child hSize y (fun _ => false) owner
  have hSize' := (seekBoundaryContacts_lookup state.child hSize y (fun _ => false) owner owner).1
  have hPick : picked.steps ≤ 76 := by
    simp only [picked, chooseUpperRowAfter]
    split
    · change 4 ≤ (76 : Nat)
      decide
    · split
      · exact (classifyUpperAfter_work _ _ _ _).1
      · exact (classifyUpperAfter_work _ _ _ _).2
  have hUpdate := appendUpperMergedRow_work current y kept
  change read.steps + 12 * indexedBoundaryWork n read.out.1 = 12 * indexedBoundaryWork n state.child + 148 at hRead
  change update.steps ≤ 48 at hUpdate
  refine ⟨hSize', by simp [updateUpperRowAfter], ?_⟩
  change read.steps + picked.steps + update.steps + 72 + 12 * indexedBoundaryWork n read.out.1 ≤
    12 * indexedBoundaryWork n state.child + 344
  omega

def applyUpperMergeMarker {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (state : UpperRowMergeState n) (marker : UpperMergeMarker n) : Counted (UpperRowMergeState n) :=
  match marker.job with
  | .childCap owner => updateUpperRowAfter lift isLeft state marker.ordinate owner
  | .seamChange oldLeft oldRight newLeft newRight =>
    let moved := {state with left := newLeft, right := newRight}
    let a := updateUpperRowAfter lift isLeft moved marker.ordinate oldLeft
    let b := updateUpperRowAfter lift isLeft a.out marker.ordinate oldRight
    let c := updateUpperRowAfter lift isLeft b.out marker.ordinate newLeft
    let d := updateUpperRowAfter lift isLeft c.out marker.ordinate newRight
    ⟨d.out, a.steps + b.steps + c.steps + d.steps + 16⟩

def runUpperMergeTape {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool) :
    List (UpperMergeMarker n) → UpperRowMergeState n → Counted (UpperRowMergeState n)
  | [], state => ⟨state, 4⟩
  | marker :: tail, state =>
    let changed := applyUpperMergeMarker lift isLeft state marker
    let rest := runUpperMergeTape lift isLeft tail changed.out
    ⟨rest.out, changed.steps + rest.steps + 8⟩

theorem applyUpperMergeMarker_work {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (state : UpperRowMergeState n) (marker : UpperMergeMarker n) (hSize : state.child.size = n) :
    let result := applyUpperMergeMarker lift isLeft state marker
    result.out.child.size = n ∧ result.out.output.size = state.output.size ∧
      result.steps + 12 * indexedBoundaryWork n result.out.child ≤ 12 * indexedBoundaryWork n state.child + 1392 := by
  cases hJob : marker.job with
  | childCap owner =>
    obtain ⟨hA, hOutput, hWork⟩ := updateUpperRowAfter_work lift isLeft state marker.ordinate owner hSize
    simp only [applyUpperMergeMarker, hJob]
    exact ⟨hA, hOutput, hWork.trans (by omega)⟩
  | seamChange oldLeft oldRight newLeft newRight =>
    let moved := {state with left := newLeft, right := newRight}
    let a := updateUpperRowAfter lift isLeft moved marker.ordinate oldLeft
    let b := updateUpperRowAfter lift isLeft a.out marker.ordinate oldRight
    let c := updateUpperRowAfter lift isLeft b.out marker.ordinate newLeft
    let d := updateUpperRowAfter lift isLeft c.out marker.ordinate newRight
    obtain ⟨hA, hOutA, hWorkA⟩ := updateUpperRowAfter_work lift isLeft moved marker.ordinate oldLeft hSize
    obtain ⟨hB, hOutB, hWorkB⟩ := updateUpperRowAfter_work lift isLeft a.out marker.ordinate oldRight hA
    obtain ⟨hC, hOutC, hWorkC⟩ := updateUpperRowAfter_work lift isLeft b.out marker.ordinate newLeft hB
    obtain ⟨hD, hOutD, hWorkD⟩ := updateUpperRowAfter_work lift isLeft c.out marker.ordinate newRight hC
    change a.steps + 12 * indexedBoundaryWork n a.out.child ≤ 12 * indexedBoundaryWork n state.child + 344 at hWorkA
    change b.steps + 12 * indexedBoundaryWork n b.out.child ≤ 12 * indexedBoundaryWork n a.out.child + 344 at hWorkB
    change c.steps + 12 * indexedBoundaryWork n c.out.child ≤ 12 * indexedBoundaryWork n b.out.child + 344 at hWorkC
    change d.steps + 12 * indexedBoundaryWork n d.out.child ≤ 12 * indexedBoundaryWork n c.out.child + 344 at hWorkD
    simp only [applyUpperMergeMarker, hJob]
    refine ⟨hD, hOutD.trans (hOutC.trans (hOutB.trans hOutA)), ?_⟩
    change a.steps + b.steps + c.steps + d.steps + 16 + 12 * indexedBoundaryWork n d.out.child ≤ _
    omega

theorem runUpperMergeTape_work {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (state : UpperRowMergeState n) (tape : List (UpperMergeMarker n)) (hSize : state.child.size = n) :
    let result := runUpperMergeTape lift isLeft tape state
    result.out.child.size = n ∧ result.out.output.size = state.output.size ∧
      result.steps + 12 * indexedBoundaryWork n result.out.child ≤ 12 * indexedBoundaryWork n state.child + 1400 * tape.length + 4 := by
  induction tape generalizing state with
  | nil =>
    refine ⟨hSize, rfl, ?_⟩
    change 4 + 12 * indexedBoundaryWork n state.child ≤ 12 * indexedBoundaryWork n state.child + 1400 * 0 + 4
    omega
  | cons marker tail ih =>
    let changed := applyUpperMergeMarker lift isLeft state marker
    let rest := runUpperMergeTape lift isLeft tail changed.out
    obtain ⟨hSize', hOutput, hWork⟩ := applyUpperMergeMarker_work lift isLeft state marker hSize
    obtain ⟨hFinalSize, hFinalOutput, hFinalWork⟩ := ih changed.out hSize'
    change changed.steps + 12 * indexedBoundaryWork n changed.out.child ≤ 12 * indexedBoundaryWork n state.child + 1392 at hWork
    change rest.steps + 12 * indexedBoundaryWork n rest.out.child ≤
      12 * indexedBoundaryWork n changed.out.child + 1400 * tail.length + 4 at hFinalWork
    refine ⟨hFinalSize, hFinalOutput.trans hOutput, ?_⟩
    change changed.steps + rest.steps + 8 + 12 * indexedBoundaryWork n rest.out.child ≤
      12 * indexedBoundaryWork n state.child + 1400 * (tail.length + 1) + 4
    omega

end ConvexLean.AreaEnvelope
