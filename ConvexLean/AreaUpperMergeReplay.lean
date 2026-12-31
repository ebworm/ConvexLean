import ConvexLean.AreaUpperMergeWrites

/-! A row update observes the exact original child cursor at its marker.
Repeating the same visit at a simultaneous event cannot add a cap. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

theorem appendUpperMergedRow_replay {n : Nat} (r : UpperMergedRow n) (y : ℝ) (picked : Option (BoundaryPiece (Fin n))) :
    let first := (appendUpperMergedRow r y picked).out.1
    (appendUpperMergedRow first y picked).out = (first, false) := by
  cases picked with
  | none => simp [appendUpperMergedRow]
  | some p =>
    cases he : r.openPiece with
    | none => simp [appendUpperMergedRow, he]
    | some old =>
      have hOpen : r.openPiece = some old := he
      by_cases hSame : p.west = old.west ∧ p.east = old.east
      · simp [appendUpperMergedRow, hOpen, hSame]
      · by_cases hBegan : r.began = some y <;> simp [appendUpperMergedRow, hOpen, hSame, hBegan]

theorem updateUpperRowAfter_at {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (state : UpperRowMergeState n) (owner : Fin n) (y : ℝ) (hChild : state.child.size = n)
    (hOutput : state.output.size = n) :
    let row := boundaryCursorAt state.child y owner
    let picked := chooseUpperRowAfter lift isLeft state.left state.right owner y row
    let current := state.output.getD owner.val (emptyUpperMergedRow n)
    let result := updateUpperRowAfter lift isLeft state y owner
    result.out.output.getD owner.val (emptyUpperMergedRow n) =
      (appendUpperMergedRow current y (picked.out.filter (fun p => positiveWidthAfter p y))).out.1 := by
  let read := seekBoundaryContacts state.child y (fun _ => false) owner
  let row := read.out.1.getD owner.val (emptyBoundaryCursor _)
  let picked := chooseUpperRowAfter lift isLeft state.left state.right owner y row
  let current := state.output.getD owner.val (emptyUpperMergedRow n)
  let update := appendUpperMergedRow current y (picked.out.filter (fun p => positiveWidthAfter p y))
  have hRead : row = boundaryCursorAt state.child y owner :=
    (seekBoundaryContacts_lookup state.child hChild y (fun _ => false) owner owner).2.trans (ite_eq_left rfl)
  have hBound : owner.val < state.output.size := owner.isLt.trans_eq hOutput.symm
  have hNext : owner.val < (state.output.setIfInBounds owner.val update.out.1).size := by simpa using hBound
  change (state.output.setIfInBounds owner.val update.out.1).getD owner.val (emptyUpperMergedRow n) = _
  rw [← Array.getElem_eq_getD (h := hNext), Array.getElem_setIfInBounds_self]
  change (appendUpperMergedRow current y ((chooseUpperRowAfter lift isLeft state.left state.right owner y row).out.filter
    (fun p => positiveWidthAfter p y))).out.1 = _
  rw [hRead]

def UpperMergeJob.mentions {n : Nat} : UpperMergeJob n → Fin n → Prop
  | .childCap owner, site => site = owner
  | .seamChange a b c d, site => site = a ∨ site = b ∨ site = c ∨ site = d

theorem applyUpperMergeMarker_untouched {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (state : UpperRowMergeState n) (marker : UpperMergeMarker n) (i : Fin n)
    (hSkip : ¬ marker.job.mentions i) (hChild : state.child.size = n) (hOutput : state.output.size = n) :
    (applyUpperMergeMarker lift isLeft state marker).out.output.getD i.val (emptyUpperMergedRow n) =
      state.output.getD i.val (emptyUpperMergedRow n) := by
  cases he : marker.job with
  | childCap owner =>
    simp only [he, UpperMergeJob.mentions] at hSkip
    simp only [applyUpperMergeMarker, he]
    exact updateUpperRowAfter_other lift isLeft state owner i marker.ordinate (fun he => hSkip he.symm) hOutput
  | seamChange oldLeft oldRight newLeft newRight =>
    have hNe (owner : Fin n) (h : i = oldLeft ∨ i = oldRight ∨ i = newLeft ∨ i = newRight) : False := by
      apply hSkip
      simpa only [he, UpperMergeJob.mentions] using h
    let moved := {state with left := newLeft, right := newRight}
    let a := updateUpperRowAfter lift isLeft moved marker.ordinate oldLeft
    let b := updateUpperRowAfter lift isLeft a.out marker.ordinate oldRight
    let c := updateUpperRowAfter lift isLeft b.out marker.ordinate newLeft
    let d := updateUpperRowAfter lift isLeft c.out marker.ordinate newRight
    obtain ⟨haSize, haOut, _⟩ := updateUpperRowAfter_work lift isLeft moved marker.ordinate oldLeft hChild
    obtain ⟨hbSize, hbOut, _⟩ := updateUpperRowAfter_work lift isLeft a.out marker.ordinate oldRight haSize
    obtain ⟨_, hcOut, _⟩ := updateUpperRowAfter_work lift isLeft b.out marker.ordinate newLeft hbSize
    have ha := updateUpperRowAfter_other lift isLeft moved oldLeft i marker.ordinate (fun h => hNe oldLeft (Or.inl h.symm)) hOutput
    have hb := updateUpperRowAfter_other lift isLeft a.out oldRight i marker.ordinate
      (fun h => hNe oldRight (Or.inr (Or.inl h.symm))) (haOut.trans hOutput)
    have hc := updateUpperRowAfter_other lift isLeft b.out newLeft i marker.ordinate
      (fun h => hNe newLeft (Or.inr (Or.inr (Or.inl h.symm)))) (hbOut.trans (haOut.trans hOutput))
    have hd := updateUpperRowAfter_other lift isLeft c.out newRight i marker.ordinate
      (fun h => hNe newRight (Or.inr (Or.inr (Or.inr h.symm)))) (hcOut.trans (hbOut.trans (haOut.trans hOutput)))
    exact (by simp only [applyUpperMergeMarker, he]; exact hd.trans (hc.trans (hb.trans ha)))

def UpperMergeJob.outgoingPair {n : Nat} (job : UpperMergeJob n) (pair : Fin n × Fin n) : Fin n × Fin n :=
  match job with
  | .childCap _ => pair
  | .seamChange _ _ c d => (c, d)

theorem applyUpperMergeMarker_pair {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (state : UpperRowMergeState n) (marker : UpperMergeMarker n) :
    let result := (applyUpperMergeMarker lift isLeft state marker).out
    (result.left, result.right) = marker.job.outgoingPair (state.left, state.right) := by
  cases he : marker.job <;> simp only [applyUpperMergeMarker, he, UpperMergeJob.outgoingPair, updateUpperRowAfter]

theorem applyUpperMergeMarker_future {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (state : UpperRowMergeState n) (marker : UpperMergeMarker n) (i : Fin n) {later : ℝ}
    (hTime : marker.ordinate ≤ later) (hChild : state.child.size = n) :
    boundaryCursorAt (applyUpperMergeMarker lift isLeft state marker).out.child later i =
      boundaryCursorAt state.child later i := by
  cases he : marker.job with
  | childCap owner =>
    simp only [applyUpperMergeMarker, he]
    exact updateUpperRowAfter_future lift isLeft state owner i hTime hChild
  | seamChange a b c d =>
    let moved := {state with left := c, right := d}
    let first := updateUpperRowAfter lift isLeft moved marker.ordinate a
    let second := updateUpperRowAfter lift isLeft first.out marker.ordinate b
    let third := updateUpperRowAfter lift isLeft second.out marker.ordinate c
    have ha := updateUpperRowAfter_future lift isLeft moved a i hTime hChild
    have hSizeA := (updateUpperRowAfter_work lift isLeft moved marker.ordinate a hChild).1
    have hb := updateUpperRowAfter_future lift isLeft first.out b i hTime hSizeA
    have hSizeB := (updateUpperRowAfter_work lift isLeft first.out marker.ordinate b hSizeA).1
    have hc := updateUpperRowAfter_future lift isLeft second.out c i hTime hSizeB
    have hSizeC := (updateUpperRowAfter_work lift isLeft second.out marker.ordinate c hSizeB).1
    have hd := updateUpperRowAfter_future lift isLeft third.out d i hTime hSizeC
    simp only [applyUpperMergeMarker, he]
    exact hd.trans (hc.trans (hb.trans ha))

end ConvexLean.AreaEnvelope
