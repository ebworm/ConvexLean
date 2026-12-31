import ConvexLean.AreaUpperMergeReplay
import ConvexLean.AreaBoundaryNeighborhood

/-! Physical row writes have strictly increasing caps. Reclassification
at the same marker replaces the current piece without closing it. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

structure UpperWriteChronology {n : Nat} (row : UpperMergedRow n) (current : ℝ) : Prop where
  ordered : row.closedRev.reverse.Pairwise BoundaryPiece.endsBefore
  previous : ∀ p ∈ row.closedRev, ∃ y, p.endsAt = some y ∧ ∀ t, row.began = some t → y ≤ t
  began : ∀ t, row.began = some t → t ≤ current
  noEarlier : row.began = none → row.closedRev = []
  openEnd : ∀ p, row.openPiece = some p → p.endsAt = none

theorem UpperWriteChronology.time {n : Nat} {row : UpperMergedRow n} {a b : ℝ}
    (h : UpperWriteChronology row a) (hab : a ≤ b) : UpperWriteChronology row b :=
  ⟨h.ordered, h.previous, fun t ht => (h.began t ht).trans hab, h.noEarlier, h.openEnd⟩

private theorem writeStarted {n : Nat} (row : UpperMergedRow n) (piece : BoundaryPiece (Fin n)) (y : ℝ)
    (h : UpperWriteChronology row y) :
    UpperWriteChronology ⟨row.closedRev, some {piece with endsAt := none}, some y, true⟩ y := by
  refine ⟨h.ordered, ?_, ?_, by simp, ?_⟩
  · intro p hp
    obtain ⟨endY, hEnd, hLe⟩ := h.previous p hp
    refine ⟨endY, hEnd, fun t ht => ?_⟩
    have he : y = t := Option.some.inj ht
    rw [← he]
    cases hStart : row.began with
    | none => simp [h.noEarlier hStart] at hp
    | some start => exact (hLe start hStart).trans (h.began start hStart)
  · intro t ht
    exact (Option.some.inj ht).ge
  · intro p hp
    cases Option.some.inj hp
    rfl

theorem appendUpperMergedRow_chronology {n : Nat} (row : UpperMergedRow n) (y : ℝ)
    (next : Option (BoundaryPiece (Fin n))) (h : UpperWriteChronology row y) :
    UpperWriteChronology (appendUpperMergedRow row y next).out.1 y := by
  cases next with
  | none => exact ⟨h.ordered, h.previous, h.began, h.noEarlier, h.openEnd⟩
  | some p =>
    cases hOld : row.openPiece with
    | none =>
      simp only [appendUpperMergedRow, hOld]
      exact writeStarted row p y h
    | some old =>
      by_cases hSame : p.west = old.west ∧ p.east = old.east
      · simp only [appendUpperMergedRow, hOld, ite_eq_left hSame]
        exact ⟨h.ordered, h.previous, h.began, h.noEarlier, fun p hp => h.openEnd p (hOld.trans hp)⟩
      · by_cases hNew : row.began = some y
        · simp only [appendUpperMergedRow, hOld, ite_eq_right hSame, ite_eq_left hNew]
          exact writeStarted row p y h
        · simp only [appendUpperMergedRow, hOld, ite_eq_right hSame, ite_eq_right hNew]
          let completed := {old with endsAt := some y}
          have hEarlier (q : BoundaryPiece (Fin n)) (hq : q ∈ row.closedRev) :
              BoundaryPiece.endsBefore q completed := by
            intro a b ha hb
            have hb' : y = b := Option.some.inj hb
            obtain ⟨endY, hEnd, hLe⟩ := h.previous q hq
            have ha' : endY = a := Option.some.inj (hEnd.symm.trans ha)
            rw [← ha', ← hb']
            cases hStart : row.began with
            | none => simp [h.noEarlier hStart] at hq
            | some start =>
              have hLt := (h.began start hStart).lt_of_ne (fun he => hNew (hStart.trans (congrArg some he)))
              exact (hLe start hStart).trans_lt hLt
          refine ⟨?_, ?_, ?_, by simp, ?_⟩
          · change (completed :: row.closedRev).reverse.Pairwise BoundaryPiece.endsBefore
            rw [List.reverse_cons, List.pairwise_append]
            refine ⟨h.ordered, by simp, ?_⟩
            intro q hq cap hc
            cases List.mem_singleton.mp hc
            exact hEarlier q (List.mem_reverse.mp hq)
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hq
            · exact ⟨y, rfl, fun t ht => (Option.some.inj ht).le⟩
            · obtain ⟨z, hz, _⟩ := h.previous q hq
              refine ⟨z, hz, fun t ht => ?_⟩
              have hy : y = t := Option.some.inj ht
              exact (hEarlier q hq z y hz rfl).le.trans hy.le
          · exact fun t ht => (Option.some.inj ht).ge
          · intro last hLast
            cases Option.some.inj hLast
            rfl

theorem finishedUpperMergedRow_order {n : Nat} (row : UpperMergedRow n) (y : ℝ)
    (h : UpperWriteChronology row y) :
    (row.closedRev.reverse ++ row.openPiece.toList).Pairwise BoundaryPiece.endsBefore := by
  rw [List.pairwise_append]
  cases hOpen : row.openPiece with
  | none => simpa [hOpen] using h.ordered
  | some p =>
    refine ⟨h.ordered, by simp, ?_⟩
    intro q hq last hl oldCap newCap hOld hNew
    have he : last = p := by simpa [hOpen] using hl
    rw [he, h.openEnd p hOpen] at hNew
    cases hNew

def UpperRowsChronology {n : Nat} (state : UpperRowMergeState n) (time : ℝ) : Prop :=
  ∀ i : Fin n, UpperWriteChronology (state.output.getD i.val (emptyUpperMergedRow n)) time

theorem updateUpperRowAfter_chronology {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (state : UpperRowMergeState n) (site : Fin n) (y : ℝ) (hChild : state.child.size = n)
    (hOutput : state.output.size = n) (h : UpperRowsChronology state y) :
    UpperRowsChronology (updateUpperRowAfter lift isLeft state y site).out y := by
  intro i
  by_cases he : site = i
  · subst i
    rw [updateUpperRowAfter_at lift isLeft state site y hChild hOutput]
    exact appendUpperMergedRow_chronology _ _ _ (h site)
  · rw [updateUpperRowAfter_other lift isLeft state site i y he hOutput]
    exact h i

theorem applyUpperMergeMarker_chronology {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (state : UpperRowMergeState n) (marker : UpperMergeMarker n) (hChild : state.child.size = n)
    (hOutput : state.output.size = n) (h : UpperRowsChronology state marker.ordinate) :
    UpperRowsChronology (applyUpperMergeMarker lift isLeft state marker).out marker.ordinate := by
  cases hJob : marker.job with
  | childCap owner =>
    simp only [applyUpperMergeMarker, hJob]
    exact updateUpperRowAfter_chronology lift isLeft state owner marker.ordinate hChild hOutput h
  | seamChange oldLeft oldRight newLeft newRight =>
    let moved := {state with left := newLeft, right := newRight}
    let a := updateUpperRowAfter lift isLeft moved marker.ordinate oldLeft
    let b := updateUpperRowAfter lift isLeft a.out marker.ordinate oldRight
    let c := updateUpperRowAfter lift isLeft b.out marker.ordinate newLeft
    obtain ⟨hA, hOutA, _⟩ := updateUpperRowAfter_work lift isLeft moved marker.ordinate oldLeft hChild
    obtain ⟨hB, hOutB, _⟩ := updateUpperRowAfter_work lift isLeft a.out marker.ordinate oldRight hA
    obtain ⟨hC, hOutC, _⟩ := updateUpperRowAfter_work lift isLeft b.out marker.ordinate newLeft hB
    have ha := updateUpperRowAfter_chronology lift isLeft moved oldLeft marker.ordinate hChild hOutput h
    have hb := updateUpperRowAfter_chronology lift isLeft a.out oldRight marker.ordinate hA (hOutA.trans hOutput) ha
    have hc := updateUpperRowAfter_chronology lift isLeft b.out newLeft marker.ordinate hB (hOutB.trans (hOutA.trans hOutput)) hb
    simp only [applyUpperMergeMarker, hJob]
    exact updateUpperRowAfter_chronology lift isLeft c.out newRight marker.ordinate hC
      (hOutC.trans (hOutB.trans (hOutA.trans hOutput))) hc

theorem runUpperMergeTape_chronology {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (tape : List (UpperMergeMarker n)) (state : UpperRowMergeState n) (begin finish : ℝ)
    (hChild : state.child.size = n) (hOutput : state.output.size = n) (h : UpperRowsChronology state begin)
    (hSorted : tape.Pairwise (fun a b => a.ordinate ≤ b.ordinate)) (hTime : begin ≤ finish)
    (hBounds : ∀ m ∈ tape, m.ordinate ∈ Set.Icc begin finish) :
    UpperRowsChronology (runUpperMergeTape lift isLeft tape state).out finish := by
  induction tape generalizing state begin with
  | nil => exact fun i => (h i).time hTime
  | cons m tail ih =>
    let changed := applyUpperMergeMarker lift isLeft state m
    have hm := hBounds m List.mem_cons_self
    have hAt : UpperRowsChronology state m.ordinate := fun i => (h i).time hm.1
    have hChanged := applyUpperMergeMarker_chronology lift isLeft state m hChild hOutput hAt
    obtain ⟨hC, hO, _⟩ := applyUpperMergeMarker_work lift isLeft state m hChild
    obtain ⟨hHead, hTail⟩ := List.pairwise_cons.mp hSorted
    exact ih changed.out m.ordinate hC (hO.trans hOutput) hChanged hTail hm.2 (fun k hk =>
      ⟨hHead k hk, (hBounds k (List.mem_cons_of_mem _ hk)).2⟩)

end ConvexLean.AreaEnvelope
