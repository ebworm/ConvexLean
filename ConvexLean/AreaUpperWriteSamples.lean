import ConvexLean.AreaUpperAssembledReplay

/-! Every stored piece remembers an interval that contained a good
ordinate. This invariant tracks the physical coalescing and replaces
at repeated marker ordinates. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

def StrictlyAfterCap (lower : Option ℝ) (y : ℝ) : Prop :=
  ∀ t, lower = some t → t < y

def StrictlyBeforeCap (upper : Option ℝ) (y : ℝ) : Prop :=
  ∀ t, upper = some t → y < t

def UpperReversedSamples {V : Type*} (good : ℝ → Prop) : List (BoundaryPiece V) → Prop
  | [] => True
  | p :: earlier =>
    (∃ y, good y ∧ StrictlyAfterCap (earlier.head?.bind BoundaryPiece.endsAt) y ∧ StrictlyBeforeCap p.endsAt y) ∧
      UpperReversedSamples good earlier

structure UpperWriteSamples {n : Nat} (good : ℝ → Prop) (row : UpperMergedRow n) : Prop where
  closed : UpperReversedSamples good row.closedRev
  open_sample : ∀ p, row.openPiece = some p → ∀ upper, StrictlyAfterCap row.began upper →
    ∃ y < upper, good y ∧ StrictlyAfterCap row.began y

theorem upperReversedSamples_at {V : Type*} (good : ℝ → Prop) (later earlier : List (BoundaryPiece V))
    (p : BoundaryPiece V) (h : UpperReversedSamples good (later ++ p :: earlier)) :
    ∃ y, good y ∧ StrictlyAfterCap (earlier.head?.bind BoundaryPiece.endsAt) y ∧ StrictlyBeforeCap p.endsAt y := by
  induction later with
  | nil => exact h.1
  | cons q tail ih => exact ih h.2

theorem upperReversedSamples_at_forward {V : Type*} (good : ℝ → Prop) (before after : List (BoundaryPiece V))
    (p : BoundaryPiece V) (h : UpperReversedSamples good (before ++ p :: after).reverse) :
    ∃ y, good y ∧ StrictlyAfterCap (before.getLast?.bind BoundaryPiece.endsAt) y ∧ StrictlyBeforeCap p.endsAt y := by
  have hOrder : (before ++ p :: after).reverse = after.reverse ++ p :: before.reverse := by
    simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append, List.nil_append]
  rw [hOrder] at h
  simpa only [List.head?_reverse] using upperReversedSamples_at good after.reverse before.reverse p h

private theorem UpperWriteChronology.after_last_cap {n : Nat} {row : UpperMergedRow n} {current y : ℝ}
    (h : UpperWriteChronology row current) (hy : StrictlyAfterCap row.began y) :
    StrictlyAfterCap (row.closedRev.head?.bind BoundaryPiece.endsAt) y := by
  intro cap hCap
  cases he : row.closedRev.head? with
  | none => simp [he] at hCap
  | some p =>
    have hMember := List.mem_of_head? he
    obtain ⟨endY, hEnd, hBefore⟩ := h.previous p hMember
    simp only [he, Option.bind_some] at hCap
    have hTime : endY = cap := Option.some.inj (hEnd.symm.trans hCap)
    cases hStart : row.began with
    | none => simp [h.noEarlier hStart] at hMember
    | some first => exact (hTime.symm ▸ hBefore first hStart).trans_lt (hy first hStart)

private theorem upperStartWriteSamples {n : Nat} (good : ℝ → Prop) (row : UpperMergedRow n) (point : ℝ)
    (p : BoundaryPiece (Fin n)) (hClosed : UpperReversedSamples good row.closedRev)
    (hNear : ∀ y > point, ∃ t ∈ Set.Ioo point y, good t) :
    UpperWriteSamples good ⟨row.closedRev, some {p with endsAt := none}, some point, true⟩ := by
  refine ⟨hClosed, fun q hq upper hUpper => ?_⟩
  obtain ⟨y, hy, hGood⟩ := hNear upper (hUpper point rfl)
  exact ⟨y, hy.2, hGood, fun t ht => (Option.some.inj ht) ▸ hy.1⟩

theorem appendUpperMergedRow_samples {n : Nat} (good : ℝ → Prop) (row : UpperMergedRow n) (ordinate : ℝ)
    (picked : Option (BoundaryPiece (Fin n))) (hOrder : UpperWriteChronology row ordinate) (h : UpperWriteSamples good row)
    (hNear : picked.isSome = true → ∀ upper > ordinate, ∃ y ∈ Set.Ioo ordinate upper, good y) :
    UpperWriteSamples good (appendUpperMergedRow row ordinate picked).out.1 := by
  cases picked with
  | none => exact ⟨h.closed, h.open_sample⟩
  | some piece =>
    have hFresh := hNear (show (some piece).isSome = true from rfl)
    cases he : row.openPiece with
    | none =>
      simp only [appendUpperMergedRow, he]
      exact upperStartWriteSamples good row ordinate piece h.closed hFresh
    | some previous =>
      by_cases hSame : piece.west = previous.west ∧ piece.east = previous.east
      · simp only [appendUpperMergedRow, he, ite_eq_left hSame]
        exact ⟨h.closed, fun q hq => h.open_sample q (he.trans hq)⟩
      · by_cases hBegan : row.began = some ordinate
        · simp only [appendUpperMergedRow, he, ite_eq_right hSame, ite_eq_left hBegan]
          exact upperStartWriteSamples good row ordinate piece h.closed hFresh
        · simp only [appendUpperMergedRow, he, ite_eq_right hSame, ite_eq_right hBegan]
          have hStart : StrictlyAfterCap row.began ordinate := fun start hs =>
            (hOrder.began start hs).lt_of_ne (fun he => hBegan (hs.trans (congrArg some he)))
          obtain ⟨y, hy, hGood, hBeganY⟩ := h.open_sample previous he ordinate hStart
          let finished := {previous with endsAt := some ordinate}
          have hLast : UpperReversedSamples good (finished :: row.closedRev) :=
            ⟨⟨y, hGood, hOrder.after_last_cap hBeganY, fun cap hc => (Option.some.inj hc) ▸ hy⟩, h.closed⟩
          exact upperStartWriteSamples good {row with closedRev := finished :: row.closedRev} ordinate piece hLast hFresh

theorem finishedUpperMergedRow_samples {n : Nat} (good : ℝ → Prop) (row : UpperMergedRow n) (time : ℝ)
    (hOrder : UpperWriteChronology row time) (h : UpperWriteSamples good row) :
    UpperReversedSamples good (row.closedRev.reverse ++ row.openPiece.toList).reverse := by
  rw [List.reverse_append, List.reverse_reverse]
  cases he : row.openPiece with
  | none => simpa only [he, Option.toList_none, List.reverse_nil, List.nil_append] using h.closed
  | some p =>
    have hLimit : StrictlyAfterCap row.began (time + 1) := fun t ht =>
      (hOrder.began t ht).trans_lt (by linarith)
    obtain ⟨y, _, hy, hStart⟩ := h.open_sample p he (time + 1) hLimit
    simp only [Option.toList_some, List.reverse_singleton, List.singleton_append]
    exact ⟨⟨y, hy, hOrder.after_last_cap hStart, fun t ht => by simp [hOrder.openEnd p he] at ht⟩, h.closed⟩

end ConvexLean.AreaEnvelope
