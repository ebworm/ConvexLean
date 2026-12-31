import ConvexLean.AreaUpperMergeRows
import ConvexLean.AreaIndexedBoundaryReads

/-! Each replay update preserves all future child reads, changes only
the addressed output row, and emits at most one parent cap marker. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)

theorem updateUpperRowAfter_future {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (state : UpperRowMergeState n) (owner i : Fin n) {y later : ℝ} (hTime : y ≤ later)
    (hSize : state.child.size = n) :
    boundaryCursorAt (updateUpperRowAfter lift isLeft state y owner).out.child later i =
      boundaryCursorAt state.child later i :=
  seekBoundaryContacts_cursorAt state.child hSize hTime (fun _ => false) owner i

theorem updateUpperRowAfter_other {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (state : UpperRowMergeState n) (owner i : Fin n) (y : ℝ) (hOther : owner ≠ i) (hSize : state.output.size = n) :
    (updateUpperRowAfter lift isLeft state y owner).out.output.getD i.val (emptyUpperMergedRow n) =
      state.output.getD i.val (emptyUpperMergedRow n) := by
  let result := updateUpperRowAfter lift isLeft state y owner
  have hi : i.val < state.output.size := i.isLt.trans_eq hSize.symm
  have hc : i.val < result.out.output.size := by
    change i.val < (state.output.setIfInBounds owner.val _).size
    simpa using hi
  rw [← Array.getElem_eq_getD (h := hc), ← Array.getElem_eq_getD (h := hi)]
  have hNe : owner.val ≠ i.val := fun h => hOther (Fin.ext h)
  exact Array.getElem_setIfInBounds_ne hi hNe

theorem updateUpperRowAfter_caps {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (state : UpperRowMergeState n) (owner : Fin n) (y : ℝ) :
    let result := updateUpperRowAfter lift isLeft state y owner
    result.out.capsRev = state.capsRev ∨ result.out.capsRev = ⟨y, .childCap owner⟩ :: state.capsRev := by
  unfold updateUpperRowAfter
  dsimp only
  repeat' first | exact Or.inr rfl | exact Or.inl rfl | split

theorem updateUpperRowAfter_caps_bound {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (state : UpperRowMergeState n) (owner : Fin n) (y : ℝ) :
    (updateUpperRowAfter lift isLeft state y owner).out.capsRev.length ≤ state.capsRev.length + 1 := by
  rcases updateUpperRowAfter_caps lift isLeft state owner y with he | he <;> rw [he] <;> simp

theorem applyUpperMergeMarker_caps_bound {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (state : UpperRowMergeState n) (marker : UpperMergeMarker n) :
    (applyUpperMergeMarker lift isLeft state marker).out.capsRev.length ≤ state.capsRev.length + 4 := by
  cases hJob : marker.job with
  | childCap owner =>
    simp only [applyUpperMergeMarker, hJob]
    exact (updateUpperRowAfter_caps_bound lift isLeft state owner marker.ordinate).trans (by omega)
  | seamChange oldLeft oldRight newLeft newRight =>
    let moved := {state with left := newLeft, right := newRight}
    let a := updateUpperRowAfter lift isLeft moved marker.ordinate oldLeft
    let b := updateUpperRowAfter lift isLeft a.out marker.ordinate oldRight
    let c := updateUpperRowAfter lift isLeft b.out marker.ordinate newLeft
    let d := updateUpperRowAfter lift isLeft c.out marker.ordinate newRight
    have ha := updateUpperRowAfter_caps_bound lift isLeft moved oldLeft marker.ordinate
    have hb := updateUpperRowAfter_caps_bound lift isLeft a.out oldRight marker.ordinate
    have hc := updateUpperRowAfter_caps_bound lift isLeft b.out newLeft marker.ordinate
    have hd := updateUpperRowAfter_caps_bound lift isLeft c.out newRight marker.ordinate
    change a.out.capsRev.length ≤ state.capsRev.length + 1 at ha
    change b.out.capsRev.length ≤ a.out.capsRev.length + 1 at hb
    change c.out.capsRev.length ≤ b.out.capsRev.length + 1 at hc
    change d.out.capsRev.length ≤ c.out.capsRev.length + 1 at hd
    simp only [applyUpperMergeMarker, hJob]
    change d.out.capsRev.length ≤ state.capsRev.length + 4
    omega

theorem runUpperMergeTape_caps_bound {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (state : UpperRowMergeState n) (tape : List (UpperMergeMarker n)) :
    (runUpperMergeTape lift isLeft tape state).out.capsRev.length ≤ state.capsRev.length + 4 * tape.length := by
  induction tape generalizing state with
  | nil => simp [runUpperMergeTape]
  | cons marker tail ih =>
    let changed := applyUpperMergeMarker lift isLeft state marker
    let rest := runUpperMergeTape lift isLeft tail changed.out
    have hChange := applyUpperMergeMarker_caps_bound lift isLeft state marker
    have hRest := ih changed.out
    change changed.out.capsRev.length ≤ state.capsRev.length + 4 at hChange
    change rest.out.capsRev.length ≤ changed.out.capsRev.length + 4 * tail.length at hRest
    change rest.out.capsRev.length ≤ state.capsRev.length + 4 * (marker :: tail).length
    simp only [List.length_cons]
    omega

private theorem updateUpperRowAfter_caps_order {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (state : UpperRowMergeState n) (owner : Fin n) (y : ℝ)
    (hOrder : state.capsRev.Pairwise (fun a b => b.ordinate ≤ a.ordinate))
    (hPrior : ∀ m ∈ state.capsRev, m.ordinate ≤ y) :
    let caps := (updateUpperRowAfter lift isLeft state y owner).out.capsRev
    caps.Pairwise (fun a b => b.ordinate ≤ a.ordinate) ∧ ∀ m ∈ caps, m.ordinate ≤ y := by
  obtain h | h := updateUpperRowAfter_caps lift isLeft state owner y
  · rw [h]
    exact ⟨hOrder, hPrior⟩
  · rw [h]
    refine ⟨List.pairwise_cons.mpr ⟨hPrior, hOrder⟩, ?_⟩
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact le_rfl
    · exact hPrior m hm

theorem applyUpperMergeMarker_caps_order {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (state : UpperRowMergeState n) (marker : UpperMergeMarker n)
    (hOrder : state.capsRev.Pairwise (fun a b => b.ordinate ≤ a.ordinate))
    (hPrior : ∀ m ∈ state.capsRev, m.ordinate ≤ marker.ordinate) :
    let caps := (applyUpperMergeMarker lift isLeft state marker).out.capsRev
    caps.Pairwise (fun a b => b.ordinate ≤ a.ordinate) ∧ ∀ m ∈ caps, m.ordinate ≤ marker.ordinate := by
  cases hJob : marker.job with
  | childCap owner =>
    simp only [applyUpperMergeMarker, hJob]
    exact updateUpperRowAfter_caps_order lift isLeft state owner marker.ordinate hOrder hPrior
  | seamChange oldLeft oldRight newLeft newRight =>
    let moved := {state with left := newLeft, right := newRight}
    let a := updateUpperRowAfter lift isLeft moved marker.ordinate oldLeft
    let b := updateUpperRowAfter lift isLeft a.out marker.ordinate oldRight
    let c := updateUpperRowAfter lift isLeft b.out marker.ordinate newLeft
    obtain ⟨hA, hLastA⟩ := updateUpperRowAfter_caps_order lift isLeft moved oldLeft marker.ordinate hOrder hPrior
    obtain ⟨hB, hLastB⟩ := updateUpperRowAfter_caps_order lift isLeft a.out oldRight marker.ordinate hA hLastA
    obtain ⟨hC, hLastC⟩ := updateUpperRowAfter_caps_order lift isLeft b.out newLeft marker.ordinate hB hLastB
    simp only [applyUpperMergeMarker, hJob]
    exact updateUpperRowAfter_caps_order lift isLeft c.out newRight marker.ordinate hC hLastC

theorem runUpperMergeTape_caps_order {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (state : UpperRowMergeState n) (tape : List (UpperMergeMarker n))
    (hOrder : state.capsRev.Pairwise (fun a b => b.ordinate ≤ a.ordinate))
    (hSorted : tape.Pairwise (fun a b => a.ordinate ≤ b.ordinate))
    (hPrior : ∀ m ∈ state.capsRev, ∀ key ∈ tape, m.ordinate ≤ key.ordinate) :
    (runUpperMergeTape lift isLeft tape state).out.capsRev.Pairwise (fun a b => b.ordinate ≤ a.ordinate) := by
  induction tape generalizing state with
  | nil => exact hOrder
  | cons marker tail ih =>
    obtain ⟨hHead, hTail⟩ := List.pairwise_cons.mp hSorted
    let change := applyUpperMergeMarker lift isLeft state marker
    obtain ⟨hNew, hNext⟩ := applyUpperMergeMarker_caps_order lift isLeft state marker hOrder
      (fun m hm => hPrior m hm marker List.mem_cons_self)
    exact ih change.out hNew hTail (fun m hm next hKey => (hNext m hm).trans (hHead next hKey))

end ConvexLean.AreaEnvelope
