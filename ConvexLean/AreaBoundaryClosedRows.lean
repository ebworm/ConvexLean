import ConvexLean.AreaBoundaryFiniteClosure
import ConvexLean.AreaClosedBoundaryStep
import ConvexLean.AreaUpperCull

/-! Assemble closed row and edge certificates from strict ordinary samples. -/
namespace ConvexLean.AreaEnvelope

open AreaBuckets (StrictSupport)
open Cost (Counted)

noncomputable section

private theorem advance_after_prefix {V : Type*} (y : ℝ) (before tail : List (BoundaryPiece V))
    (h : ∀ p ∈ before, p.passed y = true) : (advanceBoundary y (before ++ tail)).out = (advanceBoundary y tail).out := by
  induction before with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.cons_append, advanceBoundary, ite_eq_left (h p List.mem_cons_self)]
    exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))

private theorem read_inside_piece {V : Type*} (before after : List (BoundaryPiece V)) (p : BoundaryPiece V)
    (hOrder : (before ++ p :: after).Pairwise BoundaryPiece.endsBefore)
    (hEnds : ∀ w ∈ before, w.endsAt.isSome = true) {y : ℝ}
    (hLow : afterOrdinate (before.getLast?.bind BoundaryPiece.endsAt) y) (hEnd : beforeOrdinate p.endsAt y) :
    (advanceBoundary y (before ++ p :: after)).out.head? = some p := by
  have hp : p.passed y = false := by
    cases ha : p.endsAt with
    | none => simp [BoundaryPiece.passed, ha]
    | some e => simp [BoundaryPiece.passed, ha, (hEnd e ha).not_ge]
  have hPassed (w : BoundaryPiece V) (hw : w ∈ before) : w.passed y = true := by
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (hEnds w hw)
    have hSmall : z < y := by
      have hNonempty : before ≠ [] := List.ne_nil_of_mem hw
      let last := before.getLast hNonempty
      have hLast : last ∈ before := List.getLast_mem _
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (hEnds last hLast)
      have hLo : e < y := hLow e (by simp [List.getLast?_eq_some_getLast hNonempty, last, he])
      have hWeak : z ≤ e := by
        obtain ⟨rest, hRest⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast hNonempty)
        change before = rest ++ [last] at hRest
        rw [hRest] at hw
        rcases List.mem_append.mp hw with hw | hw
        · have hp := hOrder.sublist (List.sublist_append_left before (p :: after))
          rw [hRest, List.pairwise_append] at hp
          exact (hp.2.2 w hw last List.mem_cons_self z e hz he).le
        · have hEq := List.mem_singleton.mp hw
          exact le_of_eq (Option.some.inj (hz.symm.trans (hEq ▸ he)))
      exact hWeak.trans_lt hLo
    simp [BoundaryPiece.passed, hz, hSmall.le]
  rw [advance_after_prefix y before (p :: after) hPassed]
  simp [advanceBoundary, hp]

private theorem read_has_head {V : Type*} (row : List (BoundaryPiece V)) (hNonempty : row ≠ [])
    (hLast : ∀ last, row.getLast? = some last → last.endsAt = none) (y : ℝ) :
    ∃ p, (advanceBoundary y row).out.head? = some p := by
  obtain ⟨passed, hSplit, hPassed⟩ := (advanceBoundary_spec y row).1
  cases he : (advanceBoundary y row).out with
  | cons p tail => exact ⟨p, by simp⟩
  | nil =>
    have hEq : row = passed := by simpa [he] using hSplit
    let last := row.getLast hNonempty
    have hEnd := hLast last (List.getLast?_eq_some_getLast hNonempty)
    have hIn : last ∈ row := List.getLast_mem _
    have hSkip := hPassed last (hEq ▸ hIn)
    simp [BoundaryPiece.passed, hEnd] at hSkip

private theorem read_decompose {V : Type*} (row : List (BoundaryPiece V)) (y : ℝ) {p : BoundaryPiece V}
    (hRead : (advanceBoundary y row).out.head? = some p) :
    ∃ before after, row = before ++ p :: after ∧ atOrAfterOrdinate (before.getLast?.bind BoundaryPiece.endsAt) y := by
  obtain ⟨before, he, hp⟩ := (advanceBoundary_spec y row).1
  obtain ⟨after, hTail⟩ := List.head?_eq_some_iff.mp hRead
  refine ⟨before, after, he.trans (congrArg (before ++ ·) hTail), ?_⟩
  intro cap hCap
  obtain ⟨last, hLast, hEnd⟩ := Option.bind_eq_some_iff.mp hCap
  have h := hp last (List.mem_of_getLast? hLast)
  simpa [BoundaryPiece.passed, hEnd] using h

structure OrdinaryBoundaryRow {V : Type*} (lift : V → Lift) (S : Set Lift) (i : V)
    (bad : Finset ℝ) (pieces : List (BoundaryPiece V)) : Prop where
  order : pieces.Pairwise BoundaryPiece.endsBefore
  lastUnbounded : ∀ last, pieces.getLast? = some last → last.endsAt = none
  prefixCaps : ∀ before p after, pieces = before ++ p :: after → ∀ w ∈ before, w.endsAt.isSome = true
  sample : ∀ before p after, pieces = before ++ p :: after → ∃ q : Point,
    afterOrdinate (before.getLast?.bind BoundaryPiece.endsAt) q.2 ∧ beforeOrdinate p.endsAt q.2 ∧
      q.2 ∉ bad ∧ StrictSupport S (lift i) q
  ordinaryCover : ∀ y, y ∉ bad → ∀ x, upperOptimal S (lift i) (x, y) →
    ∃ p, (advanceBoundary y pieces).out.head? = some p ∧ BoundarySlice lift S i p y

private theorem OrdinaryBoundaryRow.localOrdinary {V : Type*} {lift : V → Lift} {S : Set Lift} {i : V}
    {bad : Finset ℝ} {pieces before after : List (BoundaryPiece V)} {p : BoundaryPiece V}
    (cert : OrdinaryBoundaryRow lift S i bad pieces) (hSplit : pieces = before ++ p :: after) :
    ∀ y, afterOrdinate (before.getLast?.bind BoundaryPiece.endsAt) y → beforeOrdinate p.endsAt y → y ∉ bad →
      (∃ x, upperOptimal S (lift i) (x, y)) → BoundarySlice lift S i p y := by
  rintro y hLow hEnd hOrd ⟨x, hx⟩
  obtain ⟨r, hRead, hSlice⟩ := cert.ordinaryCover y hOrd x hx
  have hSelected := read_inside_piece before after p (hSplit ▸ cert.order) (cert.prefixCaps before p after hSplit) hLow hEnd
  rw [hSplit, hSelected] at hRead
  exact (Option.some.inj hRead).symm ▸ hSlice

section RowClosure

variable {V : Type*} {lift : V → Lift} {S : Set Lift} {i : V} {bad : Finset ℝ} {pieces : List (BoundaryPiece V)}

theorem OrdinaryBoundaryRow.selected_closed (cert : OrdinaryBoundaryRow lift S i bad pieces)
    (hFinite : S.Finite) (hX : Set.InjOn (fun z : Lift => z.1.1) S) (hi : lift i ∈ S) (hLift : Function.Injective lift)
    {p : BoundaryPiece V} {start y : ℝ} (hRead : (advanceBoundary start pieces).out.head? = some p)
    (hStart : start ≤ y) (hEnd : WithinEnd p.endsAt y) : BoundarySlice lift S i p y := by
  obtain ⟨before, after, hSplit, hLow⟩ := read_decompose pieces start hRead
  obtain ⟨q, hLo, hHi, hOrd, hStrict⟩ := cert.sample before p after hSplit
  exact boundaryPiece_slice_finitelyExceptional lift S i hFinite hX hi hLift bad (before.getLast?.bind BoundaryPiece.endsAt)
    p q hLo hHi hOrd hStrict (cert.localOrdinary hSplit) (fun _ h => (hLow _ h).trans hStart) hEnd

theorem OrdinaryBoundaryRow.cover_closed (cert : OrdinaryBoundaryRow lift S i bad pieces)
    (hFinite : S.Finite) (hX : Set.InjOn (fun z : Lift => z.1.1) S) (hi : lift i ∈ S) (hLift : Function.Injective lift)
    (hStrict : ∃ q, StrictSupport S (lift i) q) (y : ℝ) :
    ∃ p, (advanceBoundary y pieces).out.head? = some p ∧ BoundarySlice lift S i p y := by
  have hNonempty : pieces ≠ [] := by
    obtain ⟨q, hOrd, hSample⟩ := exists_ordinary_strict_support hFinite bad hStrict
    have hOpt : upperOptimal S (lift i) (q.1,q.2) := by
      intro w hw
      by_cases he : w = lift i
      · simp [he]
      · exact (hSample w hw he).le
    obtain ⟨p, h, _⟩ := cert.ordinaryCover q.2 hOrd q.1 hOpt
    rintro rfl
    simp [advanceBoundary] at h
  obtain ⟨p, hRead⟩ := read_has_head pieces hNonempty cert.lastUnbounded y
  have hReady := (advanceBoundary_spec y pieces).2.1 p hRead
  have hEnd : WithinEnd p.endsAt y := by
    cases he : p.endsAt with
    | none => simp [WithinEnd]
    | some z =>
      have hLt : y < z := by simpa [BoundaryPiece.passed, he] using hReady
      simpa [WithinEnd, he] using hLt.le
  exact ⟨p, hRead, cert.selected_closed hFinite hX hi hLift hRead le_rfl hEnd⟩

theorem OrdinaryBoundaryRow.label_edge (cert : OrdinaryBoundaryRow lift S i bad pieces)
    (hFinite : S.Finite) (hX : Set.InjOn (fun z : Lift => z.1.1) S) (hi : lift i ∈ S) (hLift : Function.Injective lift)
    (hTurn : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, u ≠ v → u ≠ w → v ≠ w → orient u.1 v.1 w.1 ≠ 0)
    {p : BoundaryPiece V} (hp : p ∈ pieces) {bound : BoundaryLimit V} (hBound : p.west = some bound ∨ p.east = some bound) :
    bound.neighbor ≠ i ∧ lift bound.neighbor ∈ S ∧ UpperHullEdge S (lift i) (lift bound.neighbor) := by
  obtain ⟨before, after, hSplit⟩ := List.mem_iff_append.mp hp
  obtain ⟨q, hLo, hHi, hOrd, hStrict⟩ := cert.sample before p after hSplit
  exact boundaryPiece_labels_finitelyExceptional lift S i hFinite hX hi hLift bad (before.getLast?.bind BoundaryPiece.endsAt)
    p q hLo hHi hOrd hStrict (cert.localOrdinary hSplit) hTurn bound hBound

end RowClosure

private theorem pieceLabels_source {V : Type*} (p : BoundaryPiece V) (j : V) (h : j ∈ pieceLabels (some p)) :
    ∃ bound, bound.neighbor = j ∧ (p.west = some bound ∨ p.east = some bound) := by
  rcases List.mem_append.mp h with hw | he
  · cases hW : p.west with
    | none => simp [hW] at hw
    | some bound => exact ⟨bound, (by simpa [hW] using hw : j = bound.neighbor).symm, Or.inl rfl⟩
  · cases hE : p.east with
    | none => simp [hE] at he
    | some bound => exact ⟨bound, (by simpa [hE] using he : j = bound.neighbor).symm, Or.inr rfl⟩

theorem closedUpperBoundaryDirectory_of_ordinary {n : ℕ} (lift : Fin n → Lift)
    (hX : Function.Injective fun i => (lift i).1.1) (S : Set Lift) (hFinite : S.Finite)
    (hSlope : Set.InjOn (fun z : Lift => z.1.1) S) (block : Finset (Fin n))
    (hKeep : lift '' (block : Set (Fin n)) = upperStrictSites S)
    (hEnvelope : UpperEnvelopeCovered S (lift '' (block : Set (Fin n))))
    (hTurn : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, u ≠ v → u ≠ w → v ≠ w → orient u.1 v.1 w.1 ≠ 0)
    (rows : Array (BoundaryCursorData (Fin n))) (bad : Finset ℝ)
    (hOld : ∀ i ∈ block, (rows.getD i.val (emptyBoundaryCursor _)).previous = none)
    (hRows : ∀ i ∈ block, OrdinaryBoundaryRow lift S i bad (rows.getD i.val (emptyBoundaryCursor _)).remaining) :
    ClosedUpperBoundaryDirectory lift block rows ∧
    ∀ i ∈ block, ∀ p ∈ (rows.getD i.val (emptyBoundaryCursor _)).remaining,
      ∀ j ∈ pieceLabels (some p), j ∈ block ∧ j ≠ i ∧ UpperHullEdge (lift '' (block : Set (Fin n))) (lift i) (lift j) := by
  let retained := lift '' (block : Set (Fin n))
  have hLift : Function.Injective lift := fun a b h => hX (congrArg (fun z : Lift => z.1.1) h)
  have hSubset : retained ⊆ S := by
    intro w hw
    change w ∈ lift '' (block : Set (Fin n)) at hw
    rw [hKeep] at hw
    exact hw.1
  have hIn (i : Fin n) (hi : i ∈ block) : lift i ∈ upperStrictSites S := by
    rw [← hKeep]
    exact ⟨i, hi, rfl⟩
  have hMax (q : Point) (a : Lift) : upperOptimal S a q ↔ upperOptimal retained a q := by
    constructor
    · intro h w hw
      exact h w (hSubset hw)
    · intro h w hw
      obtain ⟨v, hv, hDom⟩ := hEnvelope q
      exact (hDom w hw).trans (h v hv)
  have hEdges (i : Fin n) (hi : i ∈ block) (p : BoundaryPiece (Fin n))
      (hp : p ∈ (rows.getD i.val (emptyBoundaryCursor _)).remaining) (j : Fin n) (hj : j ∈ pieceLabels (some p)) :
      j ∈ block ∧ j ≠ i ∧ UpperHullEdge retained (lift i) (lift j) := by
    obtain ⟨bound, he, hBound⟩ := pieceLabels_source p j hj
    subst j
    obtain ⟨hNe, hJ, hEdge⟩ := (hRows i hi).label_edge hFinite hSlope (hIn i hi).1 hLift hTurn hp hBound
    have hx : (lift i).1.1 ≠ (lift bound.neighbor).1.1 := fun he => hNe (hX he).symm
    have hIsRetained := (upperHullEdge_retained hFinite (hIn i hi).1 hJ hx hEdge).2
    have hMem : lift bound.neighbor ∈ retained := by
      change lift bound.neighbor ∈ lift '' (block : Set (Fin n))
      rw [hKeep]
      exact hIsRetained
    obtain ⟨j, hj, he⟩ := hMem
    have hj' : bound.neighbor ∈ block := hLift he ▸ hj
    obtain ⟨q, hq⟩ := hEdge
    exact ⟨hj', hNe, q, fun w hw => hq w (hSubset hw)⟩
  have hTransfer (i : Fin n) (hi : i ∈ block) (p : BoundaryPiece (Fin n))
      (hp : p ∈ (rows.getD i.val (emptyBoundaryCursor _)).remaining) (y : ℝ) (slice : BoundarySlice lift S i p y) :
      BoundarySlice lift retained i p y := by
    refine ⟨fun x => (slice.exactAt x).trans (hMax (x,y) (lift i)), ?_, ?_⟩
    · intro bound hB
      obtain ⟨hn, _, he⟩ := slice.westLabel bound hB
      have hm : bound.neighbor ∈ pieceLabels (some p) := List.mem_append_left _ (by simp [hB])
      exact ⟨hn, ⟨bound.neighbor, (hEdges i hi p hp _ hm).1, rfl⟩, he⟩
    · intro bound hB
      obtain ⟨hn, _, he⟩ := slice.eastLabel bound hB
      have hm : bound.neighbor ∈ pieceLabels (some p) := List.mem_append_right _ (by simp [hB])
      exact ⟨hn, ⟨bound.neighbor, (hEdges i hi p hp _ hm).1, rfl⟩, he⟩
  have hSeen (pieces : List (BoundaryPiece (Fin n))) (y : ℝ) (p : BoundaryPiece (Fin n))
      (h : (advanceBoundary y pieces).out.head? = some p) : p ∈ pieces := by
    obtain ⟨before, after, he, _⟩ := read_decompose pieces y h
    rw [he]
    exact List.mem_append_right _ List.mem_cons_self
  refine ⟨{ order := fun i hi => (hRows i hi).order, cover := ?_, labels := ?_, closed := ?_ }, hEdges⟩
  · intro i hi y _ _
    obtain ⟨p, hRead, hSlice⟩ := (hRows i hi).cover_closed hFinite hSlope (hIn i hi).1 hLift (hIn i hi).2 y
    exact ⟨p, hRead, hTransfer i hi p (hSeen _ y p hRead) y hSlice⟩
  · intro i hi p hp j hj
    have hStored := hp.resolve_right (fun h => by rw [hOld i hi] at h; contradiction)
    exact (hEdges i hi p hStored j hj).2.2
  · intro i hi start p hRead y hStart hEnd
    change (advanceBoundaryWithPrevious start (rows.getD i.val (emptyBoundaryCursor _)).remaining
      (rows.getD i.val (emptyBoundaryCursor _)).previous).out.remaining.head? = some p at hRead
    rw [(advanceBoundaryWithPrevious_remaining _ _ _).1] at hRead
    exact hTransfer i hi p (hSeen _ start p hRead) y
      ((hRows i hi).selected_closed hFinite hSlope (hIn i hi).1 hLift hRead hStart hEnd)

end
end ConvexLean.AreaEnvelope
