import ConvexLean.AreaBridgeInterval

/-! Child optimizer boundaries are visited at nondecreasing ordinates.
Each indexed cursor discards a boundary piece at most once, even when the
merge returns to the same child site. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)
open scoped BigOperators Classical

structure BoundaryLimit (V : Type*) where
  line : AffineLine
  neighbor : V

structure BoundaryPiece (V : Type*) where
  endsAt : Option ℝ
  west : Option (BoundaryLimit V)
  east : Option (BoundaryLimit V)

def BoundaryPiece.passed {V : Type*} (piece : BoundaryPiece V) (y : ℝ) : Bool :=
  match piece.endsAt with
  | none => false
  | some endpoint => decide (endpoint ≤ y)

theorem BoundaryPiece.passed_mono {V : Type*} {x y : ℝ} (h : x ≤ y) (piece : BoundaryPiece V)
    (hPassed : piece.passed x = true) : piece.passed y = true := by
  cases hp : piece.endsAt with
  | none => simp [BoundaryPiece.passed, hp] at hPassed
  | some endpoint =>
    have hx : endpoint ≤ x := by simpa [BoundaryPiece.passed, hp] using hPassed
    simpa [BoundaryPiece.passed, hp] using hx.trans h

def advanceBoundary {V : Type*} (y : ℝ) : List (BoundaryPiece V) → Counted (List (BoundaryPiece V))
  | [] => ⟨[], 8⟩
  | piece :: rest =>
    if piece.passed y then
      let next := advanceBoundary y rest
      ⟨next.out, next.steps + 12⟩
    else ⟨piece :: rest, 8⟩

theorem advanceBoundary_spec {V : Type*} (y : ℝ) (pieces : List (BoundaryPiece V)) :
    let cursor := advanceBoundary y pieces
    (∃ passed, pieces = passed ++ cursor.out ∧ (∀ p ∈ passed, p.passed y = true)) ∧
      (∀ p, cursor.out.head? = some p → p.passed y = false) ∧
      cursor.steps + 12 * cursor.out.length = 12 * pieces.length + 8 := by
  induction pieces with
  | nil => simp [advanceBoundary]
  | cons piece pieces ih =>
    by_cases h : piece.passed y = true
    · obtain ⟨⟨prior, he, hPrefix⟩, hBest, hTime⟩ := ih
      simp only [advanceBoundary, ite_eq_left h]
      refine ⟨⟨piece :: prior, congrArg (List.cons piece) he, ?_⟩, hBest, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with he | hp
        · rwa [he]
        · exact hPrefix p hp
      · simp only [List.length_cons, Nat.mul_succ]
        omega
    · simp only [advanceBoundary, ite_eq_right h]
      refine ⟨⟨[], rfl, by simp⟩, ?_, by omega⟩
      intro p hp
      have he : piece = p := Option.some.inj hp
      exact he ▸ Bool.eq_false_iff.mpr h

theorem advanceBoundary_compose {V : Type*} {x y : ℝ} (h : x ≤ y) (pieces : List (BoundaryPiece V)) :
    (advanceBoundary y (advanceBoundary x pieces).out).out = (advanceBoundary y pieces).out := by
  induction pieces with
  | nil => rfl
  | cons p pieces ih =>
    by_cases hp : p.passed x = true
    · have hy := p.passed_mono h hp
      simpa only [advanceBoundary, ite_eq_left hp, ite_eq_left hy] using ih
    · simp only [advanceBoundary, ite_eq_right hp]

def seekBoundary {n : Nat} (y : ℝ) (site : Fin n) (rows : Array (List (BoundaryPiece (Fin n)))) :
    Counted (Array (List (BoundaryPiece (Fin n)))) :=
  let next := advanceBoundary y (rows.getD site.val [])
  ⟨rows.setIfInBounds site.val next.out, next.steps + 16⟩

theorem seekBoundary_size {n : Nat} (y : ℝ) (site : Fin n) (rows : Array (List (BoundaryPiece (Fin n)))) :
    (seekBoundary y site rows).out.size = rows.size := by simp [seekBoundary]

theorem seekBoundary_lookup {n : Nat} (y : ℝ) (site i : Fin n)
    (rows : Array (List (BoundaryPiece (Fin n)))) (hSize : rows.size = n) :
    (seekBoundary y site rows).out.getD i.val [] =
      if i = site then (advanceBoundary y (rows.getD site.val [])).out else rows.getD i.val [] := by
  have hi : i.val < rows.size := i.isLt.trans_eq hSize.symm
  have hNext : i.val < (seekBoundary y site rows).out.size := by rwa [seekBoundary_size]
  rw [← Array.getElem_eq_getD (h := hNext)]
  change (rows.setIfInBounds site.val (advanceBoundary y (rows.getD site.val [])).out)[i.val]'(by simpa using hi) = _
  by_cases h : i = site
  · subst i
    rw [Array.getElem_setIfInBounds_self, ite_eq_left rfl]
  · have hNe : site.val ≠ i.val := fun he => h (Fin.ext he.symm)
    rw [Array.getElem_setIfInBounds_ne hi hNe, ite_eq_right h, ← Array.getElem_eq_getD (h := hi)]

def boundaryWork (n : Nat) (rows : Array (List (BoundaryPiece (Fin n)))) : Nat :=
  ∑ i : Fin n, (rows.getD i.val []).length

theorem seekBoundary_work {n : Nat} (y : ℝ) (site : Fin n) (rows : Array (List (BoundaryPiece (Fin n))))
    (hSize : rows.size = n) :
    (seekBoundary y site rows).steps + 12 * boundaryWork n (seekBoundary y site rows).out =
      12 * boundaryWork n rows + 24 := by
  let result := seekBoundary y site rows
  have hOther : ∑ i ∈ (Finset.univ : Finset (Fin n)).erase site, (result.out.getD i.val []).length =
      ∑ i ∈ (Finset.univ : Finset (Fin n)).erase site, (rows.getD i.val []).length := by
    apply Finset.sum_congr rfl
    intro i hi
    have hNe := (Finset.mem_erase.mp hi).1
    change ((seekBoundary y site rows).out.getD i.val []).length = _
    rw [seekBoundary_lookup y site i rows hSize, ite_eq_right hNe]
  have hAfter : boundaryWork n result.out =
      (∑ i ∈ (Finset.univ : Finset (Fin n)).erase site, (rows.getD i.val []).length) +
        (advanceBoundary y (rows.getD site.val [])).out.length := by
    unfold boundaryWork
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ site), hOther]
    simp [result, seekBoundary_lookup y site site rows hSize]
  have hBefore := Finset.sum_erase_add (Finset.univ : Finset (Fin n))
    (fun i => (rows.getD i.val []).length) (Finset.mem_univ site)
  have hAdvance := (advanceBoundary_spec y (rows.getD site.val [])).2.2
  change (advanceBoundary y (rows.getD site.val [])).steps + 16 + 12 * boundaryWork n result.out = _
  rw [hAfter]
  change (∑ i ∈ (Finset.univ : Finset (Fin n)).erase site, (rows.getD i.val []).length) +
    (rows.getD site.val []).length = boundaryWork n rows at hBefore
  omega

def advanceBoundaryTrace {n : Nat} : List (Fin n × ℝ) → Array (List (BoundaryPiece (Fin n))) →
    Counted (Array (List (BoundaryPiece (Fin n))))
  | [], rows => ⟨rows, 4⟩
  | (i, y) :: requests, rows =>
    let here := seekBoundary y i rows
    let rest := advanceBoundaryTrace requests here.out
    ⟨rest.out, here.steps + rest.steps + 8⟩

theorem advanceBoundaryTrace_work {n : Nat} (requests : List (Fin n × ℝ))
    (rows : Array (List (BoundaryPiece (Fin n)))) (hSize : rows.size = n) :
    let result := advanceBoundaryTrace requests rows
    result.out.size = n ∧ result.steps + 12 * boundaryWork n result.out =
      12 * boundaryWork n rows + 32 * requests.length + 4 := by
  induction requests generalizing rows with
  | nil => exact ⟨hSize, by simp only [advanceBoundaryTrace, List.length_nil, Nat.mul_zero, Nat.add_zero]; omega⟩
  | cons req tail ih =>
    obtain ⟨i, y⟩ := req
    let here := seekBoundary y i rows
    let rest := advanceBoundaryTrace tail here.out
    obtain ⟨hRest, hCost⟩ := ih here.out ((seekBoundary_size y i rows).trans hSize)
    have hHere := seekBoundary_work y i rows hSize
    change here.steps + 12 * boundaryWork n here.out = _ at hHere
    change rest.steps + 12 * boundaryWork n rest.out = _ at hCost
    refine ⟨hRest, ?_⟩
    change here.steps + rest.steps + 8 + 12 * boundaryWork n rest.out =
      12 * boundaryWork n rows + 32 * ((i, y) :: tail).length + 4
    simp only [List.length_cons]
    omega

theorem advanceBoundaryTrace_seek_preserved {n : Nat} (requests : List (Fin n × ℝ))
    (rows : Array (List (BoundaryPiece (Fin n)))) (hSize : rows.size = n) (i : Fin n) (y : ℝ)
    (hPast : ∀ req ∈ requests, req.2 ≤ y) :
    (advanceBoundary y ((advanceBoundaryTrace requests rows).out.getD i.val [])).out =
      (advanceBoundary y (rows.getD i.val [])).out := by
  induction requests generalizing rows with
  | nil => rfl
  | cons req tail ih =>
    obtain ⟨j, x⟩ := req
    let here := seekBoundary x j rows
    change (advanceBoundary y ((advanceBoundaryTrace tail here.out).out.getD i.val [])).out = _
    rw [ih here.out ((seekBoundary_size x j rows).trans hSize) (fun req hr => hPast req (List.mem_cons_of_mem _ hr))]
    change (advanceBoundary y ((seekBoundary x j rows).out.getD i.val [])).out = _
    rw [seekBoundary_lookup x j i rows hSize]
    by_cases he : i = j
    · subst j
      simp only [ite_eq_left rfl]
      exact advanceBoundary_compose (hPast (i, x) (by simp)) _
    · simp [he]

end ConvexLean.AreaEnvelope
