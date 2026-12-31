import ConvexLean.AreaIndexedFaceTraversal

/-! The indexed face walk installs the exact contact row at each visited
site and preserves every row outside the visited face. -/

namespace ConvexLean.AreaEnvelope

open Cost (Counted)
open scoped Classical

private theorem setContactRow_lookup {n : Nat} (rows : Array (List (Fin n))) (hSize : rows.size = n)
    (v i : Fin n) (row : List (Fin n)) :
    (rows.setIfInBounds v.val row).getD i.val [] = if i = v then row else rows.getD i.val [] := by
  have hI : i.val < rows.size := i.isLt.trans_eq hSize.symm
  have hAfter : i.val < (rows.setIfInBounds v.val row).size := by simpa using hI
  rw [← Array.getElem_eq_getD (h := hAfter)]
  by_cases he : i = v
  · subst i
    rw [Array.getElem_setIfInBounds_self, ite_eq_left rfl]
  · have hNe : v.val ≠ i.val := fun h => he (Fin.ext h.symm)
    rw [Array.getElem_setIfInBounds_ne hI hNe, ite_eq_right he, ← Array.getElem_eq_getD (h := hI)]

private theorem collected_rows_covered {n : Nat} (stamp : Nat) (eligible : Fin n → Bool)
    (row : List (Fin n)) (s : FaceTraversal n) :
    (collectFaceNeighbors stamp eligible row s).out.covered = s.covered := by
  induction row generalizing s with
  | nil => rfl
  | cons v tail ih =>
    simp only [collectFaceNeighbors, ih]
    split <;> rfl

theorem traverseIndexedFace_cache {n : Nat} (y : ℝ) (stamp : Nat) (eligible : Fin n → Bool)
    (fuel : Nat) (s : IndexedFaceTraversal n) (hCursors : s.cursors.size = n) (hContacts : s.contacts.size = n)
    (hStored : ∀ i ∈ s.face.covered, s.contacts.getD i.val [] = boundaryContactRow s.cursors y eligible i) :
    let result := (traverseIndexedFace y stamp eligible fuel s).out
    result.contacts.size = n ∧ (s.face.covered ⊆ result.face.covered) ∧
      ∀ i, result.contacts.getD i.val [] = if i ∈ result.face.covered then
        boundaryContactRow s.cursors y eligible i else s.contacts.getD i.val [] := by
  induction fuel generalizing s with
  | zero =>
    refine ⟨hContacts, fun _ h => h, fun i => ?_⟩
    change s.contacts.getD i.val [] = if i ∈ s.face.covered then _ else _
    by_cases hi : i ∈ s.face.covered <;> simp [hi, hStored]
  | succ fuel ih =>
    cases hPending : s.face.pending with
    | nil =>
      simp only [traverseIndexedFace, hPending]
      refine ⟨hContacts, fun _ h => h, fun i => ?_⟩
      by_cases hi : i ∈ s.face.covered <;> simp [hi, hStored]
    | cons v pending =>
      let probe := seekBoundaryContacts s.cursors y eligible v
      let visit : FaceTraversal n := ⟨s.face.marks, pending, v :: s.face.covered⟩
      let expanded := collectFaceNeighbors stamp eligible probe.out.2 visit
      let updated : IndexedFaceTraversal n :=
        ⟨probe.out.1, s.contacts.setIfInBounds v.val probe.out.2, expanded.out⟩
      let next := traverseIndexedFace y stamp eligible fuel updated
      have hProbeSize : updated.cursors.size = n := (seekBoundaryContacts_lookup s.cursors hCursors y eligible v v).1
      have hNewSize : updated.contacts.size = n := by simpa [updated] using hContacts
      have hCover : updated.face.covered = v :: s.face.covered := collected_rows_covered _ _ _ _
      have hRows : boundaryContactRow updated.cursors y eligible = boundaryContactRow s.cursors y eligible :=
        funext (seekBoundaryContacts_preserves_row s.cursors hCursors y eligible v)
      have hLabels : probe.out.2 = boundaryContactRow s.cursors y eligible v := rfl
      have hWrite (i : Fin n) : updated.contacts.getD i.val [] =
          if i = v then probe.out.2 else s.contacts.getD i.val [] := setContactRow_lookup _ hContacts _ _ _
      have hNewStored (i : Fin n) (hi : i ∈ updated.face.covered) :
          updated.contacts.getD i.val [] = boundaryContactRow updated.cursors y eligible i := by
        rw [hRows, hWrite]
        by_cases he : i = v
        · subst i
          rw [ite_eq_left rfl]
          exact hLabels
        · rw [ite_eq_right he]
          exact hStored i ((List.mem_cons.mp (hCover ▸ hi)).resolve_left he)
      obtain ⟨hLaterSize, hLaterSubset, hLater⟩ := ih updated hProbeSize hNewSize hNewStored
      have hRun : traverseIndexedFace y stamp eligible (fuel + 1) s =
          ⟨next.out, probe.steps + expanded.steps + next.steps + 36⟩ := by
        simp only [traverseIndexedFace, hPending, next, probe, expanded, updated, visit]
      rw [hRun]
      refine ⟨hLaterSize, ?_, ?_⟩
      · intro i hi
        exact hLaterSubset (hCover.symm ▸ List.mem_cons_of_mem v hi)
      · intro i
        change next.out.contacts.getD i.val [] = if i ∈ next.out.face.covered then _ else _
        have hNext := hLater i
        change next.out.contacts.getD i.val [] = if i ∈ next.out.face.covered then
          boundaryContactRow updated.cursors y eligible i else updated.contacts.getD i.val [] at hNext
        rw [hNext, hRows]
        by_cases hi : i ∈ next.out.face.covered
        · simp only [ite_eq_left hi]
        · have hNe : i ≠ v := by
            intro he
            apply hi
            exact hLaterSubset (hCover.symm ▸ List.mem_cons.mpr (Or.inl he))
          simp only [ite_eq_right hi, hWrite, ite_eq_right hNe]

theorem collectIndexedTiedFace_cache {n : Nat} (y : ℝ) (stamp : Nat) (eligible : Fin n → Bool)
    (cursors : Array (BoundaryCursorData (Fin n))) (contacts : Array (List (Fin n)))
    (marks : Array Nat) (start : Fin n) (hCursors : cursors.size = n) (hContacts : contacts.size = n) :
    let result := (collectIndexedTiedFace y stamp eligible cursors contacts marks start).out
    result.contacts.size = n ∧ ∀ i, result.contacts.getD i.val [] = if i ∈ result.face.covered then
      boundaryContactRow cursors y eligible i else contacts.getD i.val [] := by
  let face : FaceTraversal n := ⟨marks.setIfInBounds start.val stamp, [start], []⟩
  let initial : IndexedFaceTraversal n := ⟨cursors, contacts, face⟩
  have hStored : ∀ i ∈ initial.face.covered, initial.contacts.getD i.val [] =
      boundaryContactRow initial.cursors y eligible i := by
    intro i hi
    exact (List.not_mem_nil hi).elim
  obtain ⟨hSize, _, hRows⟩ := traverseIndexedFace_cache y stamp eligible n initial hCursors hContacts hStored
  exact ⟨hSize, hRows⟩

end ConvexLean.AreaEnvelope
