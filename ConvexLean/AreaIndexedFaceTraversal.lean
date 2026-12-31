import ConvexLean.AreaIndexedBoundaryContacts
import ConvexLean.AreaFaceTraversal

/-! Collect a tied face and record its adjacency by advancing only the
rows reached by the stamped traversal. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)

structure IndexedFaceTraversal (n : Nat) where
  cursors : Array (BoundaryCursorData (Fin n))
  contacts : Array (List (Fin n))
  face : FaceTraversal n

def traverseIndexedFace {n : Nat} (y : ℝ) (stamp : Nat) (eligible : Fin n → Bool) :
    Nat → IndexedFaceTraversal n → Counted (IndexedFaceTraversal n)
  | 0, s => ⟨s, 4⟩
  | fuel + 1, s =>
    match s.face.pending with
    | [] => ⟨s, 4⟩
    | v :: pending =>
      let probe := seekBoundaryContacts s.cursors y eligible v
      let visit : FaceTraversal n := ⟨s.face.marks, pending, v :: s.face.covered⟩
      let expanded := collectFaceNeighbors stamp eligible probe.out.2 visit
      let next := traverseIndexedFace y stamp eligible fuel
        ⟨probe.out.1, s.contacts.setIfInBounds v.val probe.out.2, expanded.out⟩
      ⟨next.out, probe.steps + expanded.steps + next.steps + 36⟩

def collectIndexedTiedFace {n : Nat} (y : ℝ) (stamp : Nat) (eligible : Fin n → Bool)
    (cursors : Array (BoundaryCursorData (Fin n))) (contacts : Array (List (Fin n)))
    (marks : Array Nat) (start : Fin n) : Counted (IndexedFaceTraversal n) :=
  let face : FaceTraversal n := ⟨marks.setIfInBounds start.val stamp, [start], []⟩
  let result := traverseIndexedFace y stamp eligible n ⟨cursors, contacts, face⟩
  ⟨result.out, result.steps + 12⟩

theorem traverseIndexedFace_simulates {n : Nat} (y : ℝ) (stamp : Nat) (eligible : Fin n → Bool)
    (fuel : Nat) (s : IndexedFaceTraversal n) (hSize : s.cursors.size = n) :
    let result := traverseIndexedFace y stamp eligible fuel s
    result.out.cursors.size = n ∧
      boundaryContactRow result.out.cursors y eligible = boundaryContactRow s.cursors y eligible ∧
      result.out.face = (traverseFace stamp eligible (boundaryContactRow s.cursors y eligible) fuel s.face).out := by
  induction fuel generalizing s with
  | zero => exact ⟨hSize, rfl, rfl⟩
  | succ fuel ih =>
    cases hNext : s.face.pending with
    | nil =>
      simp [traverseIndexedFace, traverseFace, hNext, hSize]
    | cons v pending =>
      let probe := seekBoundaryContacts s.cursors y eligible v
      let visit : FaceTraversal n := ⟨s.face.marks, pending, v :: s.face.covered⟩
      let expanded := collectFaceNeighbors stamp eligible probe.out.2 visit
      let updated : IndexedFaceTraversal n :=
        ⟨probe.out.1, s.contacts.setIfInBounds v.val probe.out.2, expanded.out⟩
      let next := traverseIndexedFace y stamp eligible fuel updated
      have hProbeSize : updated.cursors.size = n := (seekBoundaryContacts_lookup s.cursors hSize y eligible v v).1
      obtain ⟨hSizeNext, hPreserved, hFace⟩ := ih updated hProbeSize
      have hRows : boundaryContactRow updated.cursors y eligible = boundaryContactRow s.cursors y eligible :=
        funext (seekBoundaryContacts_preserves_row s.cursors hSize y eligible v)
      have hSame : probe.out.2 = boundaryContactRow s.cursors y eligible v := rfl
      have hRun : traverseIndexedFace y stamp eligible (fuel + 1) s =
          ⟨next.out, probe.steps + expanded.steps + next.steps + 36⟩ := by
        simp only [traverseIndexedFace, hNext, next, probe, expanded, updated, visit]
      rw [hRun]
      refine ⟨hSizeNext, hPreserved.trans hRows, ?_⟩
      change next.out.face = (traverseFace stamp eligible (boundaryContactRow s.cursors y eligible) (fuel + 1) s.face).out
      rw [traverseFace, hNext]
      change next.out.face = (traverseFace stamp eligible (boundaryContactRow s.cursors y eligible) fuel
        (collectFaceNeighbors stamp eligible (boundaryContactRow s.cursors y eligible v) visit).out).out
      rw [← hSame]
      change next.out.face = (traverseFace stamp eligible (boundaryContactRow s.cursors y eligible) fuel updated.face).out
      rw [← hRows]
      exact hFace

private theorem collectFaceNeighbors_covered {n : Nat} (stamp : Nat) (eligible : Fin n → Bool)
    (row : List (Fin n)) (s : FaceTraversal n) :
    (collectFaceNeighbors stamp eligible row s).out.covered = s.covered := by
  induction row generalizing s with
  | nil => rfl
  | cons v tail ih =>
    simp only [collectFaceNeighbors, ih]
    split <;> rfl

theorem traverseIndexedFace_work {n : Nat} (y : ℝ) (stamp : Nat) (eligible : Fin n → Bool)
    (fuel : Nat) (s : IndexedFaceTraversal n) (hSize : s.cursors.size = n) :
    let result := traverseIndexedFace y stamp eligible fuel s
    result.steps + 12 * indexedBoundaryWork n result.out.cursors + 284 * s.face.covered.length ≤
      12 * indexedBoundaryWork n s.cursors + 284 * result.out.face.covered.length + 4 := by
  induction fuel generalizing s with
  | zero =>
    change 4 + 12 * indexedBoundaryWork n s.cursors + 284 * s.face.covered.length ≤
      12 * indexedBoundaryWork n s.cursors + 284 * s.face.covered.length + 4
    omega
  | succ fuel ih =>
    cases hNext : s.face.pending with
    | nil =>
      simp only [traverseIndexedFace, hNext]
      change 4 + 12 * indexedBoundaryWork n s.cursors + 284 * s.face.covered.length ≤
        12 * indexedBoundaryWork n s.cursors + 284 * s.face.covered.length + 4
      omega

    | cons v pending =>
      let probe := seekBoundaryContacts s.cursors y eligible v
      let visit : FaceTraversal n := ⟨s.face.marks, pending, v :: s.face.covered⟩
      let expanded := collectFaceNeighbors stamp eligible probe.out.2 visit
      let updated : IndexedFaceTraversal n :=
        ⟨probe.out.1, s.contacts.setIfInBounds v.val probe.out.2, expanded.out⟩
      let next := traverseIndexedFace y stamp eligible fuel updated
      have hProbeSize : updated.cursors.size = n := (seekBoundaryContacts_lookup s.cursors hSize y eligible v v).1
      have hProbe := seekBoundaryContacts_work s.cursors hSize y eligible v
      change probe.steps + 12 * indexedBoundaryWork n updated.cursors = 12 * indexedBoundaryWork n s.cursors + 148 at hProbe
      have hLen : probe.out.2.length ≤ 4 := boundaryContactRow_length s.cursors y eligible v
      have hExpand := collectFaceNeighbors_steps stamp eligible probe.out.2 visit
      change expanded.steps = 24 * probe.out.2.length + 4 at hExpand
      have hCover : updated.face.covered = v :: s.face.covered := collectFaceNeighbors_covered _ _ _ _
      have hLater := ih updated hProbeSize
      change next.steps + 12 * indexedBoundaryWork n next.out.cursors + 284 * updated.face.covered.length ≤
        12 * indexedBoundaryWork n updated.cursors + 284 * next.out.face.covered.length + 4 at hLater
      rw [hCover, List.length_cons] at hLater
      simp only [traverseIndexedFace, hNext]
      change probe.steps + expanded.steps + next.steps + 36 + 12 * indexedBoundaryWork n next.out.cursors +
        284 * s.face.covered.length ≤ 12 * indexedBoundaryWork n s.cursors + 284 * next.out.face.covered.length + 4
      omega

theorem traverseIndexedFace_future {n : Nat} {y later : ℝ} (hTime : y ≤ later)
    (stamp : Nat) (eligible future : Fin n → Bool) (fuel : Nat) (s : IndexedFaceTraversal n)
    (hSize : s.cursors.size = n) (i : Fin n) :
    boundaryContactRow (traverseIndexedFace y stamp eligible fuel s).out.cursors later future i =
      boundaryContactRow s.cursors later future i := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    cases hPending : s.face.pending with
    | nil => simp only [traverseIndexedFace, hPending]
    | cons v pending =>
      let probe := seekBoundaryContacts s.cursors y eligible v
      let visit : FaceTraversal n := ⟨s.face.marks, pending, v :: s.face.covered⟩
      let expanded := collectFaceNeighbors stamp eligible probe.out.2 visit
      let updated : IndexedFaceTraversal n :=
        ⟨probe.out.1, s.contacts.setIfInBounds v.val probe.out.2, expanded.out⟩
      have hProbeSize : updated.cursors.size = n := (seekBoundaryContacts_lookup s.cursors hSize y eligible v v).1
      simp only [traverseIndexedFace, hPending]
      change boundaryContactRow (traverseIndexedFace y stamp eligible fuel updated).out.cursors later future i = _
      exact (ih updated hProbeSize).trans (seekBoundaryContacts_future s.cursors hSize hTime eligible future v i)

theorem collectIndexedTiedFace_verified {n : Nat} (y : ℝ) (stamp : Nat) (eligible : Fin n → Bool)
    (cursors : Array (BoundaryCursorData (Fin n))) (contacts : Array (List (Fin n)))
    (marks : Array Nat) (start : Fin n) (hCursors : cursors.size = n) (hMarks : marks.size = n)
    (hFresh : ∀ v : Fin n, marks.getD v.val 0 < stamp) (hStart : eligible start = true)
    (hConnected : ∀ v, eligible v = true →
      Relation.ReflTransGen (fun a b => b ∈ boundaryContactRow cursors y eligible a ∧ eligible b = true) start v) :
    let result := collectIndexedTiedFace y stamp eligible cursors contacts marks start
    result.out.face.covered.Nodup ∧ (∀ v, v ∈ result.out.face.covered ↔ eligible v = true) ∧
      result.out.face.marks.size = n ∧ (∀ v : Fin n, result.out.face.marks.getD v.val 0 < stamp + 1) ∧
      result.out.cursors.size = n ∧
      result.steps + 12 * indexedBoundaryWork n result.out.cursors ≤
        12 * indexedBoundaryWork n cursors + 284 * result.out.face.covered.length + 16 := by
  let face : FaceTraversal n := ⟨marks.setIfInBounds start.val stamp, [start], []⟩
  let initial : IndexedFaceTraversal n := ⟨cursors, contacts, face⟩
  let result := traverseIndexedFace y stamp eligible n initial
  let ref := collectTiedFace stamp eligible (boundaryContactRow cursors y eligible) marks start
  obtain ⟨hSize, _, hSim⟩ := traverseIndexedFace_simulates y stamp eligible n initial hCursors
  obtain ⟨hNo, hAll, _, hMarkSize, hNext⟩ := collectTiedFace_verified stamp eligible
    (boundaryContactRow cursors y eligible) marks start hMarks hFresh hStart hConnected
  have hEq : result.out.face = ref.out := hSim
  have hSteps := traverseIndexedFace_work y stamp eligible n initial hCursors
  change result.steps + 12 * indexedBoundaryWork n result.out.cursors + 284 * 0 ≤
    12 * indexedBoundaryWork n cursors + 284 * result.out.face.covered.length + 4 at hSteps
  change result.out.face.covered.Nodup ∧ (∀ v, v ∈ result.out.face.covered ↔ eligible v = true) ∧
    result.out.face.marks.size = n ∧ (∀ v : Fin n, result.out.face.marks.getD v.val 0 < stamp + 1) ∧
    result.out.cursors.size = n ∧ result.steps + 12 + 12 * indexedBoundaryWork n result.out.cursors ≤
      12 * indexedBoundaryWork n cursors + 284 * result.out.face.covered.length + 16
  refine ⟨?_, ?_, ?_, ?_, hSize, by omega⟩
  · simpa only [hEq] using hNo
  · simpa only [hEq] using hAll
  · simpa only [hEq] using hMarkSize
  · simpa only [hEq] using hNext

end ConvexLean.AreaEnvelope
