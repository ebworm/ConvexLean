import ConvexLean.AreaUpperSampleSelection
import ConvexLean.AreaBoundaryDirectionalPresence

/-! Ordered sample windows transfer geometric continuity of direction
labels to the discrete no-return condition used by the mass bound. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open AreaBuckets (StrictSupport)
open scoped Classical

private theorem directionalLabelRuns_of_between {A B : Type*} (label : A → B) (pieces : List A)
    (hBetween : ∀ front a gap b middle c rest,
      pieces = front ++ a :: (gap ++ b :: (middle ++ c :: rest)) → label a = label c → label a = label b) :
    directionalLabelRuns label pieces := by
  induction pieces with
  | nil => trivial
  | cons a tail ih =>
    cases tail with
    | nil => trivial
    | cons b tail =>
      refine ⟨?_, ih (fun front u gap v middle w rest he hEqual =>
        hBetween (a :: front) u gap v middle w rest (congrArg (List.cons a) he) hEqual)⟩
      intro hDifferent hIn
      obtain ⟨c, hc, hEqual⟩ := List.mem_map.mp hIn
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hDifferent hEqual.symm
      · obtain ⟨middle, rest, he⟩ := List.append_of_mem hc
        exact hDifferent (hBetween [] a [] b middle c rest (by simp [he]) hEqual.symm)

private theorem sample_interval_order {V : Type*} (front middle : List (BoundaryPiece V)) (a : BoundaryPiece V)
    (x y : ℝ) (hOrdered : (front ++ a :: middle).Pairwise BoundaryPiece.endsBefore)
    (hFinite : ∀ q ∈ front ++ a :: middle, ∃ cap, q.endsAt = some cap)
    (hx : StrictlyBeforeCap a.endsAt x) (hy : StrictlyAfterCap ((front ++ a :: middle).getLast?.bind BoundaryPiece.endsAt) y) : x < y := by
  obtain ⟨capA, hCapA⟩ := hFinite a (List.mem_append_right _ List.mem_cons_self)
  have hLast (p : BoundaryPiece V) (ps : List (BoundaryPiece V)) : ∃ last, (p :: ps).getLast? = some last := by
    cases he : (p :: ps).getLast? with
    | none => simp [List.getLast?_eq_none_iff] at he
    | some q => exact ⟨q, rfl⟩
  obtain ⟨last, hTail⟩ := hLast a middle
  have hFinal : (front ++ a :: middle).getLast? = some last := by simp [List.getLast?_append, hTail]
  obtain ⟨capLast, hCapLast⟩ := hFinite last (List.mem_of_getLast? hFinal)
  have hLE : capA ≤ capLast := by
    rcases List.mem_cons.mp (List.mem_of_getLast? hTail) with rfl | hMid
    · exact (Option.some.inj (hCapA.symm.trans hCapLast)).le
    · exact ((List.pairwise_cons.mp (List.pairwise_append.mp hOrdered).2.1).1 last hMid capA capLast hCapA hCapLast).le
  exact (hx capA hCapA).trans_le (hLE.trans (hy capLast (by simp [hFinal, hCapLast])).le)

theorem sampledBoundary_directionalRuns {V : Type*} (lift : V → Lift) (hX : Function.Injective fun v => (lift v).1.1)
    (S : Set Lift) (owner : V) (pieces : List (BoundaryPiece V))
    (hOrder : pieces.Pairwise BoundaryPiece.endsBefore)
    (hCaps : ∀ before p after, pieces = before ++ p :: after → ∀ q ∈ before, ∃ cap, q.endsAt = some cap)
    (hSample : ∀ before p after, pieces = before ++ p :: after →
      ∃ y x, StrictlyAfterCap (before.getLast?.bind BoundaryPiece.endsAt) y ∧ StrictlyBeforeCap p.endsAt y ∧
        StrictSupport S (lift owner) (x, y) ∧ BoundarySlice lift S owner p y)
    (hTurn : ∀ v, v ≠ owner → lift v ∈ S → ∀ w ∈ S, w ≠ lift owner → w ≠ lift v → orient (lift owner).1 (lift v).1 w.1 ≠ 0) :
    directionalLabelRuns (fun p => p.west.map BoundaryLimit.neighbor) pieces ∧
      directionalLabelRuns (fun p => p.east.map BoundaryLimit.neighbor) pieces := by
  have hTriple (front : List (BoundaryPiece V)) (a : BoundaryPiece V) (gap : List (BoundaryPiece V))
      (b : BoundaryPiece V) (middle : List (BoundaryPiece V)) (c : BoundaryPiece V) (rest : List (BoundaryPiece V))
      (he : pieces = front ++ a :: (gap ++ b :: (middle ++ c :: rest))) :
      ∃ lo mid hi xA xB xC, mid ∈ Set.Ioo lo hi ∧ StrictSupport S (lift owner) (xA, lo) ∧
        StrictSupport S (lift owner) (xB, mid) ∧ StrictSupport S (lift owner) (xC, hi) ∧
        BoundarySlice lift S owner a lo ∧ BoundarySlice lift S owner b mid ∧ BoundarySlice lift S owner c hi := by
    let beforeB := front ++ a :: gap
    let beforeC := beforeB ++ b :: middle
    have hB : pieces = beforeB ++ b :: (middle ++ c :: rest) := by simpa [beforeB, List.append_assoc] using he
    have hC : pieces = beforeC ++ c :: rest := by simpa [beforeC, List.append_assoc] using hB
    obtain ⟨lo, xA, _, hCapA, hStrictA, hSliceA⟩ := hSample front a _ he
    obtain ⟨mid, xB, hFirstB, hCapB, hStrictB, hSliceB⟩ := hSample beforeB b _ hB
    obtain ⟨hi, xC, hFirstC, _, hStrictC, hSliceC⟩ := hSample beforeC c rest hC
    have hOrderB := (List.pairwise_append.mp (hB ▸ hOrder)).1
    have hOrderC := (List.pairwise_append.mp (hC ▸ hOrder)).1
    have hLo := sample_interval_order front gap a lo mid hOrderB (hCaps beforeB b _ hB) hCapA hFirstB
    have hHi := sample_interval_order beforeB middle b mid hi hOrderC (hCaps beforeC c rest hC) hCapB hFirstC
    exact ⟨lo, mid, hi, xA, xB, xC, ⟨hLo, hHi⟩, hStrictA, hStrictB, hStrictC, hSliceA, hSliceB, hSliceC⟩
  refine ⟨directionalLabelRuns_of_between _ _ ?_, directionalLabelRuns_of_between _ _ ?_⟩
  · intro front a gap b middle c rest he hSame
    obtain ⟨lo, mid, hi, xA, xB, xC, hMid, hA, hB, hC, hSliceA, hSliceB, hSliceC⟩ := hTriple front a gap b middle c rest he
    exact westLabel_between_samples lift hX S owner a b c lo mid hi xA xB xC hMid hSliceA hSliceB hSliceC hA hB hC hTurn hSame
  · intro front a gap b middle c rest he hSame
    obtain ⟨lo, mid, hi, xA, xB, xC, hMid, hA, hB, hC, hSliceA, hSliceB, hSliceC⟩ := hTriple front a gap b middle c rest he
    exact eastLabel_between_samples lift hX S owner a b c lo mid hi xA xB xC hMid hSliceA hSliceB hSliceC hA hB hC hTurn hSame

end ConvexLean.AreaEnvelope
