import ConvexLean.AreaUpperTapeCut
import ConvexLean.AreaSeamMarkerCoverage

/-! Erase child-cap jobs from the physical tape. The remaining stream
updates the contact pair exactly at the bottoms of bridge segments. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped Classical

def UpperMergeJob.isSeam {n : Nat} : UpperMergeJob n → Bool
  | .childCap _ => false
  | .seamChange _ _ _ _ => true

theorem upperTapeBefore_eq_filter {n : Nat} (tape : List (UpperMergeMarker n)) (y : ℝ)
    (hSorted : tape.Pairwise (fun a b => a.ordinate ≤ b.ordinate)) :
    upperTapeBefore tape y = tape.filter (fun m => decide (m.ordinate ≤ y)) := by
  obtain ⟨hCut, hBefore, hAfter⟩ := upperTape_cut tape y hSorted
  have hL : (upperTapeBefore tape y).filter (fun m => decide (m.ordinate ≤ y)) = upperTapeBefore tape y := by
    apply List.filter_eq_self.mpr
    exact fun m hm => decide_eq_true_eq.mpr (hBefore m hm)
  have hR : (upperTapeAfter tape y).filter (fun m => decide (m.ordinate ≤ y)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro m hm
    simp [(hAfter m hm).not_ge]
  conv_rhs => rw [hCut, List.filter_append, hL, hR, List.append_nil]

theorem mergeUpperMarkers_seam_filter {n : Nat} (seam caps : List (UpperMergeMarker n))
    (hSeam : ∀ m ∈ seam, m.job.isSeam = true) (hCaps : ∀ m ∈ caps, m.job.isSeam = false) :
    (mergeUpperMarkers seam caps).out.filter (fun m => m.job.isSeam) = seam := by
  induction seam generalizing caps with
  | nil =>
    simp only [mergeUpperMarkers]
    apply List.filter_eq_nil_iff.mpr
    exact fun m hm => by simp [hCaps m hm]
  | cons a tail ih =>
    induction caps with
    | nil =>
      simp only [mergeUpperMarkers]
      apply List.filter_eq_self.mpr
      exact hSeam
    | cons b rest ihCaps =>
      by_cases hab : a.ordinate ≤ b.ordinate
      · simp only [mergeUpperMarkers, ite_eq_left hab, List.filter_cons, hSeam a List.mem_cons_self, ite_true]
        rw [ih _ (fun m hm => hSeam m (List.mem_cons_of_mem _ hm)) hCaps]
      · simp only [mergeUpperMarkers, ite_eq_right hab, List.filter_cons, hCaps b List.mem_cons_self, Bool.false_eq_true, ite_false]
        exact ihCaps (fun m hm => hCaps m (List.mem_cons_of_mem _ hm))

theorem logicalOutgoingPair_filter {n : Nat} (tape : List (UpperMergeMarker n)) (pair : Fin n × Fin n) :
    logicalOutgoingPair tape pair = logicalOutgoingPair (tape.filter (fun m => m.job.isSeam)) pair := by
  induction tape generalizing pair with
  | nil => rfl
  | cons m rest ih =>
    cases he : m.job with
    | childCap owner =>
      simp only [logicalOutgoingPair, List.filter_cons, he, UpperMergeJob.isSeam, UpperMergeJob.outgoingPair,
        Bool.false_eq_true, ite_false]
      exact ih _
    | seamChange a b c d =>
      simp only [logicalOutgoingPair, List.filter_cons, he, UpperMergeJob.isSeam, UpperMergeJob.outgoingPair, ite_true]
      exact ih _

theorem seamSwitchMarkers_isSeam {n : Nat} (left right : Fin n) (segments : List (BridgeSegment n)) :
    ∀ m ∈ (seamSwitchMarkers left right segments).out, m.job.isSeam = true := by
  induction segments generalizing left right with
  | nil => simp [seamSwitchMarkers]
  | cons head tail ih =>
    intro m hm
    by_cases h : left = head.left ∧ right = head.right
    · simp only [seamSwitchMarkers, ite_eq_left h] at hm
      exact ih _ _ m hm
    · simp only [seamSwitchMarkers, ite_eq_right h] at hm
      rcases List.mem_cons.mp hm with rfl | hm
      · rfl
      · exact ih _ _ m hm

theorem logicalOutgoingPair_merge_cut {n : Nat} (seam caps : List (UpperMergeMarker n))
    (hSeam : ∀ m ∈ seam, m.job.isSeam = true) (hCaps : ∀ m ∈ caps, m.job.isSeam = false)
    (hSeamOrd : seam.Pairwise (fun a b => a.ordinate ≤ b.ordinate))
    (hCapsOrd : caps.Pairwise (fun a b => a.ordinate ≤ b.ordinate)) (y : ℝ) (initial : Fin n × Fin n) :
    logicalOutgoingPair (upperTapeBefore (mergeUpperMarkers seam caps).out y) initial =
      logicalOutgoingPair (upperTapeBefore seam y) initial := by
  have hSorted := (mergeUpperMarkers_verified seam caps hSeamOrd hCapsOrd).1
  rw [logicalOutgoingPair_filter, upperTapeBefore_eq_filter _ _ hSorted, upperTapeBefore_eq_filter _ _ hSeamOrd]
  have hComm (tape : List (UpperMergeMarker n)) :
      (tape.filter (fun m => decide (m.ordinate ≤ y))).filter (fun m => m.job.isSeam) =
      (tape.filter (fun m => m.job.isSeam)).filter (fun m => decide (m.ordinate ≤ y)) := by
    simpa only [List.filter_filter] using congrArg (List.filter · tape)
      (funext (fun m => Bool.and_comm (m.job.isSeam) (decide (m.ordinate ≤ y))))
  rw [hComm, mergeUpperMarkers_seam_filter seam caps hSeam hCaps]

theorem mergeUpperMarkers_seam_precedence {n : Nat} (seam caps : List (UpperMergeMarker n))
    (hSeam : ∀ m ∈ seam, m.job.isSeam = true) (hCaps : ∀ m ∈ caps, m.job.isSeam = false)
    (hSeamOrd : seam.Pairwise (fun a b => a.ordinate ≤ b.ordinate))
    (hCapsOrd : caps.Pairwise (fun a b => a.ordinate ≤ b.ordinate)) :
    (mergeUpperMarkers seam caps).out.Pairwise
      (fun a b => a.ordinate = b.ordinate → a.job.isSeam = false → b.job.isSeam = false) := by
  induction seam generalizing caps with
  | nil =>
    simp only [mergeUpperMarkers]
    exact List.pairwise_of_forall_mem_list (fun a ha b hb _ _ => hCaps b hb)
  | cons a tail ih =>
    obtain ⟨hOrdA, hOrdTail⟩ := List.pairwise_cons.mp hSeamOrd
    induction caps with
    | nil =>
      simp only [mergeUpperMarkers]
      exact List.pairwise_of_forall_mem_list (fun m hm _ _ _ he =>
        False.elim (Bool.noConfusion ((hSeam m hm).symm.trans he)))
    | cons b rest ihRest =>
      have hOrdRest := hCapsOrd.of_cons
      by_cases hab : a.ordinate ≤ b.ordinate
      · simp only [mergeUpperMarkers, ite_eq_left hab, List.pairwise_cons]
        refine ⟨fun next hNext hEq hCap => ?_, ih (b :: rest) (fun m hm => hSeam m (List.mem_cons_of_mem _ hm))
          hCaps hOrdTail hCapsOrd⟩
        exact False.elim (Bool.noConfusion ((hSeam a List.mem_cons_self).symm.trans hCap))
      · simp only [mergeUpperMarkers, ite_eq_right hab, List.pairwise_cons]
        refine ⟨fun next hNext hEq hCap => ?_, ihRest (fun m hm => hCaps m (List.mem_cons_of_mem _ hm)) hOrdRest⟩
        have hIn := (mergeUpperMarkers_verified (a :: tail) rest hSeamOrd hOrdRest).2.1 next
        rcases hIn.mp hNext with hA | hB
        · have hLe : a.ordinate ≤ next.ordinate := by
            rcases List.mem_cons.mp hA with rfl | hTail
            · exact le_rfl
            · exact hOrdA next hTail
          exact False.elim (hab (hLe.trans_eq hEq.symm))
        · exact hCaps next (List.mem_cons_of_mem _ hB)

end ConvexLean.AreaEnvelope
