import ConvexLean.AreaAffineRightOrder

/-! Merge the two ordinate-sorted child cap tapes with the seam's contact
changes. At a simultaneous event the outgoing seam pair is installed
before child cap updates. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)
open scoped Classical

inductive UpperMergeJob (n : Nat) where
  | childCap (owner : Fin n)
  | seamChange (oldLeft oldRight newLeft newRight : Fin n)

structure UpperMergeMarker (n : Nat) where
  ordinate : ℝ
  job : UpperMergeJob n

def mergeUpperMarkers {n : Nat} : List (UpperMergeMarker n) → List (UpperMergeMarker n) → Counted (List (UpperMergeMarker n))
  | [], right => ⟨right, 4⟩
  | left, [] => ⟨left, 4⟩
  | a :: left, b :: right =>
    if a.ordinate ≤ b.ordinate then
      let rest := mergeUpperMarkers left (b :: right)
      ⟨a :: rest.out, rest.steps + 28⟩
    else
      let rest := mergeUpperMarkers (a :: left) right
      ⟨b :: rest.out, rest.steps + 28⟩
termination_by left right => left.length + right.length
decreasing_by all_goals simp_wf

private theorem consUpperMarker_sorted {n : Nat} {a : UpperMergeMarker n} {L R joined : List (UpperMergeMarker n)}
    (hMembers : ∀ m, m ∈ joined ↔ m ∈ L ∨ m ∈ R)
    (hTail : joined.Pairwise (fun p q => p.ordinate ≤ q.ordinate))
    (hL : ∀ m ∈ L, a.ordinate ≤ m.ordinate) (hR : ∀ m ∈ R, a.ordinate ≤ m.ordinate) :
    (a :: joined).Pairwise (fun p q => p.ordinate ≤ q.ordinate) :=
  List.pairwise_cons.mpr ⟨fun m hm => ((hMembers m).mp hm).elim (hL m) (hR m), hTail⟩

theorem mergeUpperMarkers_verified {n : Nat} (left right : List (UpperMergeMarker n))
    (hLeft : left.Pairwise (fun p q => p.ordinate ≤ q.ordinate))
    (hRight : right.Pairwise (fun p q => p.ordinate ≤ q.ordinate)) :
    let result := mergeUpperMarkers left right
    result.out.Pairwise (fun p q => p.ordinate ≤ q.ordinate) ∧
    (∀ m, m ∈ result.out ↔ m ∈ left ∨ m ∈ right) ∧
    result.out.length = left.length + right.length ∧ result.steps ≤ 28 * (left.length + right.length) + 4 := by
  induction left generalizing right with
  | nil => simp [mergeUpperMarkers, hRight]
  | cons a left ih =>
    obtain ⟨hHeadA, hTailA⟩ := List.pairwise_cons.mp hLeft
    induction right with
    | nil => simp [mergeUpperMarkers, hLeft]
    | cons b right ihRight =>
      obtain ⟨hHeadB, hTailB⟩ := List.pairwise_cons.mp hRight
      by_cases hab : a.ordinate ≤ b.ordinate
      · obtain ⟨hSorted, hMember, hLength, hWork⟩ := ih (b :: right) hTailA hRight
        simp only [mergeUpperMarkers, ite_eq_left hab]
        refine ⟨consUpperMarker_sorted hMember hSorted hHeadA ?_, ?_, ?_, ?_⟩
        · intro m hm
          rcases List.mem_cons.mp hm with rfl | hm
          · exact hab
          · exact hab.trans (hHeadB m hm)
        · intro m
          simp only [List.mem_cons, hMember]
          tauto
        · simp only [List.length_cons] at hLength ⊢
          omega
        · simp only [List.length_cons] at hWork ⊢
          omega
      · obtain ⟨hSorted, hMember, hLength, hWork⟩ := ihRight hTailB
        simp only [mergeUpperMarkers, ite_eq_right hab]
        refine ⟨consUpperMarker_sorted hMember hSorted ?_ hHeadB, ?_, ?_, ?_⟩
        · intro m hm
          have hba := le_of_lt (lt_of_not_ge hab)
          rcases List.mem_cons.mp hm with rfl | hm
          · exact hba
          · exact hba.trans (hHeadA m hm)
        · intro m
          simp only [List.mem_cons, hMember]
          tauto
        · simp only [List.length_cons] at hLength ⊢
          omega
        · simp only [List.length_cons] at hWork ⊢
          omega

theorem mergeUpperMarkers_simultaneous {n : Nat} (left right : List (UpperMergeMarker n))
    (hLeft : left.Pairwise (fun p q => p.ordinate ≤ q.ordinate))
    (hRight : right.Pairwise (fun p q => p.ordinate ≤ q.ordinate)) (y : ℝ) :
    (mergeUpperMarkers left right).out.filter (fun m => decide (m.ordinate = y)) =
      left.filter (fun m => decide (m.ordinate = y)) ++ right.filter (fun m => decide (m.ordinate = y)) := by
  induction left generalizing right with
  | nil => simp [mergeUpperMarkers]
  | cons a left ih =>
    obtain ⟨hHeadA, hTailA⟩ := List.pairwise_cons.mp hLeft
    induction right with
    | nil => simp [mergeUpperMarkers]
    | cons b right ihRight =>
      have hTailB := hRight.of_cons
      by_cases hab : a.ordinate ≤ b.ordinate
      · have hTick := ih (b :: right) hTailA hRight
        simp only [List.filter_cons, decide_eq_true_eq] at hTick
        simp only [mergeUpperMarkers, ite_eq_left hab, List.filter_cons, decide_eq_true_eq]
        split
        · rw [List.cons_append, hTick]
        · rw [hTick]
      · have hTick := ihRight hTailB
        simp only [mergeUpperMarkers, ite_eq_right hab]
        by_cases hY : b.ordinate = y
        · have hEmpty : ((a :: left).filter (fun m => decide (m.ordinate = y))) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro m hm
            have hA : a.ordinate ≤ m.ordinate := by
              rcases List.mem_cons.mp hm with rfl | hm
              · exact le_rfl
              · exact hHeadA m hm
            have hStrict : y < m.ordinate := hY ▸ (lt_of_not_ge hab).trans_le hA
            simp [hStrict.ne']
          rw [hEmpty]
          simp only [List.filter_cons, hY, decide_true, ite_true]
          rw [hTick, hEmpty]
          rfl
        · simp only [List.filter_cons, hY, decide_false, Bool.false_eq_true, ite_false]
          simpa only [List.filter_cons] using hTick

def seamSwitchMarkers {n : Nat} (left right : Fin n) : List (BridgeSegment n) → Counted (List (UpperMergeMarker n))
  | [] => ⟨[], 4⟩
  | p :: tail =>
    let rest := seamSwitchMarkers p.left p.right tail
    if left = p.left ∧ right = p.right then ⟨rest.out, rest.steps + 16⟩
    else ⟨⟨p.bottom, .seamChange left right p.left p.right⟩ :: rest.out, rest.steps + 24⟩

theorem seamSwitchMarkers_verified {n : Nat} (segments : List (BridgeSegment n)) (lower : ℝ)
    (hChain : BridgeChain segments lower) (left right : Fin n) :
    let result := seamSwitchMarkers left right segments
    result.out.Pairwise (fun p q => p.ordinate ≤ q.ordinate) ∧
    (∀ m ∈ result.out, lower ≤ m.ordinate) ∧
    result.out.length ≤ segments.length ∧ result.steps ≤ 24 * segments.length + 4 := by
  induction segments generalizing lower left right with
  | nil => simp [seamSwitchMarkers]
  | cons p tail ih =>
    have hBottom := hChain.1
    have hNext := hChain.2
    have hTail : (seamSwitchMarkers p.left p.right tail).out.Pairwise (fun p q => p.ordinate ≤ q.ordinate) ∧
        (∀ m ∈ (seamSwitchMarkers p.left p.right tail).out, lower ≤ m.ordinate) ∧
        (seamSwitchMarkers p.left p.right tail).out.length ≤ tail.length ∧
        (seamSwitchMarkers p.left p.right tail).steps ≤ 24 * tail.length + 4 := by
      cases he : p.top with
      | none => rw [he] at hNext; subst tail; simp [seamSwitchMarkers]
      | some top =>
        rw [he] at hNext
        obtain ⟨hOrd, hMin, hLen, hWork⟩ := ih top hNext.2 p.left p.right
        exact ⟨hOrd, fun m hm => hNext.1.le.trans (hMin m hm), hLen, hWork⟩
    obtain ⟨hOrd, hMin, hLen, hWork⟩ := hTail
    by_cases h : left = p.left ∧ right = p.right
    · simp only [seamSwitchMarkers, ite_eq_left h, List.length_cons]
      exact ⟨hOrd, hMin, by omega, by omega⟩
    · simp only [seamSwitchMarkers, ite_eq_right h, List.length_cons]
      refine ⟨List.pairwise_cons.mpr ⟨fun m hm => hBottom.symm ▸ hMin m hm, hOrd⟩, ?_, by omega, by omega⟩
      intro m hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hBottom.ge
      · exact hMin m hm

def prepareUpperMergeTape {n : Nat} (left right seam : List (UpperMergeMarker n)) : Counted (List (UpperMergeMarker n)) :=
  let caps := mergeUpperMarkers left right
  let all := mergeUpperMarkers seam caps.out
  ⟨all.out, caps.steps + all.steps + 4⟩

theorem prepareUpperMergeTape_verified {n : Nat} (left right seam : List (UpperMergeMarker n))
    (hLeft : left.Pairwise (fun p q => p.ordinate ≤ q.ordinate))
    (hRight : right.Pairwise (fun p q => p.ordinate ≤ q.ordinate))
    (hSeam : seam.Pairwise (fun p q => p.ordinate ≤ q.ordinate)) :
    let result := prepareUpperMergeTape left right seam
    result.out.Pairwise (fun p q => p.ordinate ≤ q.ordinate) ∧
    (∀ m, m ∈ result.out ↔ m ∈ left ∨ m ∈ right ∨ m ∈ seam) ∧
    result.out.length = left.length + right.length + seam.length ∧
    result.steps ≤ 56 * (left.length + right.length) + 28 * seam.length + 12 := by
  let caps := mergeUpperMarkers left right
  obtain ⟨hSorted, hMember, hLen, hWork⟩ := mergeUpperMarkers_verified left right hLeft hRight
  obtain ⟨hAll, hIn, hSize, hCost⟩ := mergeUpperMarkers_verified seam caps.out hSeam hSorted
  refine ⟨hAll, ?_, ?_, ?_⟩
  · intro m
    exact (hIn m).trans ((or_congr Iff.rfl (hMember m)).trans (by tauto))
  · change caps.out.length = left.length + right.length at hLen
    change _ = seam.length + caps.out.length at hSize
    change (mergeUpperMarkers seam caps.out).out.length = left.length + right.length + seam.length
    omega
  · change caps.out.length = left.length + right.length at hLen
    change caps.steps ≤ 28 * (left.length + right.length) + 4 at hWork
    change (mergeUpperMarkers seam caps.out).steps ≤ 28 * (seam.length + caps.out.length) + 4 at hCost
    change caps.steps + (mergeUpperMarkers seam caps.out).steps + 4 ≤ _
    omega

end ConvexLean.AreaEnvelope
