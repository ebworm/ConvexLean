import ConvexLean.EmptyTriangleLatestNeighbors

/-! Waiting rows through entry to a branch, a return, and a change of target. -/
namespace ConvexLean.EmptyTriangleStageRows

open EmptyTriangleOrderedForest (Parents)
open EmptyTriangleLatestNeighbors (Rules)

variable {n : Nat}

def replace (rows : Fin n → List (Fin n)) (i : Fin n) (value : List (Fin n)) : Fin n → List (Fin n) :=
  fun j => if j = i then value else rows j

def AtTarget (rows : Fin n → List (Fin n)) (j : Fin n) (p : Parents (Fin n))
    (pending reported : List (Fin n)) : Prop :=
  ∀ i a, a ∈ rows i ↔
    if i = j then a ∈ reported else p.next a = some i ∧ a ∉ pending ∧ a ∉ reported

theorem AtTarget.descend {rows : Fin n → List (Fin n)} {j i x : Fin n} {p : Parents (Fin n)}
    {pending reported tail : List (Fin n)} (h : AtTarget rows j p pending reported)
    (hne : i ≠ j) (hrow : rows i = x::tail) (hNd : x ∉ tail) :
    AtTarget (replace rows i tail) j p (x::pending) reported := by
  have hx : x ∈ rows i := by simp [hrow]
  have hState : p.next x = some i ∧ x ∉ pending ∧ x ∉ reported := by simpa [hne] using (h i x).mp hx
  intro k a
  by_cases hk : k = i
  · subst k
    simp only [replace, ite_true, ite_eq_right hne]
    rw [show a ∈ tail ↔ a ∈ rows i ∧ a ≠ x by
      rw [hrow]
      by_cases he : a = x
      · subst a
        simp [hNd]
      · simp [he]]
    rw [h]
    simp only [ite_eq_right hne, List.mem_cons, not_or]
    tauto
  · simp only [replace, ite_eq_right hk]
    rw [h]
    by_cases hj : k = j
    · simp [hj]
    · simp only [ite_eq_right hj, List.mem_cons, not_or]
      constructor
      · rintro ⟨hOwner,hUnqueued,hUnreported⟩
        refine ⟨hOwner, ⟨fun he => ?_, hUnqueued⟩, hUnreported⟩
        have hxOwner : p.next x = some k := he ▸ hOwner
        exact hk (Option.some.inj (hxOwner.symm.trans hState.1))
      · rintro ⟨hOwner,⟨_,hUnqueued⟩,hUnreported⟩
        exact ⟨hOwner,hUnqueued,hUnreported⟩

theorem AtTarget.emit {rows : Fin n → List (Fin n)} {j x : Fin n} {p : Parents (Fin n)}
    {pending reported : List (Fin n)} (h : AtTarget rows j p (x::pending) reported) :
    AtTarget (replace rows j (rows j ++ [x])) j p pending (x::reported) := by
  intro k a
  by_cases hk : k = j
  · subst k
    have he : a ∈ rows j ↔ a ∈ reported := by simpa using h j a
    simp [replace, he, or_comm]
  · simp only [replace, ite_eq_right hk]
    rw [h]
    simp only [ite_eq_right hk, List.mem_cons, not_or]
    tauto

theorem AtTarget.advance {visible : Fin n → Fin n → Prop} {turn : Fin n → Fin n → Fin n → Bool}
    (rules : Rules visible turn) {rows : Fin n → List (Fin n)} {j k : Fin n}
    {p : Parents (Fin n)} {reported : List (Fin n)} (hStep : j.val+1 = k.val)
    (hParents : EmptyTriangleLatestNeighbors.Represents visible j.val p)
    (h : AtTarget rows j p [] reported) (hReported : ∀ a, a ∈ reported ↔ visible a j) :
    AtTarget rows k (EmptyTriangleLatestNeighbors.advance rules p j hParents) [j] [] := by
  classical
  let p' := EmptyTriangleLatestNeighbors.advance rules p j hParents
  have hAdvance := EmptyTriangleLatestNeighbors.advance_represents rules p j hParents
  have hNE : k ≠ j := fun he => by have hv := congrArg Fin.val he; omega
  intro i a
  change a ∈ rows i ↔ if i = k then a ∈ ([] : List (Fin n)) else p'.next a = some i ∧ a ∉ [j] ∧ a ∉ ([] : List (Fin n))
  by_cases hi : i = k
  · subst i
    simp only [ite_true, List.not_mem_nil, iff_false]
    intro ha
    have hOwner : p.next a = some k := (by simpa [hNE] using (h k a).mp ha :
      p.next a = some k ∧ ¬ a ∈ reported).1
    have hOld := ((hParents a k).mp hOwner).1
    omega
  · simp only [ite_eq_right hi, List.mem_singleton, List.not_mem_nil, not_false_eq_true, and_true]
    by_cases hj : i = j
    · subst i
      have he : a ∈ rows j ↔ visible a j := (by simpa using h j a : _ ↔ a ∈ reported).trans (hReported a)
      rw [he]
      constructor
      · intro ha
        exact ⟨EmptyTriangleLatestNeighbors.advance_of_visible rules p j hParents ha,
          (rules.ordered a j ha).ne⟩
      · rintro ⟨ha,_⟩
        exact ((hAdvance a j).mp ha).2.1
    · rw [h]
      simp only [ite_eq_right hj, List.not_mem_nil, not_false_eq_true, true_and, hReported]
      by_cases hv : visible a j
      · have he : p'.next a = some j := EmptyTriangleLatestNeighbors.advance_of_visible rules p j hParents hv
        simp [hv, he, Ne.symm hj]
      · have he : p'.next a = p.next a := EmptyTriangleLatestNeighbors.advance_of_hidden rules p j hParents hv
        rw [he]
        simp only [hv, not_false_eq_true, and_true]
        refine ⟨fun ha => ⟨ha,?_⟩, And.left⟩
        intro hEq
        subst a
        have hOld := (hParents j i).mp ha
        have hOrder : j.val < i.val := rules.ordered j i hOld.2.1
        have hiBefore : i.val < j.val := hOld.1
        omega

/-- A completed phase reports all visible predecessors. A largest missing
    predecessor would still be in a reported vertex's blocked queue. -/
theorem AtTarget.coverage {visible : Fin n → Fin n → Prop} {turn : Fin n → Fin n → Fin n → Bool}
    (rules : Rules visible turn) {rows : Fin n → List (Fin n)} {j : Fin n}
    {p : Parents (Fin n)} {reported : List (Fin n)}
    (hParents : EmptyTriangleLatestNeighbors.Represents visible j.val p)
    (h : AtTarget rows j p [] reported)
    (hAdjacent : ∀ a : Fin n, a.val+1 = j.val → a ∈ reported)
    (hBlocked : ∀ b ∈ reported, ∀ a ∈ rows b, turn a b j ≠ true) :
    ∀ a, visible a j → a ∈ reported := by
  classical
  intro v hv
  by_contra hNot
  let missing : Finset (Fin n) := Finset.univ.filter fun a => visible a j ∧ a ∉ reported
  have hMissing : missing.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv,hNot⟩⟩
  obtain ⟨a,ha,hMax⟩ := missing.exists_max_image id hMissing
  obtain ⟨haVis,haNot⟩ := (Finset.mem_filter.mp ha).2
  have hBefore : a.val+1 < j.val := by
    have hLt : a.val < j.val := rules.ordered a j haVis
    have hGap : a.val+1 ≠ j.val := fun he => haNot (hAdjacent a he)
    omega
  let next : Fin n := ⟨a.val+1, hBefore.trans j.isLt⟩
  let prior : Finset (Fin n) := Finset.univ.filter fun b => b < j ∧ visible a b
  have hPrior : prior.Nonempty := ⟨next, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hBefore, rules.adjacent a next rfl⟩⟩
  obtain ⟨b,hb,hLatest⟩ := prior.exists_max_image id hPrior
  obtain ⟨hbTarget,hab⟩ := (Finset.mem_filter.mp hb).2
  have hLast (w : Fin n) (hbw : b < w) (hwt : w < j) : ¬ visible a w :=
    fun he => hbw.not_ge (hLatest w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt, he⟩))
  obtain ⟨hbVis,hTurn⟩ := rules.extendLast a b j hab hbTarget haVis hLast
  have hbYes : b ∈ reported := by
    by_contra hn
    exact (rules.ordered a b hab).not_ge (hMax b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbVis, hn⟩))
  have hOwner := (hParents a b).mpr ⟨hbTarget,hab,hLast⟩
  have haQueue : a ∈ rows b := (h b a).mpr (by simp [hbTarget.ne,hOwner,haNot])
  exact hBlocked b hbYes a haQueue hTurn

end ConvexLean.EmptyTriangleStageRows
