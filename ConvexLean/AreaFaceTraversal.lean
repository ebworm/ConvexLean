import ConvexLean.AreaBridgeFaceConnected

/-! A stamped stack visits a tied support face through existing hull
incidences, charging each scanned row and reusing the marks between events. -/

namespace ConvexLean.AreaEnvelope

open Cost (Counted)

structure FaceTraversal (n : Nat) where
  marks : Array Nat
  pending : List (Fin n)
  covered : List (Fin n)

def FaceTraversal.marked {n : Nat} (s : FaceTraversal n) (stamp : Nat) (v : Fin n) : Prop :=
  s.marks.getD v.val 0 = stamp

private def pushFaceVertex {n : Nat} (s : FaceTraversal n) (stamp : Nat) (v : Fin n) : FaceTraversal n :=
  { s with marks := s.marks.setIfInBounds v.val stamp, pending := v :: s.pending }

def collectFaceNeighbors {n : Nat} (stamp : Nat) (eligible : Fin n → Bool) :
    List (Fin n) → FaceTraversal n → Counted (FaceTraversal n)
  | [], s => ⟨s, 4⟩
  | v :: row, s =>
    let next := if eligible v && decide (s.marks.getD v.val 0 ≠ stamp) then pushFaceVertex s stamp v else s
    let rest := collectFaceNeighbors stamp eligible row next
    ⟨rest.out, rest.steps + 24⟩

theorem collectFaceNeighbors_steps {n : Nat} (stamp : Nat) (eligible : Fin n → Bool)
    (row : List (Fin n)) (s : FaceTraversal n) :
    (collectFaceNeighbors stamp eligible row s).steps = 24 * row.length + 4 := by
  induction row generalizing s with
  | nil => rfl
  | cons v row ih => simp only [collectFaceNeighbors, ih, List.length_cons, Nat.mul_succ]

def traverseFace {n : Nat} (stamp : Nat) (eligible : Fin n → Bool) (neighbors : Fin n → List (Fin n)) :
    Nat → FaceTraversal n → Counted (FaceTraversal n)
  | 0, s => ⟨s, 4⟩
  | fuel + 1, s =>
    match s.pending with
    | [] => ⟨s, 4⟩
    | v :: pending =>
      let expanded := collectFaceNeighbors stamp eligible (neighbors v) ⟨s.marks, pending, v :: s.covered⟩
      let rest := traverseFace stamp eligible neighbors fuel expanded.out
      ⟨rest.out, expanded.steps + rest.steps + 20⟩

def collectTiedFace {n : Nat} (stamp : Nat) (eligible : Fin n → Bool) (neighbors : Fin n → List (Fin n))
    (marks : Array Nat) (start : Fin n) : Counted (FaceTraversal n) :=
  let initial := pushFaceVertex (⟨marks, [], []⟩ : FaceTraversal n) stamp start
  let collected := traverseFace stamp eligible neighbors n initial
  ⟨collected.out, collected.steps + 12⟩

private theorem marksAfterPush {n : Nat} (s : FaceTraversal n) (hSize : s.marks.size = n)
    (stamp : Nat) (v w : Fin n) :
    (pushFaceVertex s stamp v).marks.getD w.val 0 =
      if w = v then stamp else s.marks.getD w.val 0 := by
  have hW : w.val < s.marks.size := w.isLt.trans_eq hSize.symm
  have hNew : w.val < (s.marks.setIfInBounds v.val stamp).size := by simpa using hW
  change (s.marks.setIfInBounds v.val stamp).getD w.val 0 = _
  rw [← Array.getElem_eq_getD (h := hNew)]
  by_cases he : w = v
  · subst w
    rw [Array.getElem_setIfInBounds_self, ite_eq_left rfl]
  · have hNe : w.val ≠ v.val := fun h => he (Fin.ext h)
    rw [Array.getElem_setIfInBounds_ne hW (Ne.symm hNe), ite_eq_right he, ← Array.getElem_eq_getD (h := hW)]

private theorem markAfterPush {n : Nat} (s : FaceTraversal n) (hSize : s.marks.size = n)
    (stamp : Nat) (v w : Fin n) :
    (pushFaceVertex s stamp v).marked stamp w ↔ w = v ∨ s.marked stamp w := by
  unfold FaceTraversal.marked
  rw [marksAfterPush s hSize]
  by_cases he : w = v <;> simp [he]

private structure FaceTraversal.Valid {n : Nat} (stamp : Nat) (eligible : Fin n → Bool)
    (s : FaceTraversal n) : Prop where
  marksSize : s.marks.size = n
  marked_iff : ∀ v, s.marked stamp v ↔ v ∈ s.pending ++ s.covered
  nodup : (s.pending ++ s.covered).Nodup
  eligible_of_marked : ∀ v, s.marked stamp v → eligible v = true
  stampBound : ∀ v : Fin n, s.marks.getD v.val 0 ≤ stamp

private theorem valid_pushFaceVertex {n : Nat} {stamp : Nat} {eligible : Fin n → Bool}
    {s : FaceTraversal n} (hValid : s.Valid stamp eligible) {v : Fin n}
    (hV : eligible v = true) (hFresh : ¬ s.marked stamp v) : (pushFaceVertex s stamp v).Valid stamp eligible := by
  refine ⟨by simpa [pushFaceVertex] using hValid.marksSize, ?_, ?_, ?_, ?_⟩
  · intro w
    rw [markAfterPush s hValid.marksSize, hValid.marked_iff]
    simp only [pushFaceVertex, List.cons_append, List.mem_cons]
  · exact List.nodup_cons.mpr ⟨fun hv => hFresh ((hValid.marked_iff v).mpr hv), hValid.nodup⟩
  · intro w hw
    rcases (markAfterPush s hValid.marksSize stamp v w).mp hw with he | he
    · exact he.symm ▸ hV
    · exact hValid.eligible_of_marked w he
  · intro w
    rw [marksAfterPush s hValid.marksSize]
    split
    · exact le_rfl
    · exact hValid.stampBound w

private theorem collectFaceNeighbors_verified {n : Nat} (stamp : Nat) (eligible : Fin n → Bool)
    (row : List (Fin n)) (s : FaceTraversal n) (hValid : s.Valid stamp eligible) :
    let result := (collectFaceNeighbors stamp eligible row s).out
    result.Valid stamp eligible ∧ result.covered = s.covered ∧
      ∀ w, (s.marked stamp w ∨ w ∈ row ∧ eligible w = true) → result.marked stamp w := by
  induction row generalizing s with
  | nil =>
    exact ⟨hValid, rfl, fun w hw => hw.resolve_right fun h => List.not_mem_nil h.1⟩
  | cons v row ih =>
    by_cases hp : (eligible v && decide (s.marks.getD v.val 0 ≠ stamp)) = true
    · have hp' : eligible v = true ∧ ¬ s.marked stamp v := by
        simpa [FaceTraversal.marked] using hp
      have hPush := valid_pushFaceVertex hValid hp'.1 hp'.2
      obtain ⟨hNext, hCovered, hMarked⟩ := ih _ hPush
      simp only [collectFaceNeighbors, ite_eq_left hp]
      refine ⟨hNext, hCovered, fun w hw => hMarked w ?_⟩
      rw [markAfterPush s hValid.marksSize]
      simp only [List.mem_cons] at hw
      tauto
    · obtain ⟨hNext, hCovered, hMarked⟩ := ih _ hValid
      simp only [collectFaceNeighbors, ite_eq_right hp]
      refine ⟨hNext, hCovered, fun w hw => hMarked w ?_⟩
      rcases hw with hw | ⟨hw, hEligible⟩
      · exact Or.inl hw
      rcases List.mem_cons.mp hw with he | hw
      · subst w
        left
        by_contra hUnmarked
        exact hp (by simpa [hEligible, FaceTraversal.marked] using hUnmarked)
      · exact Or.inr ⟨hw, hEligible⟩

private def FaceTraversal.Closed {n : Nat} (stamp : Nat) (eligible : Fin n → Bool)
    (neighbors : Fin n → List (Fin n)) (s : FaceTraversal n) : Prop :=
  ∀ v ∈ s.covered, ∀ w ∈ neighbors v, eligible w = true → s.marked stamp w

def faceRowWork {n : Nat} (neighbors : Fin n → List (Fin n)) (covered : List (Fin n)) : Nat :=
  (covered.map (fun v => (neighbors v).length)).sum

private theorem addToCovered_valid {n : Nat} (stamp : Nat) (eligible : Fin n → Bool)
    (s : FaceTraversal n) (v : Fin n) (pending : List (Fin n)) (hPending : s.pending = v :: pending)
    (hValid : s.Valid stamp eligible) : (⟨s.marks, pending, v :: s.covered⟩ : FaceTraversal n).Valid stamp eligible := by
  have hPerm : (s.pending ++ s.covered).Perm (pending ++ v :: s.covered) := by
    rw [hPending, List.cons_append]
    first | exact List.perm_middle | exact List.perm_middle.symm
  exact ⟨hValid.marksSize, fun w => (hValid.marked_iff w).trans hPerm.mem_iff,
    hPerm.nodup_iff.mp hValid.nodup, hValid.eligible_of_marked, hValid.stampBound⟩

private theorem traverseFace_verified {n : Nat} (stamp : Nat) (eligible : Fin n → Bool)
    (neighbors : Fin n → List (Fin n)) (fuel : Nat) (s : FaceTraversal n)
    (hValid : s.Valid stamp eligible) (hClosed : s.Closed stamp eligible neighbors)
    (hFuel : n ≤ fuel + s.covered.length) :
    let result := traverseFace stamp eligible neighbors fuel s
    result.out.Valid stamp eligible ∧ result.out.pending = [] ∧ result.out.Closed stamp eligible neighbors ∧
      (∀ w, s.marked stamp w → result.out.marked stamp w) ∧
      result.steps + 24 * faceRowWork neighbors s.covered + 24 * s.covered.length ≤
        24 * faceRowWork neighbors result.out.covered + 24 * result.out.covered.length + 4 := by
  induction fuel generalizing s with
  | zero =>
    have hSize : (s.pending ++ s.covered).length ≤ n := by
      rw [← List.toFinset_card_of_nodup hValid.nodup]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have hEmpty : s.pending = [] := List.length_eq_zero_iff.mp (by rw [List.length_append] at hSize; omega)
    refine ⟨hValid, hEmpty, hClosed, fun _ h => h, ?_⟩
    change 4 + 24 * faceRowWork neighbors s.covered + 24 * s.covered.length ≤
      24 * faceRowWork neighbors s.covered + 24 * s.covered.length + 4
    omega
  | succ fuel ih =>
    cases hp : s.pending with
    | nil =>
      have hRun : traverseFace stamp eligible neighbors (fuel + 1) s = ⟨s, 4⟩ := by simp only [traverseFace, hp]
      rw [hRun]
      refine ⟨hValid, hp, hClosed, fun _ h => h, ?_⟩
      change 4 + 24 * faceRowWork neighbors s.covered + 24 * s.covered.length ≤
        24 * faceRowWork neighbors s.covered + 24 * s.covered.length + 4
      omega
    | cons v tail =>
      let moved : FaceTraversal n := ⟨s.marks, tail, v :: s.covered⟩
      let expanded := collectFaceNeighbors stamp eligible (neighbors v) moved
      obtain ⟨hExpand, hCovered, hMark⟩ := collectFaceNeighbors_verified stamp eligible (neighbors v) moved
        (addToCovered_valid stamp eligible s v tail hp hValid)
      change expanded.out.Valid stamp eligible at hExpand
      change expanded.out.covered = moved.covered at hCovered
      change ∀ w, (moved.marked stamp w ∨ w ∈ neighbors v ∧ eligible w = true) → expanded.out.marked stamp w at hMark
      have hMoved : expanded.out.covered = v :: s.covered := hCovered
      have hExpandedClosed : expanded.out.Closed stamp eligible neighbors := by
        intro z hz w hw hEligible
        rw [hMoved] at hz
        rcases List.mem_cons.mp hz with he | hz
        · exact hMark w (Or.inr ⟨he ▸ hw, hEligible⟩)
        · exact hMark w (Or.inl (hClosed z hz w hw hEligible))
      have hFuel' : n ≤ fuel + expanded.out.covered.length := by
        rw [hMoved, List.length_cons]
        omega
      let result := traverseFace stamp eligible neighbors fuel expanded.out
      obtain ⟨hValid', hEmpty, hClosed', hMark', hCost⟩ := ih expanded.out hExpand hExpandedClosed hFuel'
      change result.steps + 24 * faceRowWork neighbors expanded.out.covered + 24 * expanded.out.covered.length ≤
        24 * faceRowWork neighbors result.out.covered + 24 * result.out.covered.length + 4 at hCost
      have hCharge : expanded.steps = 24 * (neighbors v).length + 4 := collectFaceNeighbors_steps _ _ _ _
      have hWork : faceRowWork neighbors expanded.out.covered = (neighbors v).length + faceRowWork neighbors s.covered := by
        simp only [hMoved, faceRowWork, List.map_cons, List.sum_cons]
      rw [hWork, hMoved, List.length_cons] at hCost
      simp only [traverseFace, hp]
      change result.out.Valid stamp eligible ∧ result.out.pending = [] ∧ result.out.Closed stamp eligible neighbors ∧
        (∀ w, s.marked stamp w → result.out.marked stamp w) ∧
        expanded.steps + result.steps + 20 + 24 * faceRowWork neighbors s.covered + 24 * s.covered.length ≤
          24 * faceRowWork neighbors result.out.covered + 24 * result.out.covered.length + 4
      exact ⟨hValid', hEmpty, hClosed', fun w hw => hMark' w (hMark w (Or.inl hw)), by omega⟩

theorem collectTiedFace_verified {n : Nat} (stamp : Nat) (eligible : Fin n → Bool)
    (neighbors : Fin n → List (Fin n)) (marks : Array Nat) (start : Fin n)
    (hSize : marks.size = n) (hFresh : ∀ v : Fin n, marks.getD v.val 0 < stamp)
    (hStart : eligible start = true)
    (hConnected : ∀ v, eligible v = true →
      Relation.ReflTransGen (fun a b => b ∈ neighbors a ∧ eligible b = true) start v) :
    let result := collectTiedFace stamp eligible neighbors marks start
    result.out.covered.Nodup ∧ (∀ v, v ∈ result.out.covered ↔ eligible v = true) ∧
      result.steps ≤ 24 * faceRowWork neighbors result.out.covered + 24 * result.out.covered.length + 16 ∧
      result.out.marks.size = n ∧ ∀ v : Fin n, result.out.marks.getD v.val 0 < stamp + 1 := by
  let empty : FaceTraversal n := ⟨marks, [], []⟩
  let initial := pushFaceVertex empty stamp start
  have hEmpty : empty.Valid stamp eligible := by
    refine ⟨hSize, ?_, by simp [empty], ?_, fun v => (hFresh v).le⟩
    · intro v
      change marks.getD v.val 0 = stamp ↔ v ∈ ([] : List (Fin n))
      exact ⟨fun h => ((hFresh v).ne h).elim, fun h => (List.not_mem_nil h).elim⟩
    · intro v hv
      exact ((hFresh v).ne hv).elim
  have hInitial : initial.Valid stamp eligible := valid_pushFaceVertex hEmpty hStart (hFresh start).ne
  have hClosed : initial.Closed stamp eligible neighbors := by simp [FaceTraversal.Closed, initial, pushFaceVertex, empty]
  obtain ⟨hFinal, hPending, hDone, hPreserved, hCost⟩ :=
    traverseFace_verified stamp eligible neighbors n initial hInitial hClosed (Nat.le_add_right n _)
  let result := traverseFace stamp eligible neighbors n initial
  have hMarked (v : Fin n) : result.out.marked stamp v ↔ v ∈ result.out.covered := by
    simpa only [hPending, List.nil_append] using hFinal.marked_iff v
  have hReach (v : Fin n) (hv : Relation.ReflTransGen (fun a b => b ∈ neighbors a ∧ eligible b = true) start v) :
      result.out.marked stamp v := by
    induction hv with
    | refl => exact hPreserved start ((markAfterPush empty hSize stamp start start).mpr (Or.inl rfl))
    | tail hStep hEdge ih => exact hDone _ ((hMarked _).mp ih) _ hEdge.1 hEdge.2
  have hBudget : result.steps ≤ 24 * faceRowWork neighbors result.out.covered + 24 * result.out.covered.length + 4 := by
    change result.steps + 24 * faceRowWork neighbors initial.covered + 24 * initial.covered.length ≤
      24 * faceRowWork neighbors result.out.covered + 24 * result.out.covered.length + 4 at hCost
    omega
  change result.out.covered.Nodup ∧ (∀ v, v ∈ result.out.covered ↔ eligible v = true) ∧
    result.steps + 12 ≤ 24 * faceRowWork neighbors result.out.covered + 24 * result.out.covered.length + 16 ∧
    result.out.marks.size = n ∧ ∀ v : Fin n, result.out.marks.getD v.val 0 < stamp + 1
  refine ⟨by simpa only [hPending, List.nil_append] using hFinal.nodup, ?_, by omega, hFinal.marksSize,
    fun v => Nat.lt_succ_of_le (hFinal.stampBound v)⟩
  intro v
  exact ⟨fun h => hFinal.eligible_of_marked v ((hMarked v).mpr h),
    fun h => (hMarked v).mp (hReach v (hConnected v h))⟩

end ConvexLean.AreaEnvelope
