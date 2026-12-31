import ConvexLean.RayRank

/-! Linear row transfer along a sorted union of child and bridge events. -/
noncomputable section
namespace ConvexLean.RayRows

open RayOracle
variable {V : Type*} [LinearOrder V]

private def countLE (xs : List ℝ) (lam : ℝ) : ℕ :=
  (xs.filter (fun x => decide (x ≤ lam))).length

private def advance (xs : List ℝ) (event : ℝ) : ℕ × List ℝ :=
  match xs with
  | [] => (0, [])
  | x :: rest => if x ≤ event then (1, rest) else (0, x :: rest)

private theorem advance_spec {child tail : List ℝ} {event : ℝ}
    (hChild : child.Pairwise (· < ·)) (hTail : ∀ x ∈ tail, event < x)
    (hIncluded : ∀ x ∈ child, x ∈ event :: tail) :
    let step := advance child event
    step.1 = countLE child event ∧ step.2.Pairwise (· < ·) ∧
      (∀ x ∈ step.2, x ∈ tail) ∧
      ∀ lam, event ≤ lam → countLE child lam = step.1 + countLE step.2 lam := by
  cases child with
  | nil => simp [advance, countLE]
  | cons x xs =>
    obtain ⟨hHead, hRest⟩ := List.pairwise_cons.mp hChild
    by_cases hx : x ≤ event
    · have he : x = event := by
        rcases List.mem_cons.mp (hIncluded x (List.mem_cons_self ..)) with he | he
        · exact he
        · exact ((hTail x he).not_ge hx).elim
      subst x
      have hFilter : xs.filter (fun x => decide (x ≤ event)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy
        simp only [decide_eq_true_eq]
        exact (hHead y hy).not_ge
      refine ⟨by simp [advance, countLE, hFilter], by simpa [advance] using hRest, ?_, ?_⟩
      · intro y hy
        have hy' : y ∈ xs := by simpa [advance] using hy
        exact (List.mem_cons.mp (hIncluded y (List.mem_cons_of_mem _ hy'))).resolve_left (hHead y hy').ne'
      · intro lam hLam
        simp [advance, countLE, hLam, Nat.add_comm]
    · have hAbove : event < x := lt_of_not_ge hx
      have hFilter : (x :: xs).filter (fun x => decide (x ≤ event)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy
        simp only [decide_eq_true_eq]
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact (hAbove.trans (hHead y hy)).not_ge
      refine ⟨by simp [advance, hx, countLE, hFilter], by simpa [advance, hx] using hChild, ?_, ?_⟩
      · intro y hy
        have hy' : y ∈ x :: xs := by simpa [advance, hx] using hy
        have hYe : y ≠ event := by
          rcases List.mem_cons.mp hy' with rfl | hy'
          · exact hAbove.ne'
          · exact (hAbove.trans (hHead y hy')).ne'
        exact (List.mem_cons.mp (hIncluded y hy')).resolve_left hYe
      · intro lam _
        simp [advance, hx]

/-- Traverse the parent events once. The child cursors only move forward
    and are passed to the next step by their tail pointers. -/
def transfer (left right : Table V) (beta : Option ℝ) :
    List ℝ → List ℝ → List ℝ → ℕ → ℕ → Cost.Counted (List (Row V))
  | [], _, _, _, _ => ⟨[], 4⟩
  | event :: tail, lk, rk, li, ri =>
    let l := advance lk event
    let r := advance rk event
    let li' := li + l.1
    let ri' := ri + r.1
    let row : Row V := ⟨pickWinner beta event (left.lookup li') (right.lookup ri'), li', ri'⟩
    let rest := transfer left right beta tail l.2 r.2 li' ri'
    ⟨row :: rest.out, rest.steps + 48⟩

theorem transfer_steps (left right : Table V) (beta : Option ℝ)
    (parent lk rk : List ℝ) (li ri : ℕ) :
    (transfer left right beta parent lk rk li ri).steps ≤ 48 * parent.length + 4 := by
  induction parent generalizing lk rk li ri with
  | nil => simp [transfer]
  | cons event tail ih =>
    have h := ih (advance lk event).2 (advance rk event).2
      (li + (advance lk event).1) (ri + (advance rk event).1)
    simp only [transfer, List.length_cons]
    omega

private theorem transfer_out_aux (left right : Table V) (beta : Option ℝ)
    (parent lk rk : List ℝ) (li ri : ℕ)
    (hParent : parent.Pairwise (· < ·))
    (hLK : lk.Pairwise (· < ·)) (hRK : rk.Pairwise (· < ·))
    (hLIncl : ∀ x ∈ lk, x ∈ parent) (hRIncl : ∀ x ∈ rk, x ∈ parent)
    (hLRanks : ∀ e ∈ parent, li + countLE lk e = rank left.marks e)
    (hRRanks : ∀ e ∈ parent, ri + countLE rk e = rank right.marks e) :
    (transfer left right beta parent lk rk li ri).out = parent.map (rowFor left right beta) := by
  induction parent generalizing lk rk li ri with
  | nil => rfl
  | cons event tail ih =>
    obtain ⟨hHead, hTail⟩ := List.pairwise_cons.mp hParent
    obtain ⟨hLStep, hLSorted, hLMem, hLCount⟩ := advance_spec hLK hHead hLIncl
    obtain ⟨hRStep, hRSorted, hRMem, hRCount⟩ := advance_spec hRK hHead hRIncl
    have hl : li + (advance lk event).1 = rank left.marks event := by
      rw [hLStep]
      exact hLRanks _ (List.mem_cons_self ..)
    have hr : ri + (advance rk event).1 = rank right.marks event := by
      rw [hRStep]
      exact hRRanks _ (List.mem_cons_self ..)
    have hNext := ih (lk := (advance lk event).2) (rk := (advance rk event).2)
      (li := li + (advance lk event).1) (ri := ri + (advance rk event).1)
      hTail hLSorted hRSorted hLMem hRMem
      (fun e he => by rw [Nat.add_assoc, ← hLCount e (hHead e he).le];
                      exact hLRanks e (List.mem_cons_of_mem _ he))
      (fun e he => by rw [Nat.add_assoc, ← hRCount e (hHead e he).le];
                      exact hRRanks e (List.mem_cons_of_mem _ he))
    simp only [transfer, List.map_cons, rowFor]
    rw [hNext, hl, hr]

private theorem countLE_eq_rank (xs : List ℝ) (keys : Finset ℝ) (hND : xs.Nodup)
    (hSet : xs.toFinset = keys) (lam : ℝ) : countLE xs lam = rank keys lam := by
  unfold countLE rank
  rw [← List.toFinset_card_of_nodup (hND.sublist List.filter_sublist),
    ← List.filter_toFinset, hSet]

theorem transfer_out (left right : Table V) (beta : Option ℝ)
    (parent lk rk : List ℝ)
    (hParent : parent.Pairwise (· < ·))
    (hLK : lk.Pairwise (· < ·)) (hRK : rk.Pairwise (· < ·))
    (hParentKeys : parent.toFinset = mergedMarks left right beta)
    (hLKeys : lk.toFinset = left.marks) (hRKeys : rk.toFinset = right.marks) :
    (transfer left right beta parent lk rk 0 0).out = parent.map (rowFor left right beta) := by
  apply transfer_out_aux left right beta parent lk rk 0 0 hParent hLK hRK
  · intro x hx
    apply List.mem_toFinset.mp
    rw [hParentKeys]
    unfold mergedMarks
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
      (Or.inl (hLKeys ▸ List.mem_toFinset.mpr hx))))
  · intro x hx
    apply List.mem_toFinset.mp
    rw [hParentKeys]
    unfold mergedMarks
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
      (Or.inr (hRKeys ▸ List.mem_toFinset.mpr hx))))
  · intro lam _
    simpa only [Nat.zero_add] using countLE_eq_rank lk left.marks (hLK.imp (fun h => h.ne)) hLKeys lam
  · intro lam _
    simpa only [Nat.zero_add] using countLE_eq_rank rk right.marks (hRK.imp (fun h => h.ne)) hRKeys lam

private def zeroRow (left right : Table V) (beta : Option ℝ) : Row V :=
  ⟨pickWinner beta (beta.getD 0 - 1) (left.lookup 0) (right.lookup 0), 0, 0⟩

private theorem zeroRow_correct {left right : Table V} {beta : Option ℝ} {lam : ℝ}
    (h : rank (mergedMarks left right beta) lam = 0) :
    zeroRow left right beta = rowFor left right beta lam := by
  have hl : rank left.marks lam = 0 := by
    apply Nat.eq_zero_of_le_zero
    change (left.marks.filter (· ≤ lam)).card ≤ 0
    rw [← h]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hL, hLam⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (Or.inl
      (Finset.mem_union.mpr (Or.inl hL))), hLam⟩
  have hr : rank right.marks lam = 0 := by
    apply Nat.eq_zero_of_le_zero
    change (right.marks.filter (· ≤ lam)).card ≤ 0
    rw [← h]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hR, hLam⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (Or.inl
      (Finset.mem_union.mpr (Or.inr hR))), hLam⟩
  simp only [zeroRow, rowFor, hl, hr, Row.mk.injEq, and_true]
  cases beta with
  | none =>
    cases left.lookup 0 <;> cases right.lookup 0 <;> simp [pickWinner]
  | some beta =>
    have hBeta : ¬ beta ≤ lam := by
      intro hb
      have hMem : beta ∈ (mergedMarks left right (some beta)).filter (· ≤ lam) :=
        Finset.mem_filter.mpr ⟨by simp [mergedMarks], hb⟩
      have hCard := Finset.card_pos.mpr ⟨_, hMem⟩
      change 0 < rank (mergedMarks left right (some beta)) lam at hCard
      rw [h] at hCard
      exact (lt_irrefl _ hCard)
    have hBefore : ¬ beta ≤ beta - 1 := by linarith
    cases left.lookup 0 <;> cases right.lookup 0 <;> simp [pickWinner, hBeta, hBefore]

private theorem rank_event {parent : List ℝ} (hParent : parent.Pairwise (· < ·))
    {keys : Finset ℝ} (hKeys : parent.toFinset = keys) {i : ℕ} (hi : i < parent.length) :
    rank keys parent[i] = i + 1 := by
  let event := parent[i]
  have hSorted := hParent.imp (fun h => h.le)
  have hND : parent.Nodup := hParent.imp (fun h => h.ne)
  have hCount : countLE parent event = rank keys event := countLE_eq_rank parent keys hND hKeys event
  have hFirst : i < countLE parent event :=
    (RayRank.sorted_getElem_le_iff hSorted event hi).mp le_rfl
  have hLast : countLE parent event ≤ i + 1 := by
    by_contra! he
    have hBound : countLE parent event ≤ parent.length := List.length_filter_le _ _
    have hj := he.trans_le hBound
    have hValue := (RayRank.sorted_getElem_le_iff hSorted event hj).mpr he
    have hOrdered := List.pairwise_iff_getElem.mp hParent i (i + 1) hi hj (by omega)
    exact hOrdered.not_ge hValue
  change rank keys event = i + 1
  omega

private theorem rowAt_toArray {rows : List (Row V)} {i : ℕ} (hi : i < rows.length) :
    rowAt rows.toArray i = rows[i] := by
  have hSize : i < rows.toArray.size := by simpa using hi
  rw [rowAt, ← Array.getElem_eq_getD (h := hSize), List.getElem_toArray]

/-- Compute the rank-zero row and all event rows in their array order.
    The last charge covers forming the final dense array of fixed-size rows. -/
def linearRows (left right : Table V) (beta : Option ℝ) (parent lk rk : List ℝ) :
    Cost.Counted (Array (Row V)) :=
  let eventRows := transfer left right beta parent lk rk 0 0
  ⟨(zeroRow left right beta :: eventRows.out).toArray,
    eventRows.steps + 16 * (parent.length + 1)⟩

theorem linearRows_steps (left right : Table V) (beta : Option ℝ) (parent lk rk : List ℝ) :
    (linearRows left right beta parent lk rk).steps ≤ 64 * parent.length + 20 := by
  have h := transfer_steps left right beta parent lk rk 0 0
  simp only [linearRows]
  omega

theorem linearRows_lookup (left right : Table V) (beta : Option ℝ) (parent lk rk : List ℝ)
    (hParent : parent.Pairwise (· < ·)) (hLK : lk.Pairwise (· < ·)) (hRK : rk.Pairwise (· < ·))
    (hParentKeys : parent.toFinset = mergedMarks left right beta)
    (hLKeys : lk.toFinset = left.marks) (hRKeys : rk.toFinset = right.marks)
    (lam : ℝ) :
    rowAt (linearRows left right beta parent lk rk).out (rank (mergedMarks left right beta) lam) =
      rowFor left right beta lam := by
  have hTransfer := transfer_out left right beta parent lk rk hParent hLK hRK hParentKeys hLKeys hRKeys
  simp only [linearRows, hTransfer]
  cases hRank : rank (mergedMarks left right beta) lam with
  | zero =>
    rw [rowAt_toArray (by simp), List.getElem_cons_zero]
    exact zeroRow_correct hRank
  | succ i =>
    have hBound := rank_le_card (mergedMarks left right beta) lam
    rw [hRank, ← hParentKeys, List.toFinset_card_of_nodup (hParent.imp (fun h => h.ne))] at hBound
    have hi : i < parent.length := by omega
    rw [rowAt_toArray (by simpa using Nat.succ_lt_succ hi)]
    simp only [List.getElem_cons_succ, List.getElem_map]
    exact rowFor_eq_of_rank ((rank_event hParent hParentKeys hi).trans hRank.symm)

end ConvexLean.RayRows
