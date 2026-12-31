import ConvexLean.AreaLocationShrink

/-! A linear pass chooses the low-degree independent vertices of a deletion round. -/
namespace ConvexLean.AreaPointLocation

open Cost (Counted)
open scoped BigOperators Classical

variable {n : ℕ}

private def block (mask : Vector Bool n) : List (Fin n) → Vector Bool n
  | [] => mask
  | v :: vs => (block mask vs).set v.val true v.isLt

private theorem block_get (mask : Vector Bool n) (xs : List (Fin n)) (i : Fin n) :
    (block mask xs).get i = true ↔ mask.get i = true ∨ i ∈ xs := by
  induction xs with
  | nil => simp [block]
  | cons p ps ih =>
    by_cases h : p = i
    · subst p
      change ((block mask ps).set i.val true i.isLt)[i.val]'i.isLt = true ↔ _
      rw [Vector.getElem_set_self]
      simp
    · change ((block mask ps).set p.val true p.isLt)[i.val]'i.isLt = true ↔ _
      rw [Vector.getElem_set_ne p.isLt i.isLt (fun he => h (Fin.ext he))]
      change (block mask ps).get i = true ↔ _
      simp [ih, Ne.symm h]

variable (next : Fin n → Array (Fin n)) (eligible : Fin n → Bool)

private def pick (mask : Vector Bool n) : List (Fin n) → Counted (List (Fin n))
  | [] => ⟨[], 4⟩
  | p :: tail =>
    if eligible p && !(mask.get p) then
      let rest := pick (block mask (next p).toList) tail
      ⟨p :: rest.out, rest.steps + 12 * (next p).size + 24⟩
    else
      let rest := pick mask tail
      ⟨rest.out, rest.steps + 12⟩

private theorem pick_sound (mask : Vector Bool n) (all : List (Fin n)) :
    (∀ v ∈ (pick next eligible mask all).out, v ∈ all ∧ eligible v = true ∧ mask.get v = false) ∧
      (pick next eligible mask all).out.Pairwise (fun u v => v ∉ (next u).toList) := by
  induction all generalizing mask with
  | nil => simp [pick]
  | cons p tail ih =>
    by_cases h : (eligible p && !(mask.get p)) = true
    · have ⟨hP, hFree⟩ : eligible p = true ∧ mask.get p = false := by simpa using h
      let updated := block mask (next p).toList
      have ⟨hSound, hPair⟩ := ih updated
      simp only [pick, ite_eq_left h]
      change (∀ v ∈ p :: (pick next eligible updated tail).out, _) ∧
        (p :: (pick next eligible updated tail).out).Pairwise _
      refine ⟨?_, List.pairwise_cons.mpr ⟨?_, hPair⟩⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨List.mem_cons_self, hP, hFree⟩
        · obtain ⟨hIn, hEligible, hNot⟩ := hSound v hv
          refine ⟨List.mem_cons_of_mem _ hIn, hEligible, ?_⟩
          cases he : mask.get v
          · rfl
          · have ht := (block_get mask (next p).toList v).mpr (Or.inl he)
            exact False.elim (Bool.false_ne_true (hNot.symm.trans ht))
      · intro v hv hn
        have ht := (block_get mask (next p).toList v).mpr (Or.inr hn)
        exact Bool.false_ne_true ((hSound v hv).2.2.symm.trans ht)
    · simp only [pick, ite_eq_right h]
      exact ⟨fun v hv => ⟨List.mem_cons_of_mem _ ((ih mask).1 v hv).1, ((ih mask).1 v hv).2⟩,
        (ih mask).2⟩

private theorem pick_cover (mask : Vector Bool n) (all : List (Fin n)) (v : Fin n) (hv : v ∈ all)
    (hEligible : eligible v = true) : mask.get v = true ∨
      ∃ u ∈ (pick next eligible mask all).out, v = u ∨ v ∈ (next u).toList := by
  induction all generalizing mask with
  | nil => simp at hv
  | cons p tail ih =>
    by_cases h : (eligible p && !(mask.get p)) = true
    · simp only [pick, ite_eq_left h]
      rcases List.mem_cons.mp hv with rfl | hv
      · exact Or.inr ⟨v, List.mem_cons_self, Or.inl rfl⟩
      · rcases ih (block mask (next p).toList) hv with hBlocked | ⟨u, hu, hV⟩
        · rcases (block_get mask (next p).toList v).mp hBlocked with he | hn
          · exact Or.inl he
          · exact Or.inr ⟨p, List.mem_cons_self, Or.inr hn⟩
        · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, hV⟩
    · simp only [pick, ite_eq_right h]
      rcases List.mem_cons.mp hv with rfl | hv
      · left
        cases he : mask.get v <;> simp_all
      · exact ih mask hv

private theorem pick_steps (degree : ℕ) (hDegree : ∀ v, eligible v = true → (next v).size ≤ degree)
    (mask : Vector Bool n) (xs : List (Fin n)) :
    (pick next eligible mask xs).steps ≤ xs.length * (12 * degree + 24) + 4 := by
  induction xs generalizing mask with
  | nil => simp [pick]
  | cons p ps ih =>
    by_cases h : (eligible p && !(mask.get p)) = true
    · have ⟨hP, _⟩ : eligible p = true ∧ mask.get p = false := by simpa using h
      have hD := hDegree p hP
      have ht := ih (block mask (next p).toList)
      simp only [pick, ite_eq_left h, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    · have ht := ih mask
      simp only [pick, ite_eq_right h, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

def selectIndependent : Counted (List (Fin n)) :=
  let chosen := pick next eligible (Vector.replicate n false) (List.finRange n)
  ⟨chosen.out, 6 * n + chosen.steps + 4⟩

theorem selectIndependent_verified (degree : ℕ) (hDegree : ∀ v, eligible v = true → (next v).size ≤ degree) :
    let r := selectIndependent next eligible
    (∀ v ∈ r.out, eligible v = true) ∧
      r.out.Pairwise (fun u v => v ∉ (next u).toList) ∧
      (∀ v, eligible v = true → ∃ u ∈ r.out, v = u ∨ v ∈ (next u).toList) ∧
      r.steps ≤ n * (12 * degree + 30) + 8 := by
  have h := pick_sound next eligible (Vector.replicate n false) (List.finRange n)
  refine ⟨fun v hv => (h.1 v hv).2.1, h.2, ?_, ?_⟩
  · intro v hev
    have hf : (Vector.replicate n false).get v = false := by
      change (Vector.replicate n false)[v.val]'v.isLt = false
      rw [Vector.getElem_replicate]
    exact (pick_cover next eligible (Vector.replicate n false) (List.finRange n) v (List.mem_finRange v) hev).resolve_left
      (fun he => Bool.false_ne_true (hf.symm.trans he))
  · have hCost := pick_steps next eligible degree hDegree (Vector.replicate n false) (List.finRange n)
    rw [List.length_finRange] at hCost
    change 6 * n + (pick next eligible (Vector.replicate n false) (List.finRange n)).steps + 4 ≤ _
    rw [Nat.mul_add n _ 30]
    rw [Nat.mul_add n _ 24] at hCost
    omega

private theorem pairwise_neighbors {xs : List (Fin n)}
    (hSym : ∀ u v, u ∈ (next v).toList → v ∈ (next u).toList)
    (h : xs.Pairwise fun u v => v ∉ (next u).toList) {u v : Fin n} (hu : u ∈ xs) (hv : v ∈ xs)
    (hNe : u ≠ v) : v ∉ (next u).toList := by
  induction xs with
  | nil => simp at hu
  | cons a tail ih =>
    obtain ⟨hHead, hTail⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hu with huHead | huTail
    · subst u
      rcases List.mem_cons.mp hv with hvHead | hvTail
      · exact (hNe hvHead.symm).elim
      · exact hHead _ hvTail
    · rcases List.mem_cons.mp hv with hvHead | hvTail
      · subst v
        exact fun hBad => hHead _ huTail (hSym _ _ hBad)
      · exact ih hTail huTail hvTail

theorem selectIndependent_cover (degree : ℕ) (hDegree : ∀ v, eligible v = true → (next v).size ≤ degree)
    (hSym : ∀ u v, u ∈ (next v).toList → v ∈ (next u).toList) :
    let selected := (selectIndependent next eligible).out.toFinset
    let eligibleSet := (Finset.univ : Finset (Fin n)).filter fun v => eligible v
    selected ⊆ eligibleSet ∧ Independent (fun v => (next v).toList.toFinset) selected ∧
      eligibleSet.card ≤ (degree + 1) * selected.card := by
  intro selected eligibleSet
  obtain ⟨hEligible, hPair, hCover, _⟩ := selectIndependent_verified next eligible degree hDegree
  have hSub : selected ⊆ eligibleSet := fun v hv => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hEligible v (List.mem_toFinset.mp hv)⟩
  refine ⟨hSub, ?_, ?_⟩
  · intro u hu v hv hNe
    exact fun hV => pairwise_neighbors next hSym hPair (List.mem_toFinset.mp hu) (List.mem_toFinset.mp hv) hNe
      (List.mem_toFinset.mp hV)
  · let exposed := selected.biUnion fun u => insert u (next u).toList.toFinset
    have hAll : eligibleSet ⊆ exposed := by
      intro v hv
      obtain ⟨u, hu, he⟩ := hCover v (Finset.mem_filter.mp hv).2
      exact Finset.mem_biUnion.mpr ⟨u, List.mem_toFinset.mpr hu,
        Finset.mem_insert.mpr (he.imp id List.mem_toFinset.mpr)⟩
    apply (Finset.card_le_card hAll).trans
    unfold exposed
    rw [Nat.mul_comm]
    apply Finset.card_biUnion_le_card_mul
    intro u hu
    have hCard : (next u).toList.toFinset.card ≤ (next u).size := by
      simpa using List.toFinset_card_le (l := (next u).toList)
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (hCard.trans (hDegree u (Finset.mem_filter.mp (hSub hu)).2)))

def selectLowDegree (active : Fin n → Bool) : Counted (List (Fin n)) :=
  selectIndependent next (fun v => active v && decide ((next v).size ≤ 15))

theorem selectLowDegree_verified (active : Fin n → Bool)
    (hSym : ∀ u v, u ∈ (next v).toList → v ∈ (next u).toList)
    (hMean : (∑ v ∈ Finset.univ.filter (fun v => active v), (next v).size) ≤
      7 * (Finset.univ.filter (fun v => active v)).card) :
    let r := selectLowDegree next active
    let current := Finset.univ.filter fun v => active v
    let removed := r.out.toFinset
    removed ⊆ current ∧ Independent (fun v => (next v).toList.toFinset) removed ∧
      32 * (current \ removed).card ≤ 31 * current.card ∧ r.steps ≤ 210 * n + 8 := by
  intro r current removed
  let low := current.filter fun v => (next v).size ≤ 15
  let high := current.filter fun v => ¬ (next v).size ≤ 15
  let take := fun v => active v && decide ((next v).size ≤ 15)
  have hD (v : Fin n) (h : take v = true) : (next v).size ≤ 15 := by
    have hh : active v = true ∧ (next v).size ≤ 15 := by simpa [take] using h
    exact hh.2
  obtain ⟨hSub, hInd, hCount⟩ := selectIndependent_cover next take 15 hD hSym
  have hLow : Finset.univ.filter (fun v => take v) = low := by
    ext v
    simp [take, low, current, and_comm]
  change removed ⊆ _ at hSub
  rw [hLow] at hSub hCount
  have hRemoved : removed ⊆ current := hSub.trans (Finset.filter_subset _ _)
  have hPartition : low.card + high.card = current.card := Finset.card_filter_add_card_filter_not _
  have hHigh : 16 * high.card ≤ 7 * current.card := by
    calc
      _ = ∑ _ ∈ high, 16 := by simp [Nat.mul_comm]
      _ ≤ ∑ v ∈ high, (next v).size := Finset.sum_le_sum fun v hv =>
        Nat.succ_le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hv).2)
      _ ≤ ∑ v ∈ current, (next v).size :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      _ ≤ _ := hMean
  have hSplit := Finset.card_sdiff_add_card_eq_card hRemoved
  refine ⟨hRemoved, hInd, ?_, ?_⟩
  · change low.card ≤ 16 * removed.card at hCount
    omega
  · change (selectIndependent next take).steps ≤ 210 * n + 8
    rw [Nat.mul_comm 210 n]
    exact (selectIndependent_verified next take 15 hD).2.2.2

end ConvexLean.AreaPointLocation
