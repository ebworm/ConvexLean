import ConvexLean.LocalPacking

/-! Cardinal bounds for the set of global slope-gap marks. -/

namespace ConvexLean.CrossingBound

theorem gapValues_card_le (S : Finset ℝ) : (gapValues S).card ≤ S.card := by
  classical
  let gaps := (S ×ˢ S).filter (fun ab => ab.1 < ab.2 ∧ ∀ c ∈ S, ¬ (ab.1 < c ∧ c < ab.2))
  have hGaps {a b : ℝ} : (a, b) ∈ gaps ↔ a ∈ S ∧ b ∈ S ∧ a < b ∧ ∀ c ∈ S, ¬ (a < c ∧ c < b) := by
    simp [gaps, and_assoc]
  have hMap (e : ℝ × ℝ) (he : e ∈ gaps) : e.1 ∈ S := (hGaps.mp he).1
  have hInj : Set.InjOn Prod.fst (gaps : Set (ℝ × ℝ)) := by
    intro e he f hf h
    obtain ⟨a, b⟩ := e
    obtain ⟨a', b'⟩ := f
    change a = a' at h
    subst a'
    obtain ⟨_, hb, hab, hEmpty⟩ := hGaps.mp he
    obtain ⟨_, hb', hab', hEmpty'⟩ := hGaps.mp hf
    refine Prod.ext (show a = a from rfl) ?_
    rcases lt_trichotomy b b' with h | h | h
    · exact (hEmpty' b hb ⟨hab, h⟩).elim
    · exact h
    · exact (hEmpty b' hb' ⟨hab', h⟩).elim
  have hG : gaps.card ≤ S.card := Finset.card_le_card_of_injOn Prod.fst hMap hInj
  exact (Finset.card_image_le (s := gaps)).trans hG

theorem pairSlopes_card_le {n : ℕ} (P : Input n) : (pairSlopes P).card ≤ n ^ 2 := by
  classical
  unfold pairSlopes
  calc
    _ ≤ ((Finset.univ : Finset (Edge n)).filter fun e => e.1 ≠ e.2).card := Finset.card_image_le
    _ ≤ (Finset.univ : Finset (Edge n)).card := Finset.card_filter_le _ _
    _ = _ := by simp [Edge, pow_two]

theorem finiteMarks_length_le {n : ℕ} (P : Input n) : (finiteMarks P).length ≤ n ^ 3 := by
  classical
  unfold finiteMarks
  simp only [Finset.length_toList, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  calc
    _ ≤ n * (pairSlopes P).card := Nat.mul_le_mul_left _ (gapValues_card_le _)
    _ ≤ n * n ^ 2 := Nat.mul_le_mul_left _ (pairSlopes_card_le P)
    _ = _ := by simp [pow_succ, Nat.mul_comm]

end ConvexLean.CrossingBound

namespace ConvexLean.StartWindows

theorem globalMarks_length_le {n : ℕ} (P : Input n) : (globalMarks P).length ≤ n ^ 3 := by
  simpa [globalMarks] using CrossingBound.finiteMarks_length_le P

theorem mark_list_length_le {n : ℕ} (P : Input n) (marks : List (Mark n)) (hN : marks.Nodup)
    (hG : ∀ m ∈ marks, m ∈ globalMarks P) : marks.length ≤ n ^ 3 := by
  classical
  have hSub : marks.toFinset ⊆ (globalMarks P).toFinset := by
    intro m hm
    exact List.mem_toFinset.mpr (hG m (List.mem_toFinset.mp hm))
  have h := (Finset.card_le_card hSub).trans (List.toFinset_card_le (l := globalMarks P))
  rw [List.toFinset_card_of_nodup hN] at h
  exact h.trans (globalMarks_length_le P)

end ConvexLean.StartWindows
