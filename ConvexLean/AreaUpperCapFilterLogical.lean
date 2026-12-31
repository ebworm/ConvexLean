import ConvexLean.AreaUpperCapFilter

/-! Chronological per-owner deduplication keeps precisely the eligible
requests and produces each owner/ordinate pair once. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped Classical

theorem logicalUpperCapFilter_verified {n : Nat} (eligible : UpperCapRequest n → Bool) (requests : List (UpperCapRequest n))
    (last : Fin n → Option ℝ) (hSorted : requests.Pairwise (fun a b => a.1 ≤ b.1))
    (hLast : ∀ i t, last i = some t → ∀ r ∈ requests, t ≤ r.1) :
    let output := logicalUpperCapFilter eligible requests last
    output.Sublist requests ∧ output.Nodup ∧
      ∀ r, r ∈ output ↔ r ∈ requests ∧ eligible r = true ∧ last r.2 ≠ some r.1 := by
  induction requests generalizing last with
  | nil => simp [logicalUpperCapFilter]
  | cons head tail ih =>
    obtain ⟨hHead, hTail⟩ := List.pairwise_cons.mp hSorted
    by_cases hKeep : (eligible head && decide (last head.2 ≠ some head.1)) = true
    · let newLast (i : Fin n) := if i = head.2 then some head.1 else last i
      have hPast (i : Fin n) (t : ℝ) (ht : newLast i = some t) (r : UpperCapRequest n) (hr : r ∈ tail) : t ≤ r.1 := by
        by_cases hi : i = head.2
        · have he : head.1 = t := Option.some.inj (by simpa [newLast, hi] using ht)
          exact he ▸ hHead r hr
        · exact hLast i t (by simpa [newLast, hi] using ht) r (List.mem_cons_of_mem _ hr)
      obtain ⟨hSub, hNo, hMem⟩ := ih newLast hTail hPast
      obtain ⟨hElig, hFresh⟩ := by simpa only [Bool.and_eq_true, decide_eq_true_eq] using hKeep
      simp only [logicalUpperCapFilter, ite_eq_left hKeep]
      change (head :: logicalUpperCapFilter eligible tail newLast).Sublist (head :: tail) ∧ _
      refine ⟨hSub.cons_cons head, List.nodup_cons.mpr ⟨?_, hNo⟩, ?_⟩
      · intro hm
        exact ((hMem head).mp hm).2.2 (by simp [newLast])
      · intro r
        constructor
        · intro hr
          rcases List.mem_cons.mp hr with rfl | hr
          · exact ⟨List.mem_cons_self, hElig, hFresh⟩
          · obtain ⟨hIn, hEligible, hNew⟩ := (hMem r).mp hr
            have hOld : last r.2 ≠ some r.1 := by
              intro he
              by_cases hi : r.2 = head.2
              · have hR : r.1 = head.1 := le_antisymm (hLast r.2 r.1 he head List.mem_cons_self) (hHead r hIn)
                exact hNew (by simp [newLast, hi, hR])
              · exact hNew (by simpa only [newLast, ite_eq_right hi] using he)
            exact ⟨List.mem_cons_of_mem _ hIn, hEligible, hOld⟩
        · rintro ⟨hMemReq, hEligible, hOld⟩
          by_cases he : r = head
          · exact List.mem_cons.mpr (Or.inl he)
          have hIn := (List.mem_cons.mp hMemReq).resolve_left he
          have hNew : newLast r.2 ≠ some r.1 := by
            by_cases hi : r.2 = head.2
            · intro hEq
              have hSame : head.1 = r.1 := Option.some.inj (by simpa only [newLast, ite_eq_left hi] using hEq)
              exact he (Prod.ext hSame.symm hi)
            · simpa only [newLast, ite_eq_right hi] using hOld
          exact List.mem_cons_of_mem _ ((hMem r).mpr ⟨hIn, hEligible, hNew⟩)
    · obtain ⟨hSub, hNo, hMem⟩ := ih last hTail (fun i t ht r hr => hLast i t ht r (List.mem_cons_of_mem _ hr))
      simp only [logicalUpperCapFilter, ite_eq_right hKeep]
      refine ⟨hSub.cons head, hNo, fun r => ?_⟩
      rw [hMem r]
      constructor
      · rintro ⟨hIn, hEligible, hFresh⟩
        exact ⟨List.mem_cons_of_mem _ hIn, hEligible, hFresh⟩
      · rintro ⟨hIn, hEligible, hFresh⟩
        rcases List.mem_cons.mp hIn with rfl | hIn
        · exact (hKeep (by simp [hEligible, hFresh])).elim
        · exact ⟨hIn, hEligible, hFresh⟩

theorem runUpperCapFilter_verified {n : Nat} (hints : Array UpperCapHints) (rows : Array (BoundaryCursorData (Fin n)))
    (hRows : rows.size = n) (requests : List (UpperCapRequest n))
    (hSorted : requests.Pairwise (fun a b => a.1 ≤ b.1)) :
    let selected := (runUpperCapFilter hints requests ⟨rows, Array.replicate n none⟩).out.2
    selected.Sublist requests ∧ selected.Nodup ∧
      (∀ r, r ∈ selected ↔ r ∈ requests ∧ upperCapFilterMatch hints (boundaryCursorAt rows r.1 r.2) r = true) := by
  let state : UpperCapFilterState n := ⟨rows, Array.replicate n none⟩
  let eligible (r : UpperCapRequest n) := upperCapFilterMatch hints (boundaryCursorAt rows r.1 r.2) r
  have hLast : state.last.size = n := by simp [state]
  have hLogical := runUpperCapFilter_logical hints rows requests state hRows hLast hSorted (fun _ _ => rfl)
  have hLookup (i : Fin n) : state.last.getD i.val none = none := by
    have hi : i.val < state.last.size := i.isLt.trans_eq hLast.symm
    rw [← Array.getElem_eq_getD (h := hi)]
    simp [state]
  have hSpec := logicalUpperCapFilter_verified eligible requests (fun _ => none) hSorted
    (fun i t ht => by cases ht)
  dsimp only
  change (runUpperCapFilter hints requests state).out.2.Sublist requests ∧ _
  rw [hLogical]
  simpa [hLookup, eligible] using hSpec

end ConvexLean.AreaEnvelope
