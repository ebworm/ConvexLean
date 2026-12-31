import ConvexLean.AreaUpperMergeReplay

/-! Expand each chronological merge job into its addressed child-cap
requests. A seam job contributes at most four requests. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)

def UpperMergeJob.owners {n : Nat} : UpperMergeJob n → List (Fin n)
  | .childCap i => [i]
  | .seamChange a b c d => [a, b, c, d]

theorem UpperMergeJob.mem_owners {n : Nat} (job : UpperMergeJob n) (i : Fin n) : i ∈ job.owners ↔ job.mentions i := by
  cases job <;> simp [UpperMergeJob.owners, UpperMergeJob.mentions]

theorem UpperMergeJob.length_owners {n : Nat} (job : UpperMergeJob n) : job.owners.length ≤ 4 := by
  cases job <;> simp [UpperMergeJob.owners]

abbrev UpperCapRequest (n : Nat) := ℝ × Fin n

def expandUpperCapRequests {n : Nat} : List (UpperMergeMarker n) → Counted (List (UpperCapRequest n))
  | [] => ⟨[], 4⟩
  | marker :: tail =>
    let rest := expandUpperCapRequests tail
    ⟨marker.job.owners.map (fun i => (marker.ordinate, i)) ++ rest.out, rest.steps + 32⟩

theorem expandUpperCapRequests_verified {n : Nat} (tape : List (UpperMergeMarker n))
    (hSorted : tape.Pairwise (fun a b => a.ordinate ≤ b.ordinate)) :
    let result := expandUpperCapRequests tape
    result.out.Pairwise (fun a b => a.1 ≤ b.1) ∧
      (∀ r, r ∈ result.out ↔ ∃ m ∈ tape, m.ordinate = r.1 ∧ m.job.mentions r.2) ∧
      result.out.length ≤ 4 * tape.length ∧ result.steps = 32 * tape.length + 4 := by
  induction tape with
  | nil => simp [expandUpperCapRequests]
  | cons marker tail ih =>
    obtain ⟨hHead, hTail⟩ := List.pairwise_cons.mp hSorted
    obtain ⟨hOrder, hMem, hLen, hCost⟩ := ih hTail
    have hCurrent (r : UpperCapRequest n) : r ∈ marker.job.owners.map (fun i => (marker.ordinate, i)) ↔
        marker.ordinate = r.1 ∧ marker.job.mentions r.2 := by
      constructor
      · intro h
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
        exact ⟨rfl, (marker.job.mem_owners i).mp hi⟩
      · intro ⟨hTime, hOwner⟩
        exact List.mem_map.mpr ⟨r.2, (marker.job.mem_owners r.2).mpr hOwner, Prod.ext hTime rfl⟩
    simp only [expandUpperCapRequests]
    refine ⟨List.pairwise_append.mpr ⟨?_, hOrder, ?_⟩, ?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      exact List.pairwise_of_forall_mem_list (fun _ _ _ _ => le_rfl)
    · intro a ha b hb
      obtain ⟨m, hm, he, _⟩ := (hMem b).mp hb
      exact ((hCurrent a).mp ha).1.symm.trans_le ((hHead m hm).trans_eq he)
    · intro r
      rw [List.mem_append, hCurrent r, hMem r]
      constructor
      · rintro (⟨hTime, hOwner⟩ | ⟨m, hm, hTime, hOwner⟩)
        · exact ⟨marker, List.mem_cons_self, hTime, hOwner⟩
        · exact ⟨m, List.mem_cons_of_mem _ hm, hTime, hOwner⟩
      · rintro ⟨m, hm, hTime, hOwner⟩
        rcases List.mem_cons.mp hm with rfl | hm
        · exact Or.inl ⟨hTime, hOwner⟩
        · exact Or.inr ⟨m, hm, hTime, hOwner⟩
    · simp only [List.length_append, List.length_map, List.length_cons]
      have hOwners := marker.job.length_owners
      omega
    · simp only [List.length_cons, hCost]
      omega

end ConvexLean.AreaEnvelope
