import ConvexLean.StartSelection

/-! A replacement selector that preserves each list of marks preserves all
    passes. Its step factor scales the complete selector iteration. -/
namespace ConvexLean.StartWindows

open Cost (Counted)

variable {n : ℕ}

private theorem times_self (k a : ℕ) (hk : 1 ≤ k) : a ≤ k * a := by
  simpa only [Nat.one_mul] using Nat.mul_le_mul_right a hk

theorem runGroups_ref (P : Input n) (alt ref : WindowSelector n) (k : ℕ) (hk : 1 ≤ k)
    (hSelect : ∀ w t pool, (alt w t pool).out = (ref w t pool).out ∧ (alt w t pool).steps ≤ k * (ref w t pool).steps)
    (width t : ℕ) (hWidth : 0 < width) (groups : List (List (Mark n))) :
    (runGroups P alt width t hWidth groups).out = (runGroups P ref width t hWidth groups).out ∧
      (runGroups P alt width t hWidth groups).steps ≤ k * (runGroups P ref width t hWidth groups).steps := by
  induction groups with
  | nil => exact ⟨rfl, times_self k 4 hk⟩
  | cons g gs ih =>
    have ⟨hOut, hSteps⟩ := hSelect width t (roundPool P width t hWidth g).out
    constructor
    · simp only [runGroups, hOut, ih.1]
    · rw [runGroups_exact_steps, runGroups_exact_steps, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
      rw [runGroups_exact_steps, runGroups_exact_steps] at ih
      simp only [hOut, Nat.mul_add] at ih ⊢
      have hPool := times_self k (roundPool P width t hWidth g).steps hk
      have hList := times_self k (12 * (ref width t (roundPool P width t hWidth g).out).out.length) hk
      have hFixed := times_self k 16 hk
      omega

theorem startPass_ref (P : Input n) (alt ref : WindowSelector n) (k : ℕ) (hk : 1 ≤ k)
    (hSelect : ∀ w t pool, (alt w t pool).out = (ref w t pool).out ∧ (alt w t pool).steps ≤ k * (ref w t pool).steps)
    (width t : ℕ) (hWidth : 0 < width) (marks : List (Mark n)) :
    (startPass P alt width t hWidth marks).out = (startPass P ref width t hWidth marks).out ∧
      (startPass P alt width t hWidth marks).steps ≤ k * (startPass P ref width t hWidth marks).steps := by
  let groups := blockGroups width marks
  let old := runGroups P ref width t hWidth groups.out
  let new := runGroups P alt width t hWidth groups.out
  have h := runGroups_ref P alt ref k hk hSelect width t hWidth groups.out
  have hOut : new.out = old.out := h.1
  have hSteps : new.steps ≤ k * old.steps := h.2
  change (uniqueMarks new.out).out = (uniqueMarks old.out).out ∧
      groups.steps + new.steps + (uniqueMarks new.out).steps + 8 ≤
        k * (groups.steps + old.steps + (uniqueMarks old.out).steps + 8)
  rw [hOut]
  simp only [true_and, Nat.mul_add]
  have hg := times_self k groups.steps hk
  have hu := times_self k (uniqueMarks old.out).steps hk
  have hf := times_self k 8 hk
  omega

theorem iteratePasses_ref (P : Input n) (alt ref : WindowSelector n) (k : ℕ) (hk : 1 ≤ k)
    (hSelect : ∀ w t pool, (alt w t pool).out = (ref w t pool).out ∧ (alt w t pool).steps ≤ k * (ref w t pool).steps)
    (load : ℕ) (hLoad : 0 < load) (marks : List (Mark n)) (last : ℕ) :
    (iteratePasses P alt load hLoad marks last).out = (iteratePasses P ref load hLoad marks last).out ∧
      (iteratePasses P alt load hLoad marks last).steps ≤ k * (iteratePasses P ref load hLoad marks last).steps := by
  induction last with
  | zero => exact startPass_ref P alt ref k hk hSelect _ _ _ _
  | succ last ih =>
    let old := iteratePasses P ref load hLoad marks last
    let new := iteratePasses P alt load hLoad marks last
    let w := scaleWidth load (last + 1)
    let t := scale (last + 1)
    let stepAlt := startPass P alt w t (scaleWidth_pos hLoad _) old.out
    let stepRef := startPass P ref w t (scaleWidth_pos hLoad _) old.out
    have h := startPass_ref P alt ref k hk hSelect w t (scaleWidth_pos hLoad _) old.out
    have hOut : stepAlt.out = stepRef.out := h.1
    have hSteps : stepAlt.steps ≤ k * stepRef.steps := h.2
    have hPrev : new.out = old.out := ih.1
    have hPrevSteps : new.steps ≤ k * old.steps := ih.2
    change (startPass P alt w t (scaleWidth_pos hLoad _) new.out).out = stepRef.out ∧
        new.steps + (startPass P alt w t (scaleWidth_pos hLoad _) new.out).steps + 12 ≤
          k * (old.steps + stepRef.steps + 12)
    rw [hPrev]
    change stepAlt.out = stepRef.out ∧ new.steps + stepAlt.steps + 12 ≤ k * (old.steps + stepRef.steps + 12)
    refine ⟨hOut, ?_⟩
    simp only [Nat.mul_add]
    have hFixed := times_self k 12 hk
    omega

end ConvexLean.StartWindows
