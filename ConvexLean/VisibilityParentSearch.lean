import ConvexLean.VisibilityParentRuns

/-! Locate the end of a contiguous run of equal parents by binary search. -/
namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)

def searchParentRun (same : ℕ → Bool) : ℕ → ℕ → ℕ → Counted ℕ
  | 0, lo, _ => ⟨lo, 4⟩
  | depth + 1, lo, hi =>
    if hi ≤ lo + 1 then ⟨lo, 4⟩ else
      let mid := (lo + hi) / 2
      let rest := if same mid then searchParentRun same depth mid hi else searchParentRun same depth lo mid
      ⟨rest.out, rest.steps + 16⟩

theorem searchParentRun_steps (same : ℕ → Bool) (depth lo hi : ℕ) :
    (searchParentRun same depth lo hi).steps ≤ 16 * depth + 4 := by
  induction depth generalizing lo hi with
  | zero => exact le_rfl
  | succ d ih =>
    by_cases h : hi ≤ lo + 1
    · simp only [searchParentRun, ite_eq_left h]
      omega
    · simp only [searchParentRun, ite_eq_right h]
      by_cases hm : same ((lo + hi) / 2) = true
      · rw [ite_eq_left hm]
        have h := ih ((lo + hi) / 2) hi
        omega
      · rw [ite_eq_right hm]
        have h := ih lo ((lo + hi) / 2)
        omega

/-- The returned matching rank is immediately followed by a failing rank. -/
theorem searchParentRun_verified (same : ℕ → Bool) (depth lo hi : ℕ) (hRange : lo < hi)
    (hWidth : hi - lo ≤ 2 ^ depth) (hLo : same lo = true) (hHi : same hi = false) :
    let out := (searchParentRun same depth lo hi).out
    lo ≤ out ∧ out + 1 ≤ hi ∧ same out = true ∧ same (out + 1) = false := by
  induction depth generalizing lo hi with
  | zero =>
    change hi - lo ≤ 1 at hWidth
    have hNext : lo + 1 = hi := by omega
    exact ⟨le_rfl, hNext.le, hLo, hNext.symm ▸ hHi⟩
  | succ d ih =>
    by_cases hShort : hi ≤ lo + 1
    · have hNext : lo + 1 = hi := by omega
      simp only [searchParentRun, ite_eq_left hShort]
      exact ⟨le_rfl, hNext.le, hLo, hNext.symm ▸ hHi⟩
    · let mid := (lo + hi) / 2
      have hLM : lo < mid := by dsimp only [mid]; omega
      have hMH : mid < hi := by dsimp only [mid]; omega
      have hWidth' : hi - lo ≤ 2 ^ d * 2 := by simpa only [pow_succ] using hWidth
      have hLeft : mid - lo ≤ 2 ^ d := by dsimp only [mid]; omega
      have hRight : hi - mid ≤ 2 ^ d := by dsimp only [mid]; omega
      simp only [searchParentRun, ite_eq_right hShort]
      change let out := (if same mid then searchParentRun same d mid hi else searchParentRun same d lo mid).out
        lo ≤ out ∧ out + 1 ≤ hi ∧ same out = true ∧ same (out + 1) = false
      by_cases hSame : same mid = true
      · rw [ite_eq_left hSame]
        obtain ⟨hBound, hRest⟩ := ih mid hi hMH hRight hSame hHi
        exact ⟨hLM.le.trans hBound, hRest⟩
      · rw [ite_eq_right hSame]
        have hFalse : same mid = false := by cases h : same mid <;> simp_all
        obtain ⟨hBound, hEnd, hTrue, hFail⟩ := ih lo mid hLM hLeft hLo hFalse
        exact ⟨hBound, hEnd.trans hMH.le, hTrue, hFail⟩

end ConvexLean.PolygonVisibility.ParentJournal
