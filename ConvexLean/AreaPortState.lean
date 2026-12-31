import ConvexLean.AreaPreparedLeaf

/-! A score write changes exactly its addressed sparse port. -/

namespace ConvexLean.AreaRecurrence

open CutSchedule.SparseCutRuns (Port)
open CutSchedule.SparseLiveAssembly (Prepared)
open CutSchedule.SparsePortOffsets (address)

variable {n H : Nat}

theorem setPort_size (prep : Prepared H) (scores : Scores n) (p : Port H) (score : Option (Prefix (Fin n))) :
    (setPort prep scores p score).size = scores.size := by
  unfold setPort
  split <;> simp

theorem getPort_setPort_same (prep : Prepared H) (scores : Scores n) (p : Port H) (score : Option (Prefix (Fin n)))
    {a : Nat} (hAddr : address prep.offsets p = some a) (hSize : a < scores.size) :
    getPort prep (setPort prep scores p score) p = score := by
  simp only [getPort, setPort, hAddr]
  change (scores.setIfInBounds a score).getD a none = score
  have hi : a < (scores.setIfInBounds a score).size := by simpa using hSize
  rw [← Array.getElem_eq_getD (h := hi), Array.getElem_setIfInBounds]
  all_goals simp [hSize]

theorem getPort_setPort_preserve (prep : Prepared H) (scores : Scores n) (p q : Port H)
    (score : Option (Prefix (Fin n)))
    (hDistinct : ∀ a, address prep.offsets p = some a → address prep.offsets q ≠ some a) :
    getPort prep (setPort prep scores p score) q = getPort prep scores q := by
  unfold getPort setPort
  cases hp : address prep.offsets p with
  | none => rfl
  | some pAddr =>
    cases hq : address prep.offsets q with
    | none => rfl
    | some qAddr =>
      change (scores.setIfInBounds pAddr score).getD qAddr none = scores.getD qAddr none
      have hNe : pAddr ≠ qAddr := fun he => hDistinct pAddr hp (he.symm ▸ hq)
      by_cases hSize : qAddr < scores.size
      · have hi : qAddr < (scores.setIfInBounds pAddr score).size := by simpa using hSize
        rw [← Array.getElem_eq_getD (h := hi), Array.getElem_setIfInBounds_ne hSize hNe,
          Array.getElem_eq_getD (h := hSize)]
      · have hi : ¬ qAddr < (scores.setIfInBounds pAddr score).size := by simpa using hSize
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_gt hi),
          Array.getElem?_eq_none (Nat.le_of_not_gt hSize)]

theorem getPort_setPort_distinct (prep : Prepared H) (scores : Scores n) (p q : Port H)
    (score : Option (Prefix (Fin n))) (hpq : p ≠ q)
    (hAddress : ∀ (p q : Port H) (a : Nat), address prep.offsets p = some a → address prep.offsets q = some a → p = q) :
    getPort prep (setPort prep scores p score) q = getPort prep scores q :=
  getPort_setPort_preserve prep scores p q score (fun a hp hq => hpq (hAddress p q a hp hq))

def lastPortUpdate (p : Port H) : List (Port H × Option (Prefix (Fin n))) → Option (Option (Prefix (Fin n)))
  | [] => none
  | update :: updates => (lastPortUpdate p updates).or (if update.1 = p then some update.2 else none)

theorem foldPortUpdates_get (prep : Prepared H) (p : Port H) (scores : Scores n)
    (updates : List (Port H × Option (Prefix (Fin n))))
    (hAddress : ∀ (p q : Port H) a, address prep.offsets p = some a → address prep.offsets q = some a → p = q)
    {a : Nat} (hp : address prep.offsets p = some a) (hSize : a < scores.size) :
    getPort prep (updates.foldl (fun s u => setPort prep s u.1 u.2) scores) p =
      (lastPortUpdate p updates).getD (getPort prep scores p) := by
  induction updates generalizing scores with
  | nil => rfl
  | cons u us ih =>
    have hNext : a < (setPort prep scores u.1 u.2).size := by rwa [setPort_size]
    rw [List.foldl_cons, ih _ hNext]
    cases he : lastPortUpdate p us with
    | some score => simp [lastPortUpdate, he]
    | none =>
      by_cases h : u.1 = p
      · simpa [lastPortUpdate, he, h] using getPort_setPort_same prep scores p u.2 hp hSize
      · simpa [lastPortUpdate, he, h] using getPort_setPort_distinct prep scores u.1 p u.2 h hAddress

theorem lastPortUpdate_none (p : Port H) (updates : List (Port H × Option (Prefix (Fin n))))
    (h : ∀ row ∈ updates, row.1 ≠ p) : lastPortUpdate p updates = none := by
  induction updates with
  | nil => rfl
  | cons u us ih =>
    simp [lastPortUpdate, h u List.mem_cons_self, ih (fun row hr => h row (List.mem_cons_of_mem _ hr))]

theorem lastPortUpdate_unique (p : Port H) (updates : List (Port H × Option (Prefix (Fin n))))
    (score : Option (Prefix (Fin n))) (hScore : (p, score) ∈ updates)
    (hUnique : ∀ row ∈ updates, row.1 = p → row.2 = score) : lastPortUpdate p updates = some score := by
  induction updates with
  | nil => simp at hScore
  | cons u us ih =>
    by_cases h : (p, score) ∈ us
    · have hTail := ih h (fun row hm => hUnique row (List.mem_cons_of_mem _ hm))
      simp [lastPortUpdate, hTail]
    · have hu := (List.mem_cons.mp hScore).resolve_right h
      subst u
      have hAbsent : lastPortUpdate p us = none := by
        apply lastPortUpdate_none
        intro row hr hp
        have he := hUnique row (List.mem_cons_of_mem _ hr) hp
        have he' : row = (p, score) := Prod.ext hp he
        exact h (he' ▸ hr)
      simp [lastPortUpdate, hAbsent]

end ConvexLean.AreaRecurrence
