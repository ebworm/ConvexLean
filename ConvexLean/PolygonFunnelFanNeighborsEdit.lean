import ConvexLean.PolygonFunnelSideAgendaBuild

/-! Inserting or deleting one visible ray changes successor lookups
only for that ray and its predecessor. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

noncomputable section

variable {n : ℕ}

theorem visibleSuccessor_append (u : Fin n) (left right : List (Fin n)) :
    visibleSuccessor u (left ++ right) =
      if u ∈ left then (visibleSuccessor u left).or right.head? else visibleSuccessor u right := by
  induction left with
  | nil => simp [visibleSuccessor]
  | cons v tail ih =>
    by_cases hU : u = v
    · simp [visibleSuccessor,hU,List.head?_append]
    · simpa [visibleSuccessor,hU] using ih

private theorem visibleSuccessor_none_iff_last {u : Fin n} {xs : List (Fin n)} (h : xs.Nodup) (hu : u ∈ xs) :
    visibleSuccessor u xs = none ↔ xs.getLast? = some u := by
  constructor
  · intro hNone
    obtain ⟨before,after,hSplit⟩ := List.append_of_mem hu
    have hNo : u ∉ before := by
      rw [hSplit] at h
      intro he
      exact (List.nodup_append.mp h).2.2 u he u List.mem_cons_self rfl
    rw [hSplit,visibleSuccessor_append,ite_eq_right hNo,visibleSuccessor,ite_eq_left rfl] at hNone
    have hAfter : after = [] := List.head?_eq_none_iff.mp hNone
    rw [hSplit,hAfter]
    simp
  · intro hLast
    obtain ⟨before,hSplit⟩ := List.getLast?_eq_some_iff.mp hLast
    have hNo : u ∉ before := by
      rw [hSplit] at h
      intro he
      exact (List.nodup_append.mp h).2.2 u he u (by simp) rfl
    rw [hSplit,visibleSuccessor_append,ite_eq_right hNo,visibleSuccessor,ite_eq_left rfl]
    rfl

theorem visibleSuccessor_after_insert {before after : List (Fin n)} {v : Fin n}
    (hBefore : before.Nodup) (hFresh : v ∉ before) (u : Fin n) :
    visibleSuccessor u (before ++ v :: after) =
      if u = v then after.head? else if before.getLast? = some u then some v
      else visibleSuccessor u (before ++ after) := by
  rw [visibleSuccessor_append,visibleSuccessor_append]
  by_cases he : u = v
  · subst u
    simp [hFresh,visibleSuccessor]
  · by_cases hu : u ∈ before
    · by_cases hLast : before.getLast? = some u
      · have hNone := (visibleSuccessor_none_iff_last hBefore hu).mpr hLast
        simp [he,hu,hLast,hNone]
      · have hSome : visibleSuccessor u before ≠ none := fun h => hLast ((visibleSuccessor_none_iff_last hBefore hu).mp h)
        cases hNext : visibleSuccessor u before with
        | none => exact (hSome hNext).elim
        | some w => simp [he,hu,hLast,hNext]
    · have hLast : before.getLast? ≠ some u := fun h => hu (List.mem_of_getLast? h)
      simp [he,hu,hLast,visibleSuccessor]

theorem visibleSuccessor_after_erase {before after : List (Fin n)} {v u : Fin n}
    (hBefore : before.Nodup) (hFresh : v ∉ before) (hNe : u ≠ v) :
    visibleSuccessor u (before ++ after) =
      if before.getLast? = some u then after.head? else visibleSuccessor u (before ++ v :: after) := by
  by_cases hLast : before.getLast? = some u
  · have hu := List.mem_of_getLast? hLast
    have hNone := (visibleSuccessor_none_iff_last hBefore hu).mpr hLast
    simp [visibleSuccessor_append,hu,hLast,hNone]
  · simp [hLast,visibleSuccessor_after_insert hBefore hFresh,hNe]

end

end ConvexLean.PolygonVisibility.ParentJournal
