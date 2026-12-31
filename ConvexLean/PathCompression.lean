import ConvexLean.PathRepresentation

/-! Contract routes through empty-labeled vertices and recover them uniquely. -/

namespace ConvexLean.PathRepresentation

variable {N A : Type*} {arc : N → N → Prop}

private theorem walk_last_mem {a b : N} {xs : List N} (h : Walk arc a b xs) (hne : xs ≠ []) :
    b ∈ xs := by
  induction h with
  | nil => exact (hne rfl).elim
  | @cons u v w vs _ ht ih =>
    cases vs with
    | nil => cases ht; simp
    | cons z zs => exact List.mem_cons_of_mem _ (ih (by simp))

private theorem empty_of_filter_empty {keep : N → Bool} {a b : N} {xs : List N}
    (h : Walk arc a b xs) (hb : keep b = true) (he : xs.filter keep = []) : xs = [] := by
  by_contra hn
  have hm : b ∈ xs.filter keep := List.mem_filter.mpr ⟨walk_last_mem h hn, hb⟩
  simpa [he] using hm

private theorem split_filter_first {keep : N → Bool} {xs ws : List N} {b : N}
    (h : xs.filter keep = b :: ws) :
    ∃ pre post, xs = pre ++ b :: post ∧ keep b = true ∧
      (∀ x ∈ pre, keep x = false) ∧ post.filter keep = ws := by
  induction xs with
  | nil => simp at h
  | cons a as ih =>
    cases hK : keep a with
    | false =>
      have ht : as.filter keep = b :: ws := by simpa [hK] using h
      obtain ⟨pre, post, he, hb, hp, hs⟩ := ih ht
      refine ⟨a :: pre, post, by simp [he], hb, ?_, hs⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hK
      · exact hp x hx
    | true =>
      have hCons : a :: as.filter keep = b :: ws := by simpa [hK] using h
      obtain ⟨rfl, he⟩ := List.cons.inj hCons
      exact ⟨[], as, rfl, hK, by simp, he⟩

def Hop (keep : N → Bool) (arc : N → N → Prop) (a b : N) : Prop :=
  keep a = true ∧ keep b = true ∧ ∃ mid, (∀ x ∈ mid, keep x = false) ∧ Walk arc a b (mid ++ [b])

private theorem split_walk {a b v : N} {pre post : List N}
    (h : Walk arc a b (pre ++ v :: post)) : Walk arc a v (pre ++ [v]) ∧ Walk arc v b post := by
  have hh : Walk arc a b ((pre ++ [v]) ++ post) := by simpa [List.append_assoc] using h
  obtain ⟨m, hp, ht⟩ := Walk.append_iff.mp hh
  have hm : m = v := by
    obtain ⟨p, _, hlast⟩ := Walk.append_iff.mp hp
    cases hlast with
    | cons _ hn => cases hn; rfl
  subst m
  exact ⟨hp, ht⟩

theorem contract_walk (keep : N → Bool) {a b : N} {xs : List N}
    (ha : keep a = true) (hb : keep b = true) (h : Walk arc a b xs) :
    Walk (Hop keep arc) a b (xs.filter keep) := by
  generalize he : xs.filter keep = ws
  induction ws generalizing a xs with
  | nil =>
    have hEmpty := empty_of_filter_empty h hb he
    subst xs
    cases h
    exact .nil _
  | cons v ws ih =>
    obtain ⟨pre, post, rfl, hv, hp, hpost⟩ := split_filter_first he
    obtain ⟨hFirst, hNext⟩ := split_walk h
    exact .cons ⟨ha, hv, pre, hp, hFirst⟩ (ih hv hNext hpost)

theorem expand_walk (keep : N → Bool) {a b : N} {ws : List N}
    (h : Walk (Hop keep arc) a b ws) : ∃ xs, Walk arc a b xs ∧ xs.filter keep = ws := by
  induction h with
  | nil => exact ⟨[], .nil _, rfl⟩
  | cons hHop _ ih =>
    obtain ⟨_, hv, pre, hp, hFirst⟩ := hHop
    obtain ⟨post, hNext, hpost⟩ := ih
    have hPre : pre.filter keep = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      simp [hp x hx]
    exact ⟨_, hFirst.append hNext, by simp [List.filter_append, hPre, hv, hpost]⟩

def UniqueHops (keep : N → Bool) (arc : N → N → Prop) : Prop :=
  ∀ ⦃a b pre₁ pre₂⦄, keep a = true → keep b = true →
    (∀ x ∈ pre₁, keep x = false) → (∀ x ∈ pre₂, keep x = false) →
    Walk arc a b (pre₁ ++ [b]) → Walk arc a b (pre₂ ++ [b]) → pre₁ = pre₂

theorem expand_walk_unique {keep : N → Bool} (hUnique : UniqueHops keep arc)
    {a b : N} {xs ys : List N} (ha : keep a = true) (hb : keep b = true)
    (hx : Walk arc a b xs) (hy : Walk arc a b ys) (he : xs.filter keep = ys.filter keep) : xs = ys := by
  generalize hw : xs.filter keep = ws
  have he₂ := he.symm.trans hw
  clear he
  induction ws generalizing a xs ys with
  | nil => rw [empty_of_filter_empty hx hb hw, empty_of_filter_empty hy hb he₂]
  | cons v ws ih =>
    obtain ⟨pre₁, post₁, rfl, hv, hp₁, hs₁⟩ := split_filter_first hw
    obtain ⟨pre₂, post₂, rfl, _, hp₂, hs₂⟩ := split_filter_first he₂
    obtain ⟨h₁, h₁tail⟩ := split_walk hx
    obtain ⟨h₂, h₂tail⟩ := split_walk hy
    rw [hUnique ha hv hp₁ hp₂ h₁ h₂, ih hv h₁tail h₂tail hs₁ hs₂]

namespace LabeledDAG

variable (D : LabeledDAG N A)

def contracted (keep : N → Bool) : LabeledDAG N A where
  arc := Hop keep D.arc
  rank := D.rank
  advances := by
    rintro a b ⟨_, _, mid, _, h⟩
    exact h.rank_lt_of_mem D.rank D.advances (by simp)
  label := D.label
  source := D.source
  sink := D.sink
  source_ne_sink := D.source_ne_sink
  source_empty := D.source_empty
  sink_empty := D.sink_empty

theorem read_filter (keep : N → Bool) (hk : ∀ v, D.label v ≠ none → keep v = true)
    (xs : List N) : D.read (xs.filter keep) = D.read xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : D.label x with
    | none => cases hx : keep x <;> simpa [read, h, hx] using ih
    | some a =>
      have hx := hk x (by simp [h])
      simpa [read, h, hx] using congrArg (List.cons a) ih

theorem contracted_spells_iff (keep : N → Bool) (hs : keep D.source = true) (ht : keep D.sink = true)
    (hk : ∀ v, D.label v ≠ none → keep v = true) (w : List A) :
    (D.contracted keep).Spells w ↔ D.Spells w := by
  constructor
  · rintro ⟨ys, hy, hRead⟩
    obtain ⟨xs, hx, hFilter⟩ := expand_walk keep hy
    change D.read ys = w at hRead
    exact ⟨xs, hx, (D.read_filter keep hk xs).symm.trans (hFilter ▸ hRead)⟩
  · rintro ⟨xs, hx, hRead⟩
    exact ⟨xs.filter keep, contract_walk keep hs ht hx, (D.read_filter keep hk xs).trans hRead⟩

theorem unambiguous_of_contracted (keep : N → Bool) (hs : keep D.source = true) (ht : keep D.sink = true)
    (hk : ∀ v, D.label v ≠ none → keep v = true) (hHop : UniqueHops keep D.arc)
    (hContracted : (D.contracted keep).Unambiguous) : D.Unambiguous := by
  intro xs ys hx hy hRead
  apply expand_walk_unique hHop hs ht hx hy
  exact hContracted _ _ (contract_walk keep hs ht hx) (contract_walk keep hs ht hy)
    ((D.read_filter keep hk xs).trans (hRead.trans (D.read_filter keep hk ys).symm))

end LabeledDAG
end ConvexLean.PathRepresentation
