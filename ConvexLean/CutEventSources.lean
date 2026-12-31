import ConvexLean.CutGraphSchedule

/-! The source vertex and local coordinates of each emitted cut event. -/
namespace ConvexLean.CutSchedule

theorem initial_source {A : Arrays} {z : ℕ} {e : Event} (h : initial A z = some e) :
    ∃ y, A.f z = some y ∧ e = ⟨y,z,.initial⟩ := by
  obtain ⟨y,hf,he⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨y,hf,(emit_eq_some.mp he).2.2⟩

theorem c1_source {A : Arrays} {z : ℕ} {e : Event} (h : c1 A z = some e) :
    ∃ y x, A.f z = some y ∧ A.r z = some x ∧ e = ⟨y,x,.change⟩ := by
  obtain ⟨x,hr,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨y,hf,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · exact ⟨y,x,hf,hr,(emit_eq_some.mp h).2.2⟩
  · contradiction

theorem c2_source {A : Arrays} {z : ℕ} {e : Event} (h : c2 A z = some e) :
    ∃ last x, A.g z = some last ∧ A.a z = some x ∧ e = ⟨z+1,x,.change⟩ := by
  obtain ⟨last,hg,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨x,ha,h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨last,x,hg,ha,(emit_eq_some.mp h).2.2⟩

theorem s1_source {A : Arrays} {z : ℕ} {e : Event} (h : s1 A z = some e) :
    ∃ y x, A.l z = some y ∧ A.g z = some x ∧ e = ⟨y,x+1,.split⟩ := by
  obtain ⟨y,hl,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨x,hg,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · exact ⟨y,x,hl,hg,(emit_eq_some.mp h).2.2⟩
  · contradiction

theorem s2_source {A : Arrays} {z : ℕ} {e : Event} (h : s2 A z = some e) :
    ∃ first y, A.f z = some first ∧ A.b z = some y ∧ e = ⟨y,z,.split⟩ := by
  obtain ⟨first,hf,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨y,hb,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · exact ⟨first,y,hf,hb,(emit_eq_some.mp h).2.2⟩
  · contradiction

theorem generated_initial {A : Arrays} {y x : ℕ} (h : Generated A ⟨y,x,.initial⟩) :
    x < A.side ∧ A.f x = some y := by
  obtain ⟨z,hz,h⟩ := h
  rcases h with h | h | h | h | h
  · obtain ⟨t,hf,he⟩ := initial_source h
    cases he
    exact ⟨hz,hf⟩
  · obtain ⟨_,_,_,_,he⟩ := c1_source h
    cases he
  · obtain ⟨_,_,_,_,he⟩ := c2_source h
    cases he
  · obtain ⟨_,_,_,_,he⟩ := s1_source h
    cases he
  · obtain ⟨_,_,_,_,he⟩ := s2_source h
    cases he

theorem generated_change {A : Arrays} {y x : ℕ} (h : Generated A ⟨y,x,.change⟩) :
    (∃ z < A.side, A.f z = some y ∧ A.r z = some x) ∨
      (∃ z < A.side, y = z+1 ∧ A.a z = some x) := by
  obtain ⟨z,hz,h⟩ := h
  rcases h with h | h | h | h | h
  · obtain ⟨_,_,he⟩ := initial_source h
    cases he
  · obtain ⟨_,_,hf,hr,he⟩ := c1_source h
    cases he
    exact Or.inl ⟨z,hz,hf,hr⟩
  · obtain ⟨_,_,_,ha,he⟩ := c2_source h
    cases he
    exact Or.inr ⟨z,hz,rfl,ha⟩
  · obtain ⟨_,_,_,_,he⟩ := s1_source h
    cases he
  · obtain ⟨_,_,_,_,he⟩ := s2_source h
    cases he

theorem generated_split {A : Arrays} {y x : ℕ} (h : Generated A ⟨y,x,.split⟩) :
    (∃ z < A.side, ∃ v, A.l z = some y ∧ A.g z = some v ∧ x = v+1) ∨
      (x < A.side ∧ A.b x = some y) := by
  obtain ⟨z,hz,h⟩ := h
  rcases h with h | h | h | h | h
  · obtain ⟨_,_,he⟩ := initial_source h
    cases he
  · obtain ⟨_,_,_,_,he⟩ := c1_source h
    cases he
  · obtain ⟨_,_,_,_,he⟩ := c2_source h
    cases he
  · obtain ⟨_,v,hl,hg,he⟩ := s1_source h
    cases he
    exact Or.inl ⟨z,hz,v,hl,hg,rfl⟩
  · obtain ⟨_,_,_,hb,he⟩ := s2_source h
    cases he
    exact Or.inr ⟨hz,hb⟩

theorem keys_generated {A : Arrays} {y x : ℕ} (hy : y < A.side) {kind : Kind}
    (h : x ∈ keysOf kind (eventsAt A y)) : Generated A ⟨y,x,kind⟩ := by
  obtain ⟨e,he,hK,hX⟩ := keysOf_mem.mp h
  obtain ⟨hGen,hY⟩ := (eventsAt_mem hy).mp he
  cases e
  simp at hK hX hY
  subst_vars
  exact hGen

private theorem keysOf_append (kind : Kind) (xs ys : List Event) :
    keysOf kind (xs ++ ys) = keysOf kind xs ++ keysOf kind ys := by
  simp [keysOf]

private theorem initial_raw_piece (A : Arrays) (z : ℕ) :
    keysOf .initial ((initial A z).toList ++ (c1 A z).toList ++ (c2 A z).toList ++
      (s1 A z).toList ++ (s2 A z).toList) = if (initial A z).isSome then [z] else [] := by
  have hI : keysOf .initial (initial A z).toList = if (initial A z).isSome then [z] else [] := by
    cases h : initial A z with
    | none => simp [keysOf]
    | some e =>
      obtain ⟨_,_,rfl⟩ := initial_source h
      simp [keysOf]
  have empty (o : Option Event) (hne : ∀ e, o = some e → e.kind ≠ .initial) :
      keysOf .initial o.toList = [] := by
    cases o with
    | none => simp [keysOf]
    | some e => simp [keysOf,hne e rfl]
  have hC := empty (c1 A z) (by
    intro e he
    obtain ⟨_,_,_,_,rfl⟩ := c1_source he
    exact fun h => Kind.noConfusion h)
  have hD := empty (c2 A z) (by
    intro e he
    obtain ⟨_,_,_,_,rfl⟩ := c2_source he
    exact fun h => Kind.noConfusion h)
  have hS := empty (s1 A z) (by
    intro e he
    obtain ⟨_,_,_,_,rfl⟩ := s1_source he
    exact fun h => Kind.noConfusion h)
  have hT := empty (s2 A z) (by
    intro e he
    obtain ⟨_,_,_,_,rfl⟩ := s2_source he
    exact fun h => Kind.noConfusion h)
  simp only [keysOf_append,hI,hC,hD,hS,hT,List.append_nil]

theorem raw_initial_keys (A : Arrays) :
    keysOf .initial (raw A) = (List.range A.side).filter fun z => (initial A z).isSome := by
  unfold raw
  induction (List.range A.side) with
  | nil => rfl
  | cons z zs ih =>
    rw [List.flatMap_cons,keysOf_append,initial_raw_piece,ih]
    cases h : (initial A z).isSome <;> simp [h]

theorem initial_keys_strict {A : Arrays} {y : ℕ} (hy : y < A.side) :
    (keysOf .initial (eventsAt A y)).Pairwise (· < ·) := by
  have hP : (keysOf .initial (byPriority A).out).Perm (keysOf .initial (raw A)) :=
    ((byPriority_perm A).filter _).map _
  have hN : (keysOf .initial (byPriority A).out).Nodup := by
    apply hP.symm.nodup
    rw [raw_initial_keys]
    exact List.nodup_range.filter _
  have hSub : (keysOf .initial (eventsAt A y)).Sublist (keysOf .initial (byPriority A).out) := by
    rw [eventsAt_out A hy]
    unfold keysOf
    exact (List.filter_sublist.filter _).map _
  exact ((keysOf_order hy .initial).and (hSub.nodup hN)).imp fun h =>
    lt_of_le_of_ne (by simpa using h.1) h.2

end ConvexLean.CutSchedule
