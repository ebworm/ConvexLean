import ConvexLean.CutChronology

/-! Every replacement follows the initialization of its key. -/
namespace ConvexLean.CutSchedule

open OrderedGraph

private theorem initial_rule {A : Arrays} {i : ℕ} {e : Event} (h : initial A i = some e) :
    e.kind = .initial ∧ A.f e.key = some e.time := by
  obtain ⟨f,hf,hE⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,rfl⟩ := emit_eq_some.mp hE
  exact ⟨rfl,hf⟩

private theorem c1_rule {A : Arrays} {z : ℕ} {e : Event} (h : c1 A z = some e) :
    e.kind = .change ∧ ∃ f < e.time, A.f e.key = some f := by
  obtain ⟨x,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨f,hF,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i hBefore
    obtain ⟨_,_,rfl⟩ := emit_eq_some.mp h
    exact ⟨rfl,f,hBefore.2,hF⟩
  · contradiction

private theorem c2_rule {A : Arrays} {z : ℕ} {e : Event} (h : c2 A z = some e) :
    e.kind = .change ∧ e.time = z+1 ∧ A.a z = some e.key := by
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨x,hX,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,rfl⟩ := emit_eq_some.mp h
  exact ⟨rfl,rfl,hX⟩

private theorem s1_kind {A : Arrays} {i : ℕ} {e : Event} (h : s1 A i = some e) :
    e.kind = .split := by
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · obtain ⟨_,_,rfl⟩ := emit_eq_some.mp h
    rfl
  · contradiction

private theorem s2_kind {A : Arrays} {i : ℕ} {e : Event} (h : s2 A i = some e) :
    e.kind = .split := by
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · obtain ⟨_,_,rfl⟩ := emit_eq_some.mp h
    rfl
  · contradiction

theorem write_generated {A : Arrays} {y x : ℕ} {first : Bool}
    (h : Operation.write y x first ∈ (program A).out) :
    Generated A ⟨y,x,if first then .initial else .change⟩ := by
  obtain ⟨hy,hr⟩ := (program_mem A).mp h
  cases first
  · obtain ⟨e,hE,hKind,hKey⟩ := keysOf_mem.mp (row_change_iff.mp hr)
    obtain ⟨hGen,hY⟩ := (eventsAt_mem hy).mp hE
    cases e
    simp_all [Operation.position]
  · obtain ⟨e,hE,hKind,hKey⟩ := keysOf_mem.mp (row_initial_iff.mp hr)
    obtain ⟨hGen,hY⟩ := (eventsAt_mem hy).mp hE
    cases e
    simp_all [Operation.position]

theorem write_implies_initialized {G : OrderedGraph ℕ} {base : ℕ} {A : Arrays}
    (hA : Offset.Models G base A) {y x : ℕ} {first : Bool}
    (h : Operation.write y x first ∈ (program A).out) :
    x < A.side ∧ ∃ start ≤ y, A.f x = some start := by
  have hGen := write_generated h
  have hB := raw_bounded (raw_mem.mpr hGen)
  have hx : x < A.side := hB.2
  refine ⟨hx,?_⟩
  obtain ⟨i,hi,hI | hC | hD | hS | hT⟩ := hGen
  · have hn : A.f x = some y := (initial_rule hI).2
    exact ⟨y,le_rfl,hn⟩
  · obtain ⟨_,f,hf,hX⟩ := c1_rule hC
    exact ⟨f,hf.le,hX⟩
  · obtain ⟨_,hTime,hX⟩ := c2_rule hD
    change y = i+1 at hTime
    have hMin := (hA.firstLeft hx hi).mp hX
    have hF := (G.mem_qualifyingLeft.mp (Finset.mem_of_min hMin)).2
    have hFinite : G.firstAcross (Offset.cut base A.side) (base+x) ≠ ⊤ := by
      intro h
      rw [h] at hF
      exact WithTop.not_top_le_coe _ hF
    obtain ⟨z,hZ⟩ := WithTop.ne_top_iff_exists.mp hFinite
    obtain ⟨f,hf,rfl⟩ := Offset.right_coord (G.firstAcross_mem hZ.symm).1
    have hX := (hA.first hx hf).mpr hZ.symm
    rw [← hZ,WithTop.coe_le_coe] at hF
    exact ⟨f,by omega,hX⟩
  · have hn := s1_kind hS
    cases first <;> contradiction
  · have hn := s2_kind hT
    cases first <;> contradiction

end ConvexLean.CutSchedule
