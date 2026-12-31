import ConvexLean.CutGraphSchedule

/-! A semantic adapter from the scheduled cut to its departure and
    arrival groups. A departure is indexed by its write time at one key;
    an arrival is indexed by the unique interval containing that key. -/
namespace ConvexLean.CutSchedule

open OrderedGraph

def writesThrough (A : Arrays) (key time : ℕ) : Finset ℕ :=
  (Finset.range (time+1)).filter fun i => Operation.write i key true ∈ (program A).out ∨
    Operation.write i key false ∈ (program A).out

def departure (A : Arrays) (key time : ℕ) : WithBot ℕ := (writesThrough A key time).max

def queryContains (time key : ℕ) : Operation → Bool
  | .write .. => false
  | .query y lo hi => decide (time = y ∧ lo ≤ key ∧ key < hi)

def arrival (A : Arrays) (key time : ℕ) : Option Operation := (program A).out.find? (queryContains time key)

theorem departure_le (A : Arrays) (key time : ℕ) : departure A key time ≤ (time : WithBot ℕ) := by
  apply Finset.max_le
  intro i hi
  exact WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hi).1))

theorem departure_equal_no_change {A : Arrays} {key y₁ y₂ : ℕ}
    (he : departure A key y₁ = departure A key y₂) :
    ∀ t, y₁ < t → t ≤ y₂ → Operation.write t key false ∉ (program A).out := by
  intro t ht ht₂ hWrite
  have hDep : (t : WithBot ℕ) ≤ departure A key y₂ := Finset.le_max
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ht₂), Or.inr hWrite⟩)
  rw [← he] at hDep
  exact ht.not_ge (WithBot.coe_le_coe.mp (hDep.trans (departure_le A key y₁)))

theorem departure_equal_same_column {G : OrderedGraph ℕ} {A : Arrays} (hA : Models G A) (hX : G.Capped)
    {key y₁ y₂ : ℕ} (hx : key < A.side) (hy₁ : y₁ < A.side) (hy₂ : y₂ < A.side)
    (he₁ : G.edge key (A.side+y₁)) (he₂ : G.edge key (A.side+y₂))
    (hSame : departure A key y₁ = departure A key y₂) : G.SameColumn key (A.side+y₁) (A.side+y₂) := by
  rcases lt_trichotomy y₁ y₂ with h | rfl | h
  · exact concrete_same_column hA hX hx h hy₂ he₁ he₂ (departure_equal_no_change hSame)
  · intro u hu; rfl
  · intro u hu
    exact (concrete_same_column hA hX hx h hy₁ he₂ he₁ (departure_equal_no_change hSame.symm) u hu).symm

theorem arrival_some {G : OrderedGraph ℕ} {A : Arrays} (hA : Models G A) {x y : ℕ}
    (hx : x < A.side) (hy : y < A.side) (he : G.edge x (A.side+y)) : (arrival A x y).isSome := by
  obtain ⟨last, _, hg, hLe⟩ := last_compiles hA hx hy he
  obtain ⟨lo, hi, hQ, hCover⟩ := (program_query_coverage hy hg).mpr hLe
  exact List.find?_isSome.mpr ⟨.query y lo hi, hQ, by simp [queryContains, hCover.1, hCover.2]⟩

theorem arrival_spec {A : Arrays} {x y : ℕ} {q : Operation} (h : arrival A x y = some q) :
    ∃ lo hi, q = .query y lo hi ∧ q ∈ (program A).out ∧ lo ≤ x ∧ x < hi := by
  obtain hMem := List.mem_of_find?_eq_some h
  have hTest := List.find?_some h
  cases q with
  | write => simp [queryContains] at hTest
  | query t lo hi =>
    simp only [queryContains, decide_eq_true_eq] at hTest
    obtain ⟨rfl, hL, hR⟩ := hTest
    exact ⟨lo,hi,rfl,hMem,hL,hR⟩

theorem arrival_equal_same_row {G : OrderedGraph ℕ} {A : Arrays} (hA : Models G A) (hX : G.Capped)
    {x₁ x₂ y : ℕ} (hx₁ : x₁ < A.side) (hx₂ : x₂ < A.side) (hy : y < A.side)
    (he₁ : G.edge x₁ (A.side+y)) (he₂ : G.edge x₂ (A.side+y))
    (hSame : arrival A x₁ y = arrival A x₂ y) : G.SameRow (A.side+y) x₁ x₂ := by
  obtain ⟨q, hQ₁⟩ := Option.isSome_iff_exists.mp (arrival_some hA hx₁ hy he₁)
  have hQ₂ := hSame.symm.trans hQ₁
  obtain ⟨lo, hi, rfl, hMem, hL₁, hR₁⟩ := arrival_spec hQ₁
  obtain ⟨lo', hi', he, _, hL₂, hR₂⟩ := arrival_spec hQ₂
  cases he
  rcases lt_trichotomy x₁ x₂ with h | rfl | h
  · exact concrete_same_row hA hX h hx₂ hy he₁ he₂ hL₁ hR₂ hMem
  · intro w hw; rfl
  · intro w hw
    exact (concrete_same_row hA hX h hx₁ hy he₂ he₁ hL₂ hR₁ hMem w hw).symm

end ConvexLean.CutSchedule
