import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log

/-! Decreasing coverage thresholds for a list of marks. Chain occurrences have
individual identifiers, so equal chains retain their multiplicities. -/

namespace ConvexLean.HittingPasses

variable {A Mark : Type*} [DecidableEq A]

def covered (hits : Mark → Finset A) (alive : Finset A) (mark : Mark) : Finset A :=
  alive ∩ hits mark

structure Result (A Mark : Type*) where
  alive : Finset A
  selected : List Mark

def pass (hits : Mark → Finset A) (r : ℕ) : Finset A → List Mark → Result A Mark
  | alive, [] => ⟨alive, []⟩
  | alive, mark :: rest =>
    let here := covered hits alive mark
    if r ≤ here.card then
      let after := pass hits r (alive \ here) rest
      ⟨after.alive, mark :: after.selected⟩
    else pass hits r alive rest

structure PassSpec (hits : Mark → Finset A) (r : ℕ) (before : Finset A)
    (marks : List Mark) (out : Result A Mark) : Prop where
  keeps : out.alive ⊆ before
  allowed : ∀ mark ∈ out.selected, mark ∈ marks
  shallow : ∀ mark ∈ marks, (covered hits out.alive mark).card < r
  coverage : ∀ a ∈ before, a ∈ out.alive ∨ ∃ mark ∈ out.selected, a ∈ hits mark
  deletes : r * out.selected.length + out.alive.card ≤ before.card

theorem pass_spec (hits : Mark → Finset A) {r : ℕ} (hr : 0 < r) (before : Finset A) (marks : List Mark) :
    PassSpec hits r before marks (pass hits r before marks) := by
  induction marks generalizing before with
  | nil =>
    refine ⟨Finset.Subset.refl _, by simp [pass], by simp, ?_, by simp [pass]⟩
    exact fun a ha => Or.inl ha
  | cons mark rest ih =>
    let here := covered hits before mark
    by_cases hSelect : r ≤ here.card
    · have hx := ih (before \ here)
      have hsub : here ⊆ before := Finset.inter_subset_left
      have hZero : covered hits (pass hits r (before \ here) rest).alive mark = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro a ha
        obtain ⟨halive, hmark⟩ := Finset.mem_inter.mp ha
        obtain ⟨haBefore, haHere⟩ := Finset.mem_sdiff.mp (hx.keeps halive)
        exact haHere (Finset.mem_inter.mpr ⟨haBefore, hmark⟩)
      have hCard := Finset.card_sdiff_add_card_eq_card hsub
      change PassSpec hits r before (mark :: rest)
        (if r ≤ here.card then _ else _)
      rw [if_pos hSelect]
      refine ⟨hx.keeps.trans Finset.sdiff_subset, ?_, ?_, ?_, ?_⟩
      · intro m hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hx.allowed m hm)
      · intro m hm
        rcases List.mem_cons.mp hm with rfl | hm
        · change (covered hits (pass hits r (before \ here) rest).alive m).card < r
          rw [hZero, Finset.card_empty]
          exact hr
        · exact hx.shallow m hm
      · intro a ha
        by_cases hHere : a ∈ here
        · exact Or.inr ⟨mark, List.mem_cons_self, (Finset.mem_inter.mp hHere).2⟩
        · rcases hx.coverage a (Finset.mem_sdiff.mpr ⟨ha, hHere⟩) with halive | ⟨m, hm, hHit⟩
          · exact Or.inl halive
          · exact Or.inr ⟨m, List.mem_cons_of_mem _ hm, hHit⟩
      · have hd := hx.deletes
        change r * ((pass hits r (before \ here) rest).selected.length + 1) +
          (pass hits r (before \ here) rest).alive.card ≤ before.card
        rw [Nat.mul_succ]
        omega
    · have hx := ih before
      change PassSpec hits r before (mark :: rest)
        (if r ≤ here.card then _ else _)
      rw [if_neg hSelect]
      refine ⟨hx.keeps, fun m hm => List.mem_cons_of_mem _ (hx.allowed m hm), ?_, hx.coverage, hx.deletes⟩
      intro m hm
      rcases List.mem_cons.mp hm with rfl | hm
      · have hsub : covered hits (pass hits r before rest).alive m ⊆ here :=
          fun a ha => let h := Finset.mem_inter.mp ha; Finset.mem_inter.mpr ⟨hx.keeps h.1, h.2⟩
        exact (Finset.card_le_card hsub).trans_lt (Nat.lt_of_not_ge hSelect)
      · exact hx.shallow m hm

/-- A packing premise for all nonempty sublists designated by occurrence IDs. -/
def Packing (hits : Mark → Finset A) (marks : List Mark) (initial : Finset A) (F : ℕ) : Prop :=
  ∀ alive ⊆ initial, alive.Nonempty → ∃ mark ∈ marks, alive.card ≤ F * (covered hits alive mark).card

def rounds (hits : Mark → Finset A) (marks : List Mark) : ℕ → Finset A → Result A Mark
  | 0, alive => pass hits 1 alive marks
  | d + 1, alive =>
    let first := pass hits (2 ^ (d + 1)) alive marks
    let remaining := rounds hits marks d first.alive
    ⟨remaining.alive, first.selected ++ remaining.selected⟩

structure RoundsSpec (hits : Mark → Finset A) (marks : List Mark) (before : Finset A)
    (markBound : ℕ) (out : Result A Mark) : Prop where
  keeps : out.alive ⊆ before
  allowed : ∀ mark ∈ out.selected, mark ∈ marks
  emptyDepth : ∀ mark ∈ marks, covered hits out.alive mark = ∅
  coverage : ∀ a ∈ before, a ∈ out.alive ∨ ∃ mark ∈ out.selected, a ∈ hits mark
  size_le : out.selected.length ≤ markBound

private theorem pass_size_le {hits : Mark → Finset A} {r : ℕ} (hr : 0 < r)
    {before initial : Finset A} {marks : List Mark} {F : ℕ} (hBefore : before ⊆ initial)
    (hPacking : Packing hits marks initial F) (hDepth : ∀ mark ∈ marks, (covered hits before mark).card < 2 * r) :
    (pass hits r before marks).selected.length ≤ 2 * F := by
  have hp := pass_spec hits hr before marks
  by_cases he : before.Nonempty
  · obtain ⟨m, hm, hCard⟩ := hPacking before hBefore he
    have hUpper : before.card ≤ r * (2 * F) := calc
      _ ≤ _ := hCard
      _ ≤ F * (2 * r) := Nat.mul_le_mul_left _ (hDepth m hm).le
      _ = _ := by ac_rfl
    exact Nat.le_of_mul_le_mul_left ((Nat.le_add_right _ _).trans (hp.deletes.trans hUpper)) hr
  · have hZero : before.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp he)
    have hUpper : r * (pass hits r before marks).selected.length ≤ r * (2 * F) := by
      have hh := hp.deletes
      omega
    exact Nat.le_of_mul_le_mul_left hUpper hr

theorem rounds_spec {hits : Mark → Finset A} {marks : List Mark} {initial : Finset A} {F : ℕ}
    (hPacking : Packing hits marks initial F) (d : ℕ) {before : Finset A} (hBefore : before ⊆ initial)
    (hDepth : ∀ mark ∈ marks, (covered hits before mark).card < 2 * 2 ^ d) :
    RoundsSpec hits marks before (2 * F * (d + 1)) (rounds hits marks d before) := by
  induction d generalizing before with
  | zero =>
    have hp := pass_spec hits (r := 1) (by decide) before marks
    refine ⟨hp.keeps, hp.allowed, ?_, hp.coverage, ?_⟩
    · intro mark hm
      change covered hits (pass hits 1 before marks).alive mark = ∅
      exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (hp.shallow mark hm)))
    · simpa only [rounds, Nat.zero_add, Nat.mul_one] using
        pass_size_le (r := 1) (by decide) hBefore hPacking (by simpa using hDepth)
  | succ d ih =>
    let r := 2 ^ (d + 1)
    let first := pass hits r before marks
    have hr : 0 < r := Nat.pow_pos (by decide)
    have hp := pass_spec hits hr before marks
    have hNext : ∀ mark ∈ marks, (covered hits first.alive mark).card < 2 * 2 ^ d := by
      intro m hm
      have h := hp.shallow m hm
      change (covered hits first.alive m).card < r at h
      have he : r = 2 * 2 ^ d := by simp [r, Nat.pow_succ, Nat.mul_comm]
      rwa [he] at h
    have ha := ih (hp.keeps.trans hBefore) hNext
    have hSize := pass_size_le hr hBefore hPacking hDepth
    refine ⟨ha.keeps.trans hp.keeps, ?_, ha.emptyDepth, ?_, ?_⟩
    · intro m hm
      rcases List.mem_append.mp hm with hm | hm
      · exact hp.allowed m hm
      · exact ha.allowed m hm
    · intro a haBefore
      rcases hp.coverage a haBefore with hAlive | ⟨m, hm, hh⟩
      · rcases ha.coverage a hAlive with hAlive | ⟨m, hm, hh⟩
        · exact Or.inl hAlive
        · exact Or.inr ⟨m, List.mem_append_right _ hm, hh⟩
      · exact Or.inr ⟨m, List.mem_append_left _ hm, hh⟩
    · have hb := ha.size_le
      change (rounds hits marks d first.alive).selected.length ≤ 2 * F * (d + 1) at hb
      change first.selected.length ≤ 2 * F at hSize
      change (first.selected ++ (rounds hits marks d first.alive).selected).length ≤ 2 * F * (d + 1 + 1)
      rw [List.length_append, Nat.mul_succ, Nat.add_comm (2 * F * (d + 1))]
      exact Nat.add_le_add hSize hb

def select (hits : Mark → Finset A) (marks : List Mark) (initial : Finset A) : List Mark :=
  (rounds hits marks initial.card.log2 initial).selected

theorem select_verified {hits : Mark → Finset A} {marks : List Mark} {initial : Finset A} {F : ℕ}
    (hPacking : Packing hits marks initial F) (hHit : ∀ a ∈ initial, ∃ m ∈ marks, a ∈ hits m) :
    (∀ m ∈ select hits marks initial, m ∈ marks) ∧
    (∀ a ∈ initial, ∃ m ∈ select hits marks initial, a ∈ hits m) ∧
    (select hits marks initial).length ≤ 2 * F * (initial.card.log2 + 1) := by
  have hDepth : ∀ m ∈ marks, (covered hits initial m).card < 2 * 2 ^ initial.card.log2 := by
    intro m _
    rw [Nat.mul_comm, ← Nat.pow_succ]
    exact (Finset.card_le_card (show covered hits initial m ⊆ initial from Finset.inter_subset_left)).trans_lt
      Nat.lt_log2_self
  have h := rounds_spec hPacking initial.card.log2 (Finset.Subset.refl initial) hDepth
  refine ⟨h.allowed, ?_, h.size_le⟩
  intro a ha
  rcases h.coverage a ha with hAlive | hCov
  · obtain ⟨m, hm, hHit⟩ := hHit a ha
    have hBoth := Finset.mem_inter.mpr ⟨hAlive, hHit⟩
    rw [← covered, h.emptyDepth m hm] at hBoth
    exact (Finset.notMem_empty a hBoth).elim
  · exact hCov

end ConvexLean.HittingPasses
