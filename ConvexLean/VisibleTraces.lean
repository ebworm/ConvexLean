import ConvexLean.VisibleOrder
import ConvexLean.CutActiveGroups
import ConvexLean.VisibleAmortization

/-! Retiming the geometric reach-group traces to the actual operation
    indices of the suffix sweep. -/

namespace ConvexLean.CutSchedule.VisibleTraces

open OccupiedCells
open VisibleArrays VisibleOrder

def insertion (A : Arrays) (first : ℕ → ℕ) (p : Mark) : Mark :=
  (time A first (.write p.1 p.2 true), p.2)

def upper (A : Arrays) (first : ℕ → ℕ) (p : Mark) : Mark :=
  (time A first (.query p.1 (first p.1) (p.2+1)), p.2)

def lower (A : Arrays) (first : ℕ → ℕ) (p : Mark) : Mark :=
  (time A first (.query p.1 (first p.1) (p.2+1)), first p.1)

def ValidInsertion (A : Arrays) (p : Mark) : Prop :=
  p.1 < A.side ∧ p.2 < A.side ∧ A.f p.2 = some p.1

def ValidQuery (A : Arrays) (first : ℕ → ℕ) (p : Mark) : Prop :=
  p.1 < A.side ∧ A.g p.1 = some p.2 ∧ first p.1 ≤ p.2 ∧ p.2 < A.side

theorem insertion_mem {A : Arrays} {first : ℕ → ℕ} {p : Mark} (h : ValidInsertion A p) :
    Operation.write p.1 p.2 true ∈ (VisibleArrays.program A first).out :=
  program_write_iff.mpr ⟨rfl,h.1,h.2.1,h.2.2⟩

theorem query_mem {A : Arrays} {first : ℕ → ℕ} {p : Mark} (h : ValidQuery A first p) :
    Operation.query p.1 (first p.1) (p.2+1) ∈ (VisibleArrays.program A first).out :=
  program_query_iff.mpr ⟨h.1,rfl,p.2,h.2.1,h.2.2.1,h.2.2.2,rfl⟩

theorem mark_iff {A : Arrays} {first : ℕ → ℕ} {m : Mark} :
    m ∈ VisibleSweep.marks A first ↔
      (∃ p, ValidInsertion A p ∧ m = insertion A first p) ∨
      ∃ p, ValidQuery A first p ∧ (m = upper A first p ∨ m = lower A first p) := by
  rw [mem_marks]
  constructor
  · rintro ⟨op, hOp, hTime, hKey⟩
    cases op with
    | write y x f =>
      obtain ⟨rfl,hy,hx,hf⟩ := program_write_iff.mp hOp
      have e : m.2 = x := by simpa [OfflineTimeTree.keysAt] using hKey
      exact Or.inl ⟨(y,x),⟨hy,hx,hf⟩,Prod.ext hTime e⟩
    | query y lo hi =>
      obtain ⟨hy,rfl,g,hg,hlo,hg',rfl⟩ := program_query_iff.mp hOp
      simp [OfflineTimeTree.keysAt, squash_mem, min_eq_left hlo, max_eq_right hlo] at hKey
      rcases hKey with he | he
      · exact Or.inr ⟨(y,g),⟨hy,hg,hlo,hg'⟩,Or.inr (Prod.ext hTime he)⟩
      · exact Or.inr ⟨(y,g),⟨hy,hg,hlo,hg'⟩,Or.inl (Prod.ext hTime he)⟩
  · rintro (⟨p,hP,rfl⟩ | ⟨p,hP,he | he⟩)
    · exact ⟨_, insertion_mem hP, rfl, by simp [insertion, OfflineTimeTree.keysAt]⟩
    · subst m
      exact ⟨_, query_mem hP, rfl, by
        simp [upper, OfflineTimeTree.keysAt, squash_mem, min_eq_left hP.2.2.1, max_eq_right hP.2.2.1]⟩
    · subst m
      exact ⟨_, query_mem hP, rfl, by
        simp [lower, OfflineTimeTree.keysAt, squash_mem, min_eq_left hP.2.2.1, max_eq_right hP.2.2.1]⟩

theorem insertion_monotone {A : Arrays} {first : ℕ → ℕ} {ps : List Mark}
    (hP : ∀ p ∈ ps, ValidInsertion A p)
    (hTime : ps.Pairwise fun p q => p.1 ≤ q.1) (hKey : ps.Pairwise fun p q => p.2 < q.2) :
    Monotone true (ps.map (insertion A first)) := by
  unfold OccupiedCells.Monotone
  rw [List.pairwise_map]
  have hBoth := hTime.and hKey
  apply hBoth.imp_of_mem
  intro p q hp hq h
  have hI := insertion_mem (first := first) (hP p hp)
  have hJ := insertion_mem (first := first) (hP q hq)
  refine ⟨((time_lt_iff hI hJ).mpr ?_).le, h.2.le⟩
  rcases h.1.eq_or_lt with he | he
  · exact Or.inr ⟨he, h.2⟩
  · exact Or.inl he

theorem upper_monotone {A : Arrays} {first : ℕ → ℕ} {ps : List Mark}
    (hP : ∀ p ∈ ps, ValidQuery A first p)
    (hTime : ps.Pairwise fun p q => p.1 < q.1) (hKey : ps.Pairwise fun p q => p.2 ≤ q.2) :
    Monotone true (ps.map (upper A first)) := by
  unfold OccupiedCells.Monotone
  rw [List.pairwise_map]
  apply (hTime.and hKey).imp_of_mem
  intro p q hp hq h
  have hI := query_mem (hP p hp)
  have hJ := query_mem (hP q hq)
  exact ⟨((time_lt_iff hI hJ).mpr (Or.inl h.1)).le, h.2⟩

theorem lower_fixed_monotone {A : Arrays} {first : ℕ → ℕ} {ps : List Mark}
    (hP : ∀ p ∈ ps, ValidQuery A first p)
    (hTime : ps.Pairwise fun p q => p.1 < q.1) (hFixed : ∀ p ∈ ps, first p.1 = 0) :
    Monotone true (ps.map (lower A first)) := by
  unfold OccupiedCells.Monotone
  rw [List.pairwise_map]
  apply hTime.imp_of_mem
  intro p q hp hq h
  have hI := query_mem (hP p hp)
  have hJ := query_mem (hP q hq)
  exact ⟨((time_lt_iff hI hJ).mpr (Or.inl h)).le, by simp [lower, hFixed p hp, hFixed q hq]⟩

end ConvexLean.CutSchedule.VisibleTraces
