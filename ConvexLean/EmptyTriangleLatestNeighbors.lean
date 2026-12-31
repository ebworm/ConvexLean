import ConvexLean.EmptyTriangleOrderedForest
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic

/-! The last earlier visible neighbor of every vertex is the abstract owner
    of that vertex during a fixed-target queue scan. -/
namespace ConvexLean.EmptyTriangleLatestNeighbors

open EmptyTriangleOrderedForest (Parents)

variable {n : Nat}

structure Rules (visible : Fin n → Fin n → Prop) (turn : Fin n → Fin n → Fin n → Bool) : Prop where
  ordered : ∀ a b, visible a b → a < b
  adjacent : ∀ a b : Fin n, a.val+1 = b.val → visible a b
  cap : ∀ a b c d, a < b → b < c → c < d → visible a c → visible b d → visible a d
  combine : ∀ a b c, visible a b → visible b c → turn a b c = true → visible a c
  turnPrefix : ∀ a b c d, a < b → visible a c → visible b c → c < d →
    turn b c d = true → turn a c d = true
  extendLast : ∀ a b c, visible a b → b < c → visible a c →
    (∀ w, b < w → w < c → ¬ visible a w) → visible b c ∧ turn a b c = true

def Last (visible : Fin n → Fin n → Prop) (target : Nat) (a b : Fin n) : Prop :=
  b.val < target ∧ visible a b ∧ ∀ c : Fin n, b < c → c.val < target → ¬ visible a c

def Represents (visible : Fin n → Fin n → Prop) (target : Nat) (p : Parents (Fin n)) : Prop :=
  ∀ a b, p.next a = some b ↔ Last visible target a b

def initialParents (n : Nat) : Parents (Fin n) := by
  refine ⟨fun _ => none, ?_, ?_⟩
  · intro a b h
    cases h
  · intro a b c d hab hbc hcd h _
    cases h

theorem initial_represents {visible : Fin n → Fin n → Prop}
    {turn : Fin n → Fin n → Fin n → Bool} (rules : Rules visible turn) :
    Represents visible 1 (initialParents n) := by
  intro a b
  constructor
  · intro h
    cases h
  · intro h
    have hLess : a.val < b.val := rules.ordered a b h.2.1
    have hB : b.val < 1 := h.1
    omega

private theorem last_next_iff {visible : Fin n → Fin n → Prop}
    {j a b : Fin n} : Last visible (j.val+1) a b ↔
      (visible a j ∧ b = j) ∨ (¬ visible a j ∧ Last visible j.val a b) := by
  constructor
  · intro h
    by_cases hv : visible a j
    · refine Or.inl ⟨hv, Fin.ext ?_⟩
      have hBJ : b.val < j.val+1 := h.1
      by_contra! he
      have hLt : b < j := by change b.val < j.val; omega
      exact h.2.2 j hLt (by omega) hv
    · refine Or.inr ⟨hv, ?_, h.2.1, ?_⟩
      · have hBJ : b.val < j.val+1 := h.1
        have hNe : b.val ≠ j.val := fun he => hv (Fin.ext he ▸ h.2.1)
        omega
      · exact fun c hbc hc => h.2.2 c hbc (by omega)
  · rintro (⟨hV,rfl⟩ | ⟨hNone,hLast⟩)
    · refine ⟨by omega, hV, ?_⟩
      intro c hbc hc
      change b.val < c.val at hbc
      omega
    · refine ⟨by have hb := hLast.1; omega, hLast.2.1, ?_⟩
      intro c hbc hc
      by_cases he : c.val = j.val
      · exact fun hv => hNone (Fin.ext he ▸ hv)
      · exact hLast.2.2 c hbc (by omega)

noncomputable def advance {visible : Fin n → Fin n → Prop} {turn : Fin n → Fin n → Fin n → Bool}
    (rules : Rules visible turn) (p : Parents (Fin n)) (j : Fin n)
    (h : Represents visible j.val p) : Parents (Fin n) := by
  classical
  let next (a : Fin n) := if visible a j then some j else p.next a
  have hNext (a b : Fin n) : next a = some b ↔ Last visible (j.val+1) a b := by
    rw [last_next_iff]
    by_cases he : visible a j
    · simp [next, he, eq_comm]
    · simpa [next, he] using h a b
  refine ⟨next, fun a b ha => rules.ordered a b ((hNext a b).mp ha).2.1, ?_⟩
  intro a b c d hab hbc hcd hac hbd
  have hAC := (hNext a c).mp hac
  have hBD := (hNext b d).mp hbd
  exact hAC.2.2 d hcd hBD.1 (rules.cap a b c d hab hbc hcd hAC.2.1 hBD.2.1)

theorem advance_represents {visible : Fin n → Fin n → Prop} {turn : Fin n → Fin n → Fin n → Bool}
    (rules : Rules visible turn) (p : Parents (Fin n)) (j : Fin n)
    (h : Represents visible j.val p) : Represents visible (j.val+1) (advance rules p j h) := by
  classical
  intro a b
  change (if visible a j then some j else p.next a) = some b ↔ _
  rw [last_next_iff]
  by_cases he : visible a j
  · simp [he, eq_comm]
  · simpa [he] using h a b

theorem advance_of_visible {visible : Fin n → Fin n → Prop} {turn : Fin n → Fin n → Fin n → Bool}
    (rules : Rules visible turn) (p : Parents (Fin n)) (j : Fin n)
    (h : Represents visible j.val p) {a : Fin n} (ha : visible a j) :
    (advance rules p j h).next a = some j := by
  classical
  simp [advance, ha]

theorem advance_of_hidden {visible : Fin n → Fin n → Prop} {turn : Fin n → Fin n → Fin n → Bool}
    (rules : Rules visible turn) (p : Parents (Fin n)) (j : Fin n)
    (h : Represents visible j.val p) {a : Fin n} (ha : ¬ visible a j) :
    (advance rules p j h).next a = p.next a := by
  classical
  simp [advance, ha]

end ConvexLean.EmptyTriangleLatestNeighbors
