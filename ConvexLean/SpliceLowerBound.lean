import ConvexLean.HexagonRepresentation

/-! Distinct middle emissions forced by forbidden exchanges. -/

namespace ConvexLean.PathRepresentation

variable {I N A : Type*}

structure SpliceFamily (I A : Type*) where
  before : I → List A
  middle : I → A
  after : I → List A

def SpliceFamily.cross (F : SpliceFamily I A) (i j : I) : List A :=
  F.before i ++ F.middle i :: F.after j

theorem SpliceFamily.inject_into_emissions (F : SpliceFamily I A) (D : LabeledDAG N A)
    (all : ∀ i, D.Spells (F.cross i i))
    (reject : ∀ i j, i ≠ j → F.middle i = F.middle j →
      ¬ (D.Spells (F.cross i j) ∧ D.Spells (F.cross j i))) :
    ∃ f : I → {u : N // (D.label u).isSome}, Function.Injective f ∧
      ∀ i, D.label (f i).val = some (F.middle i) := by
  classical
  have hPath (i : I) := D.spell_split (all i)
  choose f pre post hLabel hPre hPost hReadPre hReadPost using hPath
  refine ⟨fun i => ⟨f i, by simp [hLabel i]⟩, ?_, hLabel⟩
  intro i j he
  have hf : f i = f j := congrArg Subtype.val he
  have hMid : F.middle i = F.middle j := by
    apply Option.some.inj
    rw [← hLabel i, ← hLabel j, hf]
  have hBefore := hPre j
  have hAfter := hPost j
  rw [← hf] at hBefore hAfter
  obtain ⟨hij, hji⟩ := D.splice (hLabel i) (hPre i) hBefore (hPost i) hAfter
  have hCross : D.Spells (F.cross i j) ∧ D.Spells (F.cross j i) := by
    exact ⟨by simpa [SpliceFamily.cross, hReadPre i, hReadPost j] using hij,
      by simpa [SpliceFamily.cross, hReadPre j, hReadPost i, hMid] using hji⟩
  exact by_contra (fun h => reject i j h hMid hCross)

theorem SpliceFamily.lower_bound [Fintype I] [Fintype N] (F : SpliceFamily I A)
    (D : LabeledDAG N A) (all : ∀ i, D.Spells (F.cross i i))
    (reject : ∀ i j, i ≠ j → F.middle i = F.middle j →
      ¬ (D.Spells (F.cross i j) ∧ D.Spells (F.cross j i))) :
    Fintype.card I ≤ Fintype.card {u : N // (D.label u).isSome} := by
  classical
  obtain ⟨f, hi, _⟩ := F.inject_into_emissions D all reject
  exact Fintype.card_le_of_injective f hi

end ConvexLean.PathRepresentation
