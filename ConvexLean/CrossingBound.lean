import ConvexLean.PilotCount
import Mathlib.Data.Fintype.EquivFin

/-! The unweighted crossing inequality used in Lemma 7.2. All segments are
stored left to right; the order on pairs chooses one orientation of each crossing. -/

namespace ConvexLean.CrossingBound

open Pilot (NoCrossing)

variable {n : ℕ}

abbrev Edge (n : ℕ) := Fin n × Fin n

def Crosses (P : Input n) (e f : Edge n) : Prop :=
  ∃ x : ℝ, (P.pt e.1).1 < x ∧ x < (P.pt e.2).1 ∧
    (P.pt f.1).1 < x ∧ x < (P.pt f.2).1 ∧
    height (P.pt e.1) (P.pt e.2) x = height (P.pt f.1) (P.pt f.2) x

theorem Crosses.symm {P : Input n} {e f : Edge n} (h : Crosses P e f) : Crosses P f e := by
  obtain ⟨x, hae, hbe, haf, hbf, he⟩ := h
  exact ⟨x, haf, hbf, hae, hbe, he.symm⟩

def Precedes (e f : Edge n) : Prop := e.1 < f.1 ∨ e.1 = f.1 ∧ e.2 < f.2

theorem precedes_or_reverse {e f : Edge n} (h : e ≠ f) : Precedes e f ∨ Precedes f e := by
  rcases lt_trichotomy e.1 f.1 with h₁ | h₁ | h₁
  · exact Or.inl (Or.inl h₁)
  · have h₂ : e.2 ≠ f.2 := fun he => h (Prod.ext h₁ he)
    rcases lt_or_gt_of_ne h₂ with hl | hr
    · exact Or.inl (Or.inr ⟨h₁, hl⟩)
    · exact Or.inr (Or.inr ⟨h₁.symm, hr⟩)
  · exact Or.inr (Or.inl h₁)

open Classical in
noncomputable def crossingPairs (P : Input n) (E : Finset (Edge n)) : Finset (Edge n × Edge n) :=
  (E ×ˢ E).filter fun ef => Precedes ef.1 ef.2 ∧ Crosses P ef.1 ef.2

theorem mem_crossingPairs {P : Input n} {E : Finset (Edge n)} {e f : Edge n} :
    (e, f) ∈ crossingPairs P E ↔ e ∈ E ∧ f ∈ E ∧ Precedes e f ∧ Crosses P e f := by
  classical
  simp [crossingPairs, and_assoc]

theorem edge_card_of_support (P : Input n) (S : Finset (Fin n)) (E : Finset (Edge n))
    (hx : Function.Injective fun i => (P.pt i).1)
    (hS : ∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S)
    (hRight : ∀ e ∈ E, (P.pt e.1).1 < (P.pt e.2).1) (hE : NoCrossing P E) :
    E.card ≤ 3 * S.card := by
  classical
  let equiv : ↥S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let index (i : Fin S.card) : Fin n := (equiv.symm i).val
  have hindex : Function.Injective index := fun _ _ h => equiv.symm.injective (Subtype.ext h)
  let liftEdge (e : Edge S.card) : Edge n := (index e.1, index e.2)
  have hLift : Function.Injective liftEdge := fun _ _ he =>
    Prod.ext (hindex (congrArg Prod.fst he)) (hindex (congrArg Prod.snd he))
  let sub : Finset (Edge S.card) := Finset.univ.filter fun e => liftEdge e ∈ E
  have hmem {e : Edge S.card} : e ∈ sub ↔ liftEdge e ∈ E := by simp [sub]
  have hImage : sub.image liftEdge = E := by
    ext e
    constructor
    · intro he
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
      exact hmem.mp hq
    · intro he
      obtain ⟨h₁, h₂⟩ := hS e he
      let q : Edge S.card := (equiv ⟨e.1, h₁⟩, equiv ⟨e.2, h₂⟩)
      have hq : liftEdge q = e := by simp [liftEdge, q, index]
      exact Finset.mem_image.mpr ⟨q, hmem.mpr (hq.symm ▸ he), hq⟩
  let Q : Input S.card := ⟨P.pt ∘ index, P.distinct.comp hindex⟩
  have hSub : NoCrossing Q sub := by
    intro e he f hf hne t he₁ he₂ hf₁ hf₂
    exact hE (liftEdge e) (hmem.mp he) (liftEdge f) (hmem.mp hf)
      (fun h => hne (hLift h)) t he₁ he₂ hf₁ hf₂
  have hBound := Pilot.edge_card_le_three_mul Q sub (hx.comp hindex)
    (fun e he => hRight (liftEdge e) (hmem.mp he)) hSub
  rw [← hImage, Finset.card_image_of_injective _ hLift]
  exact hBound

/-- Deleting the first edge of each crossing pair leaves a noncrossing graph. -/
theorem edge_card_le_support_crossings (P : Input n) (S : Finset (Fin n)) (E : Finset (Edge n))
    (hx : Function.Injective fun i => (P.pt i).1)
    (hS : ∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S)
    (hRight : ∀ e ∈ E, (P.pt e.1).1 < (P.pt e.2).1) :
    E.card ≤ 3 * S.card + (crossingPairs P E).card := by
  classical
  let pairs := crossingPairs P E
  let removed := pairs.image Prod.fst
  have hRemoved : removed ⊆ E := by
    intro e he
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.mp he
    exact (mem_crossingPairs.mp hp).1
  let kept := E \ removed
  have hKept {e : Edge n} (he : e ∈ kept) : e ∈ E ∧ e ∉ removed := Finset.mem_sdiff.mp he
  have hCross : NoCrossing P kept := by
    intro e he f hf hne t he₁ he₂ hf₁ hf₂ hEq
    have hEF : Crosses P e f := ⟨t, he₁, he₂, hf₁, hf₂, hEq⟩
    rcases precedes_or_reverse hne with h | h
    · exact (hKept he).2 (Finset.mem_image.mpr
        ⟨(e, f), mem_crossingPairs.mpr ⟨(hKept he).1, (hKept hf).1, h, hEF⟩, rfl⟩)
    · exact (hKept hf).2 (Finset.mem_image.mpr
        ⟨(f, e), mem_crossingPairs.mpr ⟨(hKept hf).1, (hKept he).1, h, hEF.symm⟩, rfl⟩)
  have hBound := edge_card_of_support P S kept hx (fun e he => hS e (hKept he).1)
    (fun e he => hRight e (hKept he).1) hCross
  have hSize : kept.card + removed.card = E.card := Finset.card_sdiff_add_card_eq_card hRemoved
  have hDeleted : removed.card ≤ pairs.card := Finset.card_image_le
  change E.card ≤ 3 * S.card + pairs.card
  omega

end ConvexLean.CrossingBound
