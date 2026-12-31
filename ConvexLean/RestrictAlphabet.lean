import ConvexLean.PathRepresentation
import Mathlib.Data.Fintype.Card

/-! Restrict a representation to a smaller alphabet without increasing its size. -/

namespace ConvexLean.PathRepresentation.LabeledDAG

noncomputable section

variable {N A B : Type*}

def unembed (f : A ↪ B) (v : B) : Option A := by
  classical
  exact if h : ∃ a, f a = v then some h.choose else none

@[simp] theorem unembed_image (f : A ↪ B) (a : A) : unembed f (f a) = some a := by
  classical
  have h : ∃ a', f a' = f a := ⟨a, rfl⟩
  simp only [unembed, dif_pos h]
  exact congrArg some (f.injective h.choose_spec)

def permitted (D : LabeledDAG N B) (f : A ↪ B) (u : N) : Prop :=
  ∀ v, D.label u = some v → ∃ a, f a = v

def restrict (D : LabeledDAG N B) (f : A ↪ B) : LabeledDAG N A where
  arc u v := D.arc u v ∧ D.permitted f v
  rank := D.rank
  advances := fun h => D.advances h.1
  label u := (D.label u).bind (unembed f)
  source := D.source
  sink := D.sink
  source_ne_sink := D.source_ne_sink
  source_empty := by rw [D.source_empty]; rfl
  sink_empty := by rw [D.sink_empty]; rfl

private theorem walk_restrict_from (D : LabeledDAG N B) (f : A ↪ B) {a b : N} {xs : List N}
    (h : Walk (D.restrict f).arc a b xs) : Walk D.arc a b xs ∧ ∀ u ∈ xs, D.permitted f u := by
  induction h with
  | nil => exact ⟨.nil _, by simp⟩
  | cons h _ ih =>
    refine ⟨.cons h.1 ih.1, ?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact h.2
    · exact ih.2 u hu

private theorem walk_restrict_to (D : LabeledDAG N B) (f : A ↪ B) {a b : N} {xs : List N}
    (h : Walk D.arc a b xs) (hAll : ∀ u ∈ xs, D.permitted f u) : Walk (D.restrict f).arc a b xs := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih => exact .cons ⟨h, hAll _ List.mem_cons_self⟩ (ih fun u hu => hAll u (List.mem_cons_of_mem _ hu))

private theorem read_restrict (D : LabeledDAG N B) (f : A ↪ B) (xs : List N)
    (h : ∀ u ∈ xs, D.permitted f u) : ((D.restrict f).read xs).map f = D.read xs := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    have hTail := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    cases he : D.label u with
    | none => simpa [read, restrict, he] using hTail
    | some b =>
      obtain ⟨a, rfl⟩ := h u List.mem_cons_self b he
      simp only [read] at hTail ⊢
      simp [restrict, he]
      exact hTail

theorem spells_restrict_iff (D : LabeledDAG N B) (f : A ↪ B) (as : List A) :
    (D.restrict f).Spells as ↔ D.Spells (as.map f) := by
  constructor
  · rintro ⟨nodes, hPath, hRead⟩
    obtain ⟨hWalk, hPerm⟩ := walk_restrict_from D f hPath
    exact ⟨nodes, hWalk, (read_restrict D f nodes hPerm).symm.trans (congrArg (List.map f) hRead)⟩
  · rintro ⟨nodes, hPath, hRead⟩
    have hPerm : ∀ u ∈ nodes, D.permitted f u := by
      intro u hu v hv
      have h : v ∈ D.read nodes := List.mem_filterMap.mpr ⟨u, hu, hv⟩
      rw [hRead] at h
      obtain ⟨a, _, ha⟩ := List.mem_map.mp h
      exact ⟨a, ha⟩
    refine ⟨nodes, walk_restrict_to D f hPath hPerm, ?_⟩
    exact (List.map_injective_iff.mpr f.injective) ((read_restrict D f nodes hPerm).trans hRead)

theorem restrict_labeled_le [Fintype N] (D : LabeledDAG N B) (f : A ↪ B) :
    Fintype.card {u : N // ((D.restrict f).label u).isSome} ≤ Fintype.card {u : N // (D.label u).isSome} := by
  classical
  let map (u : {u : N // ((D.restrict f).label u).isSome}) : {u : N // (D.label u).isSome} := by
    refine ⟨u.val, ?_⟩
    have h := u.property
    cases he : D.label u.val with
    | none => simp [restrict, he] at h
    | some v => rfl
  exact Fintype.card_le_of_injective map
    (fun _ _ he => Subtype.ext (congrArg (fun v : {u : N // (D.label u).isSome} => v.val) he))

end
end ConvexLean.PathRepresentation.LabeledDAG
