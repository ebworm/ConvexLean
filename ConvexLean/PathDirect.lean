import ConvexLean.PathRepresentation
import Mathlib.Data.Fintype.Prod

/-! The direct terminal arc adds or removes the empty word. -/
namespace ConvexLean.PathRepresentation.LabeledDAG

variable {N A : Type*} (D : LabeledDAG N A)

def withoutDirect : LabeledDAG N A where
  arc u v := D.arc u v ∧ ¬ (u = D.source ∧ v = D.sink)
  rank := D.rank
  advances h := D.advances h.1
  label := D.label
  source := D.source
  sink := D.sink
  source_ne_sink := D.source_ne_sink
  source_empty := D.source_empty
  sink_empty := D.sink_empty

def withDirect (hRank : D.rank D.source < D.rank D.sink) : LabeledDAG N A where
  arc u v := D.arc u v ∨ (u = D.source ∧ v = D.sink)
  rank := D.rank
  advances := by
    rintro u v (h | ⟨rfl, rfl⟩)
    · exact D.advances h
    · exact hRank
  label := D.label
  source := D.source
  sink := D.sink
  source_ne_sink := D.source_ne_sink
  source_empty := D.source_empty
  sink_empty := D.sink_empty

private theorem end_rank_le {u v : N} {xs : List N} (h : Walk D.arc u v xs) : D.rank u ≤ D.rank v := by
  induction h with
  | nil => exact le_rfl
  | cons h _ ih => exact (D.advances h).le.trans ih

private theorem cycle_nil {u : N} {xs : List N} (h : Walk D.arc u u xs) : xs = [] := by
  cases h with
  | nil => rfl
  | cons h hTail => exact ((D.advances h).not_ge (D.end_rank_le hTail)).elim

private theorem walk_split {edge : N → N → Prop} {u v : N} {xs : List N} (h : Walk edge u v xs) :
    (u = v ∧ xs = []) ∨ ∃ mid tail, xs = mid :: tail ∧ edge u mid ∧ Walk edge mid v tail := by
  cases h with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons h hTail => exact Or.inr ⟨_, _, rfl, h, hTail⟩

private theorem original_walk {u v : N} {xs : List N} (h : Walk D.withoutDirect.arc u v xs) : Walk D.arc u v xs := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih => exact .cons h.1 ih

private theorem without_from_later {u v : N} {xs : List N} (h : Walk D.arc u v xs)
    (hLater : D.rank D.source < D.rank u) : Walk D.withoutDirect.arc u v xs := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih =>
    refine .cons ⟨h, ?_⟩ (ih (hLater.trans (D.advances h)))
    rintro ⟨he, _⟩
    exact (hLater.ne (congrArg D.rank he.symm)).elim

theorem withoutDirect_spells (hD : D.Unambiguous) (hDirect : D.arc D.source D.sink) (w : List A) :
    D.withoutDirect.Spells w ↔ D.Spells w ∧ w ≠ [] := by
  constructor
  · rintro ⟨xs, hPath, hRead⟩
    have hOriginal := D.original_walk hPath
    refine ⟨⟨xs, hOriginal, hRead⟩, ?_⟩
    rintro rfl
    have hShort : D.Path [D.sink] := .cons hDirect (.nil _)
    have hEmpty : D.read [D.sink] = [] := by simp [LabeledDAG.read, D.sink_empty]
    have hx := hD xs [D.sink] hOriginal hShort (hRead.trans hEmpty.symm)
    subst xs
    change Walk D.withoutDirect.arc D.source D.sink [D.sink] at hPath
    rcases walk_split hPath with ⟨h, _⟩ | ⟨v, tail, hList, h, _⟩
    · exact D.source_ne_sink h
    · have he := (List.cons.inj hList).1
      exact h.2 ⟨rfl, he.symm⟩
  · rintro ⟨⟨xs, hPath, hRead⟩, hNonempty⟩
    refine ⟨xs, ?_, hRead⟩
    change Walk D.arc D.source D.sink xs at hPath
    rcases walk_split hPath with ⟨he, _⟩ | ⟨v, tail, rfl, h, hTail⟩
    · exact (D.source_ne_sink he).elim
    ·
      refine .cons ⟨h, ?_⟩ (D.without_from_later hTail (D.advances h))
      rintro ⟨_, rfl⟩
      rw [D.cycle_nil hTail] at hRead
      exact hNonempty (hRead.symm.trans (by simp [LabeledDAG.read, D.sink_empty]))

theorem withoutDirect_unambiguous (hD : D.Unambiguous) : D.withoutDirect.Unambiguous :=
  fun xs ys hx hy he => hD xs ys (D.original_walk hx) (D.original_walk hy) he

private theorem with_from_later {u v : N} {xs : List N} {hRank} (h : Walk (D.withDirect hRank).arc u v xs)
    (hLater : D.rank D.source < D.rank u) : Walk D.arc u v xs := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih =>
    rcases h with h | ⟨he, _⟩
    · exact .cons h (ih (hLater.trans (D.advances h)))
    · exact ((lt_irrefl _) (he ▸ hLater)).elim

private theorem withDirect_paths {hRank} {xs : List N} (h : (D.withDirect hRank).Path xs) :
    D.Path xs ∨ xs = [D.sink] := by
  change Walk (D.withDirect hRank).arc D.source D.sink xs at h
  rcases walk_split h with ⟨he, _⟩ | ⟨v, tail, rfl, h, hTail⟩
  · exact (D.source_ne_sink he).elim
  ·
    rcases h with h | ⟨_, rfl⟩
    · exact Or.inl (.cons h (D.with_from_later hTail (D.advances h)))
    · have hEmpty := D.cycle_nil (D.with_from_later hTail hRank)
      exact Or.inr (by rw [hEmpty])

private theorem to_withDirect {hRank} {u v : N} {xs : List N} (h : Walk D.arc u v xs) :
    Walk (D.withDirect hRank).arc u v xs := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (Or.inl h) ih

theorem withDirect_spells {hRank} (w : List A) : (D.withDirect hRank).Spells w ↔ D.Spells w ∨ w = [] := by
  constructor
  · rintro ⟨xs, hx, he⟩
    rcases D.withDirect_paths hx with h | rfl
    · exact Or.inl ⟨xs, h, he⟩
    · exact Or.inr (he.symm.trans (by simp [withDirect, LabeledDAG.read, D.sink_empty]))
  · rintro (⟨xs, hx, he⟩ | rfl)
    · exact ⟨xs, D.to_withDirect hx, he⟩
    · exact ⟨[D.sink], .cons (Or.inr ⟨rfl, rfl⟩) (.nil _), by simp [withDirect, LabeledDAG.read, D.sink_empty]⟩

theorem withDirect_unambiguous {hRank} (hD : D.Unambiguous) (hEmpty : ¬ D.Spells []) : (D.withDirect hRank).Unambiguous := by
  intro xs ys hx hy he
  have he' : D.read xs = D.read ys := he
  have hSink : D.read [D.sink] = [] := by simp [LabeledDAG.read, D.sink_empty]
  rcases D.withDirect_paths hx with hx | rfl <;> rcases D.withDirect_paths hy with hy | rfl
  · exact hD _ _ hx hy he'
  · exact (hEmpty ⟨_, hx, he'.trans hSink⟩).elim
  · exact (hEmpty ⟨_, hy, he'.symm.trans hSink⟩).elim
  · rfl

open scoped Classical in
theorem withoutDirect_arc_count [Fintype N] :
    (Finset.univ.filter (fun e : N × N => D.withoutDirect.arc e.1 e.2)).card ≤
      (Finset.univ.filter (fun e : N × N => D.arc e.1 e.2)).card := by
  apply Finset.card_le_card
  intro e he
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.1⟩

open scoped Classical in
theorem withDirect_arc_count [Fintype N] {hRank} :
    (Finset.univ.filter (fun e : N × N => (D.withDirect hRank).arc e.1 e.2)).card ≤
      (Finset.univ.filter (fun e : N × N => D.arc e.1 e.2)).card + 1 := by
  classical
  let base := Finset.univ.filter (fun e : N × N => D.arc e.1 e.2)
  have hSub : (Finset.univ.filter (fun e : N × N => (D.withDirect hRank).arc e.1 e.2)) ⊆ insert (D.source, D.sink) base := by
    rintro ⟨u, v⟩ he
    rcases (Finset.mem_filter.mp he).2 with h | ⟨rfl, rfl⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · exact Finset.mem_insert_self _ _
  exact (Finset.card_le_card hSub).trans (Finset.card_insert_le _ _)

end ConvexLean.PathRepresentation.LabeledDAG
