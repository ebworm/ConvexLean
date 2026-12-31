import ConvexLean.PathRepresentation

namespace ConvexLean.PathRepresentation

variable {N A B : Type*}

def LabeledDAG.relabel (D : LabeledDAG N A) (f : A → B) : LabeledDAG N B where
  arc := D.arc
  rank := D.rank
  advances := D.advances
  label n := (D.label n).map f
  source := D.source
  sink := D.sink
  source_ne_sink := D.source_ne_sink
  source_empty := by simp [D.source_empty]
  sink_empty := by simp [D.sink_empty]

theorem LabeledDAG.read_relabel (D : LabeledDAG N A) (f : A → B) (xs : List N) :
    (D.relabel f).read xs = (D.read xs).map f := by
  induction xs with
  | nil => rfl
  | cons a as ih => cases he : D.label a <;> simp [LabeledDAG.read, LabeledDAG.relabel, he] at ih ⊢ <;> simp [ih]

theorem LabeledDAG.spells_relabel (D : LabeledDAG N A) (f : A → B) {word : List B} :
    (D.relabel f).Spells word ↔ ∃ ws, D.Spells ws ∧ ws.map f = word := by
  constructor
  · rintro ⟨xs, hx, hRead⟩
    exact ⟨D.read xs, ⟨xs, hx, rfl⟩, (D.read_relabel f xs).symm.trans hRead⟩
  · rintro ⟨ws, ⟨xs, hx, hRead⟩, hWord⟩
    exact ⟨xs, hx, by rw [D.read_relabel, hRead, hWord]⟩

end ConvexLean.PathRepresentation
