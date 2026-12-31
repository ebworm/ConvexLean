import ConvexLean.AreaTraversal

/-! A traversal preserves each finalized score. A cut or leaf can be
checked using only the predecessor scores finalized before its job. -/

namespace ConvexLean.AreaTraversal

open Cost (Counted)

variable {State Node : Type*}

structure ScoreDependencies (Node : Type*) where
  writes : Job → Set Node
  predecessors : Node → Set Node

inductive ScoreDependencies.Ordered (D : ScoreDependencies Node) : Set Node → List Job → Prop
  | nil (known : Set Node) : Ordered D known []
  | cons {known : Set Node} {job : Job} {tail : List Job}
      (ready : ∀ v ∈ D.writes job, D.predecessors v ⊆ known)
      (rest : Ordered D (known ∪ D.writes job) tail) : Ordered D known (job :: tail)

theorem ScoreDependencies.ordered_of_producers (D : ScoreDependencies Node) (R : Job → Job → Prop)
    (known : Set Node) (jobs : List Job) (hOrder : jobs.Pairwise R)
    (hFound : ∀ job ∈ jobs, ∀ v ∈ D.writes job, ∀ u ∈ D.predecessors v,
      u ∈ known ∨ ∃ producer ∈ jobs, u ∈ D.writes producer)
    (hDifferent : ∀ job v u, v ∈ D.writes job → u ∈ D.predecessors v → u ∉ D.writes job)
    (hEarlier : ∀ job producer v u, v ∈ D.writes job → u ∈ D.predecessors v → u ∈ D.writes producer → ¬ R job producer) :
    D.Ordered known jobs := by
  induction jobs generalizing known with
  | nil => exact .nil known
  | cons job tail ih =>
    obtain ⟨hLater, hSorted⟩ := List.pairwise_cons.mp hOrder
    apply ScoreDependencies.Ordered.cons
    · intro v hv u hu
      rcases hFound job List.mem_cons_self v hv u hu with h | ⟨producer, hp, hWritten⟩
      · exact h
      · rcases List.mem_cons.mp hp with he | hTail
        · subst producer
          exact (hDifferent job v u hv hu hWritten).elim
        · exact (hEarlier job producer v u hv hu hWritten (hLater _ hTail)).elim
    · apply ih (known := known ∪ D.writes job) hSorted
      intro j hj v hv u hu
      rcases hFound j (List.mem_cons_of_mem _ hj) v hv u hu with h | ⟨producer, hp, hWritten⟩
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.mp hp with rfl | hTail
        · exact Or.inl (Or.inr hWritten)
        · exact Or.inr ⟨producer, hTail, hWritten⟩

def completed (D : ScoreDependencies Node) (jobs : List Job) (known : Set Node) : Set Node :=
  {v | v ∈ known ∨ ∃ job ∈ jobs, v ∈ D.writes job}

theorem completed_cons (D : ScoreDependencies Node) (job : Job) (tail : List Job) (known : Set Node) :
    completed D (job :: tail) known = completed D tail (known ∪ D.writes job) := by
  ext v
  simp only [completed, Set.mem_setOf_eq, Set.mem_union]
  constructor
  · rintro (h | ⟨j, hj, hv⟩)
    · exact Or.inl (Or.inl h)
    · rcases List.mem_cons.mp hj with rfl | hm
      · exact Or.inl (Or.inr hv)
      · exact Or.inr ⟨j, hm, hv⟩
  · rintro ((h | h) | ⟨j, hj, hv⟩)
    · exact Or.inl h
    · exact Or.inr ⟨job, List.mem_cons_self, h⟩
    · exact Or.inr ⟨j, List.mem_cons_of_mem _ hj, hv⟩

structure ScoreJobLaw (D : ScoreDependencies Node) (valid : State → Node → Prop)
    (step : Job → State → State) : Prop where
  update : ∀ job st v, v ∈ D.writes job → (∀ u ∈ D.predecessors v, valid st u) → valid (step job st) v
  preserve : ∀ job st v, v ∉ D.writes job → valid st v → valid (step job st) v

theorem ScoreDependencies.Ordered.fold_valid (D : ScoreDependencies Node) (valid : State → Node → Prop)
    (step : Job → State → State) (law : ScoreJobLaw D valid step)
    {known : Set Node} {jobs : List Job} (hOrder : D.Ordered known jobs) (s : State)
    (hStart : ∀ v ∈ known, valid s v) :
    ∀ v ∈ completed D jobs known, valid (jobs.foldl (fun st job => step job st) s) v := by
  induction hOrder generalizing s with
  | nil known => simpa [completed] using hStart
  | @cons known job tail ready rest ih =>
    intro v hv
    rw [List.foldl_cons]
    have hNext : ∀ w ∈ known ∪ D.writes job, valid (step job s) w := by
      intro w hw
      by_cases h : w ∈ D.writes job
      · exact law.update job s w h (fun u hu => hStart u (ready w h hu))
      · exact law.preserve job s w h (hStart w (hw.resolve_right h))
    exact ih (step job s) hNext v (completed_cons D job tail known ▸ hv)

theorem run_score_invariant (D : ScoreDependencies Node) (valid : State → Node → Prop)
    (leaf : Nat → State → Counted State) (cut : Nat → Nat → State → Counted State)
    (law : ScoreJobLaw D valid (execute leaf cut)) {known : Set Node}
    (base H : Nat) (hOrder : D.Ordered known (schedule base H)) (s : State)
    (hStart : ∀ v ∈ known, valid s v) :
    ∀ v ∈ completed D (schedule base H) known, valid (run leaf cut base H s).out v := by
  rw [run_out]
  exact ScoreDependencies.Ordered.fold_valid D valid (execute leaf cut) law hOrder s hStart

end ConvexLean.AreaTraversal
