import ConvexLean.AreaRouting
import ConvexLean.AreaTraversalInvariant

/-! Input scores are finalized by their owning cuts and output scores by
their vertex leaves. All their dependencies are already finalized. -/

namespace ConvexLean.AreaTraversal

open DyadicCuts (CutIndex base side)

theorem leaf_mem_schedule (root H v : Nat) (hLo : root ≤ v) (hHi : v < root + 2 ^ H) :
    Job.leaf v ∈ schedule root H := by
  induction H generalizing root with
  | zero =>
    have he : root = v := by simp only [pow_zero] at hHi; omega
    subst v
    simp [schedule]
  | succ H ih =>
    simp only [schedule, List.mem_append, List.mem_cons]
    by_cases hLeft : v < root + 2 ^ H
    · exact Or.inl (ih root hLo hLeft)
    · have hHi' : v < root + 2 ^ H + 2 ^ H := by rw [pow_succ] at hHi; omega
      exact Or.inr (Or.inr (ih (root + 2 ^ H) (Nat.le_of_not_gt hLeft) hHi'))

inductive TerrainScore (H : Nat) where
  | input (owner : CutIndex H) (id layer : Nat) (rank : Fin (2 ^ H))
  | output (owner : CutIndex H) (id layer : Nat) (rank : Fin (2 ^ H))

def TerrainScore.producer : TerrainScore H → Job
  | .input i _ _ _ => .cut (base i) i.1.val
  | .output _ _ _ rank => .leaf rank.val

theorem TerrainScore.producer_mem (v : TerrainScore H) : v.producer ∈ schedule 0 H := by
  cases v with
  | input i _ _ _ => exact prepared_cut_mem_schedule i
  | output _ _ _ rank => exact leaf_mem_schedule 0 H rank.val (Nat.zero_le _) (by simpa using rank.isLt)

/-- A cut uses an output from its left interval, and a leaf uses an input
whose owning cut contains the leaf in its right interval. -/
def TerrainScore.RequiredBefore : TerrainScore H → TerrainScore H → Prop
  | .output _ _ _ x, .input i _ _ _ => base i ≤ x.val ∧ x.val < base i + side i
  | .input i _ _ _, .output _ _ _ y => base i + side i ≤ y.val ∧ y.val < base i + 2 * side i
  | _, _ => False

theorem TerrainScore.before_different {a b : TerrainScore H} (h : a.RequiredBefore b) : a.producer ≠ b.producer := by
  cases a <;> cases b <;> simp [TerrainScore.RequiredBefore, TerrainScore.producer] at h ⊢

theorem TerrainScore.before_not_reversed {a b : TerrainScore H} (h : a.RequiredBefore b) :
    ¬ JobsInOrder b.producer a.producer := by
  cases a with
  | input i id l x =>
    cases b with
    | input => exact h.elim
    | output o od ol y =>
      change ¬ ¬ (base i + 2 ^ i.1.val ≤ y.val ∧ y.val < base i + 2 ^ (i.1.val + 1))
      exact not_not.mpr (by simpa only [TerrainScore.RequiredBefore, side, pow_succ, Nat.mul_comm] using h)
  | output o od ol x =>
    cases b with
    | output => exact h.elim
    | input i id l y => exact not_not.mpr h

def TerrainScore.dependencies (depends : TerrainScore H → TerrainScore H → Prop) : ScoreDependencies (TerrainScore H) where
  writes job := {v | v.producer = job}
  predecessors v := {u | depends u v}

theorem TerrainScore.ordered (depends : TerrainScore H → TerrainScore H → Prop)
    (hGeometry : ∀ u v, depends u v → u.RequiredBefore v) :
    (dependencies depends).Ordered ∅ (schedule 0 H) := by
  apply ScoreDependencies.ordered_of_producers _ JobsInOrder _ _ (schedule_jobs_in_order 0 H)
  · intro job hj v hv u hu
    exact Or.inr ⟨u.producer, u.producer_mem, rfl⟩
  · intro job v u hv hu he
    change v.producer = job at hv
    change u.producer = job at he
    exact (before_different (hGeometry u v hu)) (he.trans hv.symm)
  · intro job producer v u hv hu hp hOrder
    change v.producer = job at hv
    change u.producer = producer at hp
    exact before_not_reversed (hGeometry u v hu) (hv.symm ▸ hp.symm ▸ hOrder)

end ConvexLean.AreaTraversal
