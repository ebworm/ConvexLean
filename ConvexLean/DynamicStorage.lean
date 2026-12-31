import ConvexLean.DriverInvariant

/-! The active cache tree and pending activations have a simultaneous linear
    size bound at every verified driver state. -/
namespace ConvexLean.DynamicStorage

open MeetingTree (Tree)
open BalancedStatus (Balanced height size)
open DynamicSweep (Activation Invariant Machine)
open ChainReplacement (Layer)

variable {n : ℕ}

def treeNodes : Tree n → ℕ
  | .nil => 0
  | .leaf _ => 1
  | .branch l r _ => treeNodes l + treeNodes r + 1

private theorem liveTree_exact {P : Input n} {t : Tree n} (ht : Balanced P t) (hPos : 0 < BalancedStatus.height t) :
    treeNodes t + 1 = 2*size t := by
  induction ht with
  | nil => simp at hPos
  | leaf u => rfl
  | @join a b ha hb hA hB _ _ ihA ihB =>
    have hNodesA := ihA hA
    have hNodesB := ihB hB
    change treeNodes a + treeNodes b + 1 + 1 = 2*(size a + size b)
    omega

theorem balanced_treeNodes {P : Input n} {t : Tree n} (ht : Balanced P t) : treeNodes t ≤ 2*size t := by
  by_cases h : BalancedStatus.height t = 0
  · rw [ht.height_zero.mp h]
    simp [treeNodes]
  · have := liveTree_exact ht (Nat.pos_of_ne_zero h)
    omega

/-- An inactive and an active record cannot represent the same input vertex. -/
theorem live_vertices {P : Input n} {A : Finset (Fin n)} {t : Layer n} {s : Machine n} (inv : Invariant P A t s) :
    s.pending.length + size s.status.active ≤ n := by
  let vertices := s.pending.map Activation.vertex ++ s.status.active.lines
  have hUnique : vertices.Nodup := by
    refine List.nodup_append.mpr ⟨inv.waiting_nodup, inv.nodup, ?_⟩
    intro u hu v hv hEq
    subst v
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
    exact (inv.waiting_disjoint a ha).1 hv
  have hLen := vertices.toFinset.card_le_univ
  rw [List.toFinset_card_of_nodup hUnique, Fintype.card_fin] at hLen
  simpa only [vertices, List.length_append, List.length_map, inv.balanced.size_eq] using hLen

/-- Tree nodes, pending records, and the fixed answer cells at a driver state. -/
def liveObjects (s : Machine n) : ℕ := treeNodes s.status.active + s.pending.length + n

theorem liveObjects_linear {P : Input n} {A : Finset (Fin n)} {t : Layer n} {s : Machine n} (inv : Invariant P A t s) :
    liveObjects s ≤ 3*n := by
  have hNodes := balanced_treeNodes inv.balanced
  have hLive := live_vertices inv
  unfold liveObjects
  omega

end ConvexLean.DynamicStorage
