import ConvexLean.AreaPreparedPlan

/-! Sum the actual nonuniform leaf and cut work on the chronological
schedule. In particular, sparse port storage need only be paid once
per cut and score layer. -/

namespace ConvexLean.AreaTraversal

open Cost (Counted)

def jobFee (leaf : Nat → Nat) (cut : Nat → Nat → Nat) : Job → Nat
  | .leaf v => leaf v
  | .cut b h => cut b h + 12

theorem run_steps_jobFees {State : Type*} (leaves : Nat → State → Counted State)
    (cuts : Nat → Nat → State → Counted State) (base H : Nat) (s : State)
    (leafFee : Nat → Nat) (cutFee : Nat → Nat → Nat)
    (hLeaf : ∀ v, .leaf v ∈ schedule base H → ∀ st, (leaves v st).steps ≤ leafFee v)
    (hCut : ∀ b h, .cut b h ∈ schedule base H → ∀ st, (cuts b h st).steps ≤ cutFee b h) :
    (run leaves cuts base H s).steps ≤ ((schedule base H).map (jobFee leafFee cutFee)).sum := by
  induction H generalizing base s with
  | zero => simpa [run, schedule, jobFee] using hLeaf base (by simp [schedule]) s
  | succ H ih =>
    let left := run leaves cuts base H s
    let crossing := cuts base H left.out
    let right := run leaves cuts (base + 2 ^ H) H crossing.out
    have hL : left.steps ≤ ((schedule base H).map (jobFee leafFee cutFee)).sum :=
      ih base s (fun v hv => hLeaf v (List.mem_append_left _ hv))
        (fun b h hh => hCut b h (List.mem_append_left _ hh))
    have hR : right.steps ≤ ((schedule (base + 2 ^ H) H).map (jobFee leafFee cutFee)).sum :=
      ih (base + 2 ^ H) crossing.out
        (fun v hv => hLeaf v (List.mem_append_right _ (List.mem_cons_of_mem _ hv)))
        (fun b h hh => hCut b h (List.mem_append_right _ (List.mem_cons_of_mem _ hh)))
    have hC : crossing.steps ≤ cutFee base H := hCut base H (List.mem_append_right _ List.mem_cons_self) left.out
    let L := ((schedule base H).map (jobFee leafFee cutFee)).sum
    let R := ((schedule (base + 2 ^ H) H).map (jobFee leafFee cutFee)).sum
    change left.steps + crossing.steps + right.steps + 12 ≤ _
    simp only [schedule, List.map_append, List.sum_append, List.map_cons, List.sum_cons, jobFee]
    change left.steps + crossing.steps + right.steps + 12 ≤ L + (cutFee base H + 12 + R)
    calc
      _ ≤ L + cutFee base H + R + 12 := Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hL hC) hR) _
      _ = _ := by ac_rfl

end ConvexLean.AreaTraversal

namespace ConvexLean.AreaRecurrence

open Cost (Counted)
open AreaTraversal (schedule jobFee)

theorem runAnchor_jobFees {n : Nat} {State : Type*} (H : Nat) (setup : Counted (BisectionProgram State n))
    (leafFee : Nat → Nat) (cutFee : Nat → Nat → Nat) (F : Nat)
    (hLeaf : ∀ v, .leaf v ∈ schedule 0 H → ∀ st, (setup.out.leaf v st).steps ≤ leafFee v)
    (hCut : ∀ b h, .cut b h ∈ schedule 0 H → ∀ st, (setup.out.cut b h st).steps ≤ cutFee b h)
    (hFinish : ∀ st, (setup.out.finish st).steps ≤ F) :
    (runAnchor H setup).steps ≤ setup.steps + ((schedule 0 H).map (jobFee leafFee cutFee)).sum + F + 8 :=
  Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add_left (AreaTraversal.run_steps_jobFees setup.out.leaf setup.out.cut 0 H
      setup.out.initial leafFee cutFee hLeaf hCut) _) (hFinish _)) 8

end ConvexLean.AreaRecurrence
