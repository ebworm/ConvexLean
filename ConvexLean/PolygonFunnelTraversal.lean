import ConvexLean.PolygonFunnelSequencePivot
import ConvexLean.PolygonGeodesic

/-! Counted traversal of a rooted triangle dual tree. The local funnel step
returns the parent and the two child chains. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal

open Cost (Counted)
open MeetingTree (Tree)
open FunnelSequence (Branches)

noncomputable section

variable {n : ℕ}

/-- The two children enter across the remaining two edges of the triangle. -/
inductive Plan (n : ℕ) where
  | done
  | triangle (next : Fin n) (left right : Plan n)

def Plan.size : Plan n → ℕ
  | .done => 0
  | .triangle _ left right => left.size + right.size + 1

structure State (n : ℕ) where
  distance : Vector ℝ n
  writes : List (Fin n × Fin n)

def State.recordParent (P : Input n) (state : State n) (next via : Fin n) : State n :=
  ⟨state.distance.set next.val (state.distance.get via + euclideanDistance (P.pt via) (P.pt next)) next.isLt,
    (next,via) :: state.writes⟩

abbrev Step (n : ℕ) := State n → Tree n → Fin n → Counted (Option (Branches n))

/-- On success, the new predecessor is stored before either child is visited.
The right child inherits the writes and distances of the left child. -/
def run (P : Input n) (step : Step n) : Plan n → Tree n → State n → Counted (Option (State n))
  | .done, _, state => ⟨some state,8⟩
  | .triangle next left right, chain, state =>
    let selected := step state chain next
    match selected.out with
    | none => ⟨none,selected.steps+64⟩
    | some row =>
      let visitedLeft := run P step left row.left (state.recordParent P next row.via)
      match visitedLeft.out with
      | none => ⟨none,selected.steps+visitedLeft.steps+64⟩
      | some middle =>
        let visitedRight := run P step right row.right middle
        ⟨visitedRight.out,selected.steps+visitedLeft.steps+visitedRight.steps+64⟩

/-- A successful traversal certificate uses a single shared bound on local
steps and records where the actual geometric predecessor theorem is applied. -/
inductive CorrectRun (P : Input n) (step : Step n) (budget : ℕ) (parent : Fin n → Option (Fin n)) :
    Plan n → Tree n → State n → State n → Prop where
  | done {chain state} : CorrectRun P step budget parent .done chain state state
  | triangle {next left right chain state middle final row}
      (selected : (step state chain next).out = some row)
      (hSteps : (step state chain next).steps ≤ budget)
      (hParent : parent next = some row.via)
      (hFresh : next ∉ state.writes.map Prod.fst)
      (correctLeft : CorrectRun P step budget parent left row.left (state.recordParent P next row.via) middle)
      (correctRight : CorrectRun P step budget parent right row.right middle final) :
      CorrectRun P step budget parent (.triangle next left right) chain state final

/-- The absolute step bound includes all parent writes, distance updates and
both subtrees. Every visited triangle contributes one distinct correct write. -/
theorem run_verified {P : Input n} {step : Step n} {budget : ℕ} {parent : Fin n → Option (Fin n)}
    {plan : Plan n} {chain : Tree n} {state final : State n}
    (hRun : CorrectRun P step budget parent plan chain state final)
    (hExisting : ∀ edge ∈ state.writes, parent edge.1 = some edge.2)
    (hDistinct : (state.writes.map Prod.fst).Nodup) :
    (run P step plan chain state).out = some final ∧
      (run P step plan chain state).steps ≤ (budget+72)*plan.size+8 ∧
      final.writes.length = state.writes.length+plan.size ∧
      (∀ edge ∈ final.writes, parent edge.1 = some edge.2) ∧
      (final.writes.map Prod.fst).Nodup := by
  induction hRun with
  | done => exact ⟨rfl,by simp [run,Plan.size],by simp [Plan.size],hExisting,hDistinct⟩
  | @triangle next left right chain state middle final row selected hSteps hParent hFresh _ _ ihLeft ihRight =>
    have hInputRows : ∀ edge ∈ (state.recordParent P next row.via).writes,
        parent edge.1 = some edge.2 := by
      intro edge he
      rcases List.mem_cons.mp he with rfl | he
      · exact hParent
      · exact hExisting edge he
    have hInputDistinct : ((state.recordParent P next row.via).writes.map Prod.fst).Nodup :=
      List.nodup_cons.mpr ⟨hFresh,hDistinct⟩
    obtain ⟨hLeftRun,hLeftCost,hLeftLength,hLeftRows,hLeftDistinct⟩ := ihLeft hInputRows hInputDistinct
    obtain ⟨hRightRun,hRightCost,hRightLength,hRightRows,hRightDistinct⟩ := ihRight hLeftRows hLeftDistinct
    refine ⟨?_,?_,?_,hRightRows,hRightDistinct⟩
    · simp only [run,selected,hLeftRun]
      exact hRightRun
    · simp only [run,selected,hLeftRun,Plan.size,Nat.mul_add]
      omega
    · rw [hRightLength,hLeftLength]
      simp only [State.recordParent,Plan.size,List.length_cons]
      omega

/-- Logarithmic local funnel updates yield an `O(k log n)` bound for `k`
visited triangles. -/
theorem run_log_bound {P : Input n} {step : Step n} {charge : ℕ} {parent : Fin n → Option (Fin n)}
    {plan : Plan n} {chain : Tree n} {state final : State n}
    (hRun : CorrectRun P step ((charge+1840)*(2*n.log2+1)+1608) parent plan chain state final)
    (hExisting : ∀ edge ∈ state.writes, parent edge.1 = some edge.2)
    (hDistinct : (state.writes.map Prod.fst).Nodup) :
    (run P step plan chain state).steps ≤ ((charge+1840)*(2*n.log2+1)+1680)*plan.size+8 :=
  (run_verified hRun hExisting hDistinct).2.1

end

end ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal
