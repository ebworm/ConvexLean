import ConvexLean.PolygonFunnelSlopeShape
import ConvexLean.PolygonFunnelActualTangent

/-! A signed transition at the actual predecessor identifies its rank
in a projected arm, and the measured binary search returns that rank. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence

open scoped List
open BalancedStatus (Balanced size)
open MeetingTree (Tree neighbors)

noncomputable section

variable {n : ℕ}

/-- A passing test followed by a failing one identifies the transition
vertex among a prefix-closed list of adjacent tests. -/
theorem transition_rank {test : Fin n × Fin n → Bool} {pre post : List (Fin n)} {a v b : Fin n}
    (hPrefix : (neighbors (pre ++ a :: v :: b :: post)).Pairwise fun x y => test y = true → test x = true)
    (hPass : test (a,v) = true) (hFail : test (v,b) = false) :
    (neighbors (pre ++ a :: v :: b :: post)).countP test = pre.length+1 := by
  let front := pre ++ [a]
  have hLast : front.getLast? = some a := by simp [front]
  have hFirst : (v :: b :: post).head? = some v := rfl
  have hJoin : pre ++ a :: v :: b :: post = front ++ v :: b :: post := by simp [front,List.append_assoc]
  rw [hJoin,MeetingTree.neighbors_append_boundary hLast hFirst] at hPrefix ⊢
  change (neighbors front ++ (a,v) :: (v,b) :: neighbors (b :: post)).Pairwise _ at hPrefix
  change (neighbors front ++ (a,v) :: (v,b) :: neighbors (b :: post)).countP test = _
  obtain ⟨_,hRight,hCross⟩ := List.pairwise_append.mp hPrefix
  have hLeftCount : (neighbors front).countP test = (neighbors front).length :=
    List.countP_eq_length.mpr (fun e he => hCross e he (a,v) List.mem_cons_self hPass)
  have hTail := (List.pairwise_cons.mp hRight).2
  have hTailCount : (neighbors (b :: post)).countP test = 0 := by
    apply List.countP_eq_zero.mpr
    intro e he h
    have hWrong := (List.pairwise_cons.mp hTail).1 e he h
    simp [hFail] at hWrong
  simp only [List.countP_append,List.countP_cons,hPass,hFail,ite_true,Bool.false_eq_true,ite_false,
    hLeftCount,hTailCount,MeetingTree.neighbors_length]
  simp [front]

/-- The binary pivot on a projected arm returns the exact rank singled out
by the true incoming and outgoing tangent signs. -/
theorem signed_tangent_pivot_verified (P : Input n) {chain : Tree n} (hChain : Balanced P chain)
    (dir target : Point) (hDir : dir ≠ (0,0)) (charge : ℕ)
    (hOrder : chain.lines.Pairwise fun a b =>
      (directionChart dir (P.pt a)).1 < (directionChart dir (P.pt b)).1)
    (hAhead : ∀ u ∈ chain.lines, (directionChart dir (P.pt u)).1 ≤ (directionChart dir target).1)
    (hTurns : ∀ a v b, [a,v,b] <:+: chain.lines → orient (P.pt a) (P.pt v) (P.pt b) ≤ 0)
    {pre post : List (Fin n)} {a v b : Fin n} (hList : chain.lines = pre ++ a :: v :: b :: post)
    (hIncoming : orient (P.pt a) (P.pt v) target < 0)
    (hOutgoing : 0 < orient (P.pt v) (P.pt b) target) :
    let query := pivotRank (orientationPivotTest P target) charge chain
    query.out = pre.length+1 ∧ (chain.lines.drop query.out).head? = some v ∧
      query.steps ≤ (charge+48) * (2 * (size chain).log2+1)+8 := by
  let test := orientationPivotTest P target
  have hPrefix := orientation_test_prefix_of_projected_turns P dir target hDir hOrder hAhead hTurns
  have hSearch := pivotRank_correct hChain test charge hPrefix
  have hPass : test (a,v) = true := by simp [test,orientationPivotTest,hIncoming]
  have hFail : test (v,b) = false := by simp [test,orientationPivotTest,not_lt_of_ge hOutgoing.le]
  rw [hList] at hPrefix hSearch
  have hRank := hSearch.trans (transition_rank hPrefix hPass hFail)
  refine ⟨hRank,?_,pivotRank_steps_log hChain test charge⟩
  rw [hRank,hList]
  simp [List.drop_append]

end

end ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence
