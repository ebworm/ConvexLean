import ConvexLean.PolygonFunnelFanAfter
import ConvexLean.PolygonFunnelWindowApply

/-! One gain or loss changes one leaf of the visible fan and returns
the two neighboring vertices whose loss slots can be affected. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)
open BalancedStatus (Balanced size rank atRank insertAt eraseAt)
open MeetingTree (Tree)

noncomputable section

variable {n : ℕ} {P : Input n}

def movingFanComparisonBefore (P : Input n) (e : Fin n × Fin n) (t : ℝ) (u v : Fin n) : Counted Bool :=
  let cu := sideEndpointClass e u
  let cv := sideEndpointClass e v
  let p := P.pt e.1
  let q := P.pt e.2
  let atTime := orient (sideParameterPoint p q t) (P.pt u) (P.pt v)
  let rate := orient p (P.pt u) (P.pt v)-orient q (P.pt u) (P.pt v)
  if cu = 1 ∧ cv = 1 then
    ⟨decide (0 < atTime ∨ atTime = 0 ∧ 0 < rate),64⟩
  else ⟨decide (cu < cv),64⟩

structure FanEdit (n : ℕ) where
  tree : Tree n
  previous : Option (Fin n)
  next : Option (Fin n)

def editVisibleFan (P : Input n) (tree : Tree n) (v : Fin n) (insert : Bool) (test : Fin n → Bool) :
    Counted (FanEdit n) :=
  let index := rank test 64 tree
  let previous := if index.out = 0 then (⟨none,8⟩ : Counted (Option (Fin n))) else atRank tree (index.out-1)
  let next := atRank tree (if insert then index.out else index.out+1)
  let edited := if insert then insertAt P v tree index.out else eraseAt P tree index.out
  ⟨⟨edited.out,previous.out,next.out⟩,index.steps+previous.steps+next.steps+edited.steps+16⟩

theorem visibleFan_rank_of_member {tree : Tree n} {key : Fin n → ℕ ×ₗ ℝ} {v : Fin n} {test : Fin n → Bool}
    (h : Balanced P tree) (hOrder : tree.lines.Pairwise fun u w => key u < key w) (hv : v ∈ tree.lines)
    (hTest : ∀ u ∈ tree.lines, test u = true ↔ key u < key v) :
    (rank test 64 tree).out < size tree ∧ tree.lines[(rank test 64 tree).out]? = some v := by
  have hPrefix : tree.lines.Pairwise fun u w => test w = true → test u = true := by
    apply List.Pairwise.imp_of_mem _ hOrder
    intro u w hu hw hLt hPassing
    exact (hTest u hu).mpr (hLt.trans ((hTest w hw).mp hPassing))
  obtain ⟨before,after,hSplit⟩ := List.append_of_mem hv
  have hOrder' := hOrder
  rw [hSplit] at hOrder'
  obtain ⟨_,hTail,hCross⟩ := List.pairwise_append.mp hOrder'
  have hAll (u : Fin n) (hu : u ∈ before) : test u = true :=
    (hTest u (hSplit.symm ▸ List.mem_append_left _ hu)).mpr (hCross u hu v List.mem_cons_self)
  have hNone (u : Fin n) (hu : u ∈ after) : ¬ test u = true :=
    fun he => ((List.pairwise_cons.mp hTail).1 u hu).not_gt ((hTest u
      (hSplit.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hu))).mp he)
  have hV : test v = false := Bool.eq_false_iff.mpr (fun he => lt_irrefl _ ((hTest v hv).mp he))
  have hRank : (rank test 64 tree).out = before.length := by
    rw [BalancedStatus.rank_spec h test 64 hPrefix,hSplit,List.countP_append,List.countP_cons,hV,
      List.countP_eq_length.mpr hAll,List.countP_eq_zero.mpr hNone]
    simp
  constructor
  · rw [hRank,h.size_eq,hSplit]
    simp
  · rw [hRank,hSplit,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl

theorem editVisibleFan_verified {tree : Tree n} {v : Fin n} (insert : Bool) (test : Fin n → Bool)
    (key : Fin n → ℕ ×ₗ ℝ) (h : Balanced P tree) (hOrder : tree.lines.Pairwise fun u w => key u < key w)
    (hTest : ∀ u ∈ tree.lines, test u = true ↔ key u < key v)
    (hMember : if insert then v ∉ tree.lines else v ∈ tree.lines) :
    let result := editVisibleFan P tree v insert test
    let index := tree.lines.countP test
    Balanced P result.out.tree ∧
    result.out.tree.lines = (if insert then tree.lines.insertIdx index v else tree.lines.eraseIdx index) ∧
    result.out.previous = (if index = 0 then none else tree.lines[index-1]?) ∧
    result.out.next = tree.lines[if insert then index else index+1]? ∧
    result.steps ≤ 800*(size tree).log2+504 := by
  have hPrefix : tree.lines.Pairwise fun u w => test w = true → test u = true := by
    apply List.Pairwise.imp_of_mem _ hOrder
    intro u w hu hw hLt hPassing
    exact (hTest u hu).mpr (hLt.trans ((hTest w hw).mp hPassing))
  have hRank := BalancedStatus.rank_spec h test 64 hPrefix
  have hRankSteps := BalancedStatus.rank_steps_log h test 64
  have hLeftSteps := BalancedStatus.atRank_steps_log h ((rank test 64 tree).out-1)
  have hRightSteps := BalancedStatus.atRank_steps_log h (if insert then (rank test 64 tree).out else (rank test 64 tree).out+1)
  have hEdits : (if insert then insertAt P v tree (rank test 64 tree).out else eraseAt P tree (rank test 64 tree).out).steps ≤
      512*(size tree).log2+320 := by
    cases insert
    · exact BalancedStatus.eraseAt_steps_log h _
    · exact BalancedStatus.insertAt_steps_log h _
  have hFirst : Balanced P (editVisibleFan P tree v insert test).out.tree ∧
      (editVisibleFan P tree v insert test).out.tree.lines =
        (if insert then tree.lines.insertIdx (tree.lines.countP test) v else tree.lines.eraseIdx (tree.lines.countP test)) := by
    cases insert
    · obtain ⟨hBound,_⟩ := visibleFan_rank_of_member h hOrder hMember hTest
      obtain ⟨hValid,hLines,_,_⟩ := BalancedStatus.eraseAt_spec h _ hBound
      exact ⟨hValid,hLines.trans (congrArg (tree.lines.eraseIdx ·) hRank)⟩
    · have hi : (rank test 64 tree).out ≤ size tree := by rw [hRank,h.size_eq]; exact List.countP_le_length
      obtain ⟨hValid,hLines,_,_⟩ := BalancedStatus.insertAt_spec (u := v) h _ hi
      exact ⟨hValid,hLines.trans (congrArg (tree.lines.insertIdx · v) hRank)⟩
  refine ⟨hFirst.1,hFirst.2,?_,?_,?_⟩
  · by_cases hZero : (rank test 64 tree).out = 0
    · simp only [editVisibleFan,ite_eq_left hZero,← hRank]
    · simp only [editVisibleFan,ite_eq_right hZero,BalancedStatus.atRank_spec h,← hRank]
  · simp only [editVisibleFan,BalancedStatus.atRank_spec h,hRank]
  · simp only [Nat.add_mul,Nat.mul_add] at hRankSteps
    by_cases hZero : (rank test 64 tree).out = 0
    · simp only [editVisibleFan,ite_eq_left hZero]
      omega
    · simp only [editVisibleFan,ite_eq_right hZero]
      omega

end

end ConvexLean.PolygonVisibility.ParentJournal
