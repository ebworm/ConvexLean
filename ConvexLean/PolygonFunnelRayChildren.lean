import ConvexLean.PolygonFunnelWindowCandidate
import ConvexLean.StatusEvents

/-! Store the current children of a blocker by their fixed outgoing ray
directions. Searching or editing the balanced tree uses logarithmic time. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open BalancedStatus (Balanced size rank atRank insertAt eraseAt)
open Cost (Counted)
open MeetingTree (Tree)

noncomputable section

variable {n : ℕ} {P : Input n}

abbrev RayDirectionKey := ℕ ×ₗ WithTop (WithBot ℝ)

def childRayKey (P : Input n) (blocker target : Fin n) : RayDirectionKey :=
  toLex (Directions.half P (target,blocker),((slope (P.pt target) (P.pt blocker) : WithBot ℝ) : WithTop (WithBot ℝ)))

theorem childRayKey_injective (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun u => (P.pt u).1) (a : Fin n) :
    Set.InjOn (childRayKey P a) ({a}ᶜ : Set (Fin n)) := by
  intro u hu v hv hEq
  by_contra hNe
  have hU : u ≠ a := hu
  have hV : v ≠ a := hv
  have hSlope : slope (P.pt u) (P.pt a) = slope (P.pt v) (P.pt a) := by
    simpa [childRayKey] using congrArg (fun k : RayDirectionKey => (ofLex k).2) hEq
  have hDX₁ : (P.pt a).1-(P.pt u).1 ≠ 0 := sub_ne_zero.mpr (fun h => hU (hX h).symm)
  have hDX₂ : (P.pt a).1-(P.pt v).1 ≠ 0 := sub_ne_zero.mpr (fun h => hV (hX h).symm)
  unfold slope at hSlope
  have hProduct := (div_eq_div_iff hDX₁ hDX₂).mp hSlope
  have hLine : orient (P.pt u) (P.pt v) (P.pt a) = 0 := by
    unfold orient
    linear_combination -hProduct
  rcases vertex_or_endpoint hGP hNe hLine with h | h
  · exact hU h.symm
  · exact hV h.symm

def RayChildrenOrdered (P : Input n) (blocker : Fin n) (tree : Tree n) : Prop :=
  tree.lines.Pairwise fun u v => childRayKey P blocker u < childRayKey P blocker v

private def beforeRayKey (P : Input n) (blocker : Fin n) (limit : RayDirectionKey) (target : Fin n) : Bool :=
  decide (childRayKey P blocker target < limit)

private def throughRayKey (P : Input n) (blocker : Fin n) (limit : RayDirectionKey) (target : Fin n) : Bool :=
  decide (childRayKey P blocker target ≤ limit)

private theorem beforeRayKey_prefix {a : Fin n} {tree : Tree n} (h : RayChildrenOrdered P a tree)
    (limit : RayDirectionKey) : tree.lines.Pairwise fun u v =>
      beforeRayKey P a limit v = true → beforeRayKey P a limit u = true :=
  h.imp fun hOrder hPass => decide_eq_true (hOrder.trans (of_decide_eq_true hPass))

private theorem throughRayKey_prefix {a : Fin n} {tree : Tree n} (h : RayChildrenOrdered P a tree)
    (limit : RayDirectionKey) : tree.lines.Pairwise fun u v =>
      throughRayKey P a limit v = true → throughRayKey P a limit u = true :=
  h.imp fun hOrder hPass => decide_eq_true (hOrder.le.trans (of_decide_eq_true hPass))

private theorem at_prefix_count {α : Type} (test : α → Bool) {xs : List α}
    (h : xs.Pairwise fun u v => test v = true → test u = true) :
    xs[xs.countP test]? = xs.find? fun u => !test u := by
  induction xs with
  | nil => rfl
  | cons u xs ih =>
    obtain ⟨hHead,hTail⟩ := List.pairwise_cons.mp h
    by_cases hTest : test u = true
    · simp [hTest,ih hTail]
    · have hCount : xs.countP test = 0 := List.countP_eq_zero.mpr fun v hv hvTrue => hTest (hHead v hv hvTrue)
      have hFalse := Bool.eq_false_iff.mpr hTest
      simp [hFalse,hCount]

/-- Clockwise and counterclockwise queries use a strict cutoff. The
cutoff may use an infinite slope to delimit a whole half-turn. -/
def firstChildRayAfter (P : Input n) (a : Fin n) (limit : RayDirectionKey) (tree : Tree n) :
    Counted (Option (Fin n)) :=
  let index := rank (throughRayKey P a limit) 32 tree
  let result := atRank tree index.out
  ⟨result.out,index.steps + result.steps + 8⟩

def lastChildRayBefore (P : Input n) (a : Fin n) (limit : RayDirectionKey) (tree : Tree n) :
    Counted (Option (Fin n)) :=
  let index := rank (beforeRayKey P a limit) 32 tree
  if index.out = 0 then ⟨none,index.steps + 8⟩ else
    let result := atRank tree (index.out-1)
    ⟨result.out,index.steps + result.steps + 8⟩

theorem firstChildRayAfter_verified {a : Fin n} {tree : Tree n} (h : Balanced P tree)
    (hOrder : RayChildrenOrdered P a tree) (limit : RayDirectionKey) :
    (firstChildRayAfter P a limit tree).out = tree.lines.find? (fun u => decide (limit < childRayKey P a u)) ∧
    (firstChildRayAfter P a limit tree).steps ≤ 176 * (size tree).log2 + 112 := by
  let test := throughRayKey P a limit
  have hRank := BalancedStatus.rank_spec h test 32 (throughRayKey_prefix hOrder limit)
  have hSearch := BalancedStatus.rank_steps_log h test 32
  have hRead := BalancedStatus.atRank_steps_log h (rank test 32 tree).out
  constructor
  · change (atRank tree (rank test 32 tree).out).out = _
    rw [BalancedStatus.atRank_spec h,hRank,at_prefix_count test (throughRayKey_prefix hOrder limit)]
    congr 1
    funext u
    by_cases hLe : childRayKey P a u ≤ limit
    · simp [test,throughRayKey,hLe,hLe.not_gt]
    · simp [test,throughRayKey,hLe,lt_of_not_ge hLe]
  · change (rank test 32 tree).steps + (atRank tree (rank test 32 tree).out).steps + 8 ≤ _
    simp only [Nat.add_mul,Nat.mul_add] at hSearch
    omega

theorem lastChildRayBefore_verified {a : Fin n} {tree : Tree n} (h : Balanced P tree)
    (hOrder : RayChildrenOrdered P a tree) (limit : RayDirectionKey) :
    (lastChildRayBefore P a limit tree).out =
      (tree.lines.filter (beforeRayKey P a limit)).getLast? ∧
    (lastChildRayBefore P a limit tree).steps ≤ 176 * (size tree).log2 + 112 := by
  let test := beforeRayKey P a limit
  have hPrefix := beforeRayKey_prefix hOrder limit
  have hRank := BalancedStatus.rank_spec h test 32 hPrefix
  have hSearch := BalancedStatus.rank_steps_log h test 32
  have hRead := BalancedStatus.atRank_steps_log h ((rank test 32 tree).out-1)
  have hLast (xs : List (Fin n))
      (hOrdered : xs.Pairwise fun u v => test v = true → test u = true) :
      (if xs.countP test = 0 then none else xs[xs.countP test-1]?) = (xs.filter test).getLast? := by
    induction xs with
    | nil => rfl
    | cons u xs ih =>
      obtain ⟨hHead,hTail⟩ := List.pairwise_cons.mp hOrdered
      by_cases hT : test u = true
      · have hTailLast := ih hTail
        by_cases hZero : xs.countP test = 0
        · have hEmpty : xs.filter test = [] := List.length_eq_zero_iff.mp (by rwa [← List.countP_eq_length_filter])
          simp [hT,hZero,hEmpty]
        · have hNonempty : xs.filter test ≠ [] := by
            intro he
            apply hZero
            rw [List.countP_eq_length_filter,he]
            rfl
          obtain ⟨last,rest,hFilter⟩ := List.exists_cons_of_ne_nil hNonempty
          have hIndex : xs.countP test+1-1 = (xs.countP test-1)+1 := by omega
          rw [ite_eq_right hZero,hFilter] at hTailLast
          simp only [List.countP_cons,hT,ite_true,List.filter_cons_of_pos hT,hFilter,List.getLast?_cons_cons]
          rw [ite_eq_right (by omega : xs.countP test+1 ≠ 0),hIndex,List.getElem?_cons_succ]
          exact hTailLast
      · have hFalse := Bool.eq_false_iff.mpr hT
        have hZero : xs.countP test = 0 := List.countP_eq_zero.mpr fun v hv ht => hT (hHead v hv ht)
        have hEmpty : xs.filter test = [] := List.length_eq_zero_iff.mp (by rwa [← List.countP_eq_length_filter])
        simp [hFalse,hZero,hEmpty]
  constructor
  · by_cases hZero : (rank (beforeRayKey P a limit) 32 tree).out = 0
    · simp only [lastChildRayBefore,ite_eq_left hZero]
      have he : (rank test 32 tree).out = 0 := hZero
      simpa only [← hRank,ite_eq_left he] using hLast tree.lines hPrefix
    · simp only [lastChildRayBefore,ite_eq_right hZero]
      rw [BalancedStatus.atRank_spec h]
      have he : (rank test 32 tree).out ≠ 0 := hZero
      simpa only [← hRank,ite_eq_right he] using hLast tree.lines hPrefix
  · simp only [Nat.add_mul,Nat.mul_add] at hSearch
    by_cases hZero : (rank (beforeRayKey P a limit) 32 tree).out = 0
    · simp only [lastChildRayBefore,ite_eq_left hZero]
      change (rank test 32 tree).steps+8 ≤ _
      omega
    · simp only [lastChildRayBefore,ite_eq_right hZero]
      change (rank test 32 tree).steps+(atRank tree ((rank test 32 tree).out-1)).steps+8 ≤ _
      omega

end

end ConvexLean.PolygonVisibility.ParentJournal
