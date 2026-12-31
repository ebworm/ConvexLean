import ConvexLean.PolygonMonotoneStatusGeometry
import ConvexLean.StatusEvents

/-! The measured sweep status inserts, removes and queries lower polygon edges. -/

namespace ConvexLean.PolygonVisibility.MonotoneStatus

open Cost (Counted)
open BalancedStatus (Balanced size rank insertAt eraseAt atRank)
open MeetingTree (Tree)
noncomputable section

variable {n : ℕ} {P : Input n}

def Ordered (P : Input n) (next : Fin n → Fin n) (x : ℝ) (tree : Tree n) : Prop :=
  tree.lines.Pairwise fun e f => lowerHeight P next e x < lowerHeight P next f x

def below (P : Input n) (next : Fin n → Fin n) (x y : ℝ) (e : Fin n) : Bool :=
  decide (lowerHeight P next e x < y)

theorem below_prefix {next : Fin n → Fin n} {x y : ℝ} {tree : Tree n} (hOrder : Ordered P next x tree) :
    tree.lines.Pairwise (fun e f => below P next x y f = true → below P next x y e = true) :=
  hOrder.imp fun he hf => decide_eq_true (he.trans (of_decide_eq_true hf))

def insert (P : Input n) (next : Fin n → Fin n) (x : ℝ) (e : Fin n) (tree : Tree n) : Counted (Tree n) :=
  let target := rank (below P next x (lowerHeight P next e x)) 32 tree
  let updated := insertAt P e tree target.out
  ⟨updated.out, target.steps + updated.steps + 28⟩

def erase (P : Input n) (next : Fin n → Fin n) (x : ℝ) (e : Fin n) (tree : Tree n) : Counted (Tree n) :=
  let target := rank (below P next x (lowerHeight P next e x)) 32 tree
  let updated := eraseAt P tree target.out
  ⟨updated.out, target.steps + updated.steps + 28⟩

def findBelow (P : Input n) (next : Fin n → Fin n) (x y : ℝ) (tree : Tree n) : Counted (Option (Fin n)) :=
  let target := rank (below P next x y) 32 tree
  if target.out = 0 then ⟨none, target.steps + 8⟩ else
    let selected := atRank tree (target.out - 1)
    ⟨selected.out, target.steps + selected.steps + 8⟩

theorem insert_verified {next : Fin n → Fin n} {x : ℝ} {e : Fin n} {tree : Tree n}
    (hBal : Balanced P tree) (hOrder : Ordered P next x tree)
    (hNe : ∀ f ∈ tree.lines, lowerHeight P next e x ≠ lowerHeight P next f x) :
    let result := insert P next x e tree
    Balanced P result.out ∧ Ordered P next x result.out ∧
    (∀ f, f ∈ result.out.lines ↔ f = e ∨ f ∈ tree.lines) ∧ result.steps ≤ 640 * (size tree).log2 + 420 := by
  let test := below P next x (lowerHeight P next e x)
  have hPrefix := below_prefix (y := lowerHeight P next e x) hOrder
  have hRank := BalancedStatus.rank_spec hBal test 32 hPrefix
  have hCount : tree.lines.countP test ≤ tree.lines.length := List.countP_le_length
  have hIndex : (rank test 32 tree).out ≤ size tree := by rw [hRank, hBal.size_eq]; exact hCount
  obtain ⟨hNew, hList, _, _⟩ := BalancedStatus.insertAt_spec (u := e) hBal _ hIndex
  have hList' : (insert P next x e tree).out.lines = tree.lines.insertIdx (tree.lines.countP test) e := by
    change (insertAt P e tree (rank test 32 tree).out).out.lines = _
    rw [hList, hRank]
  refine ⟨hNew, ?_, ?_, ?_⟩
  · unfold Ordered
    rw [hList']
    apply StatusEvents.ordered_insert_at_count test hOrder hPrefix (fun _ _ he => of_decide_eq_true he)
    intro f hf ht
    exact lt_of_le_of_ne (le_of_not_gt fun h => ht (decide_eq_true h)) (hNe f hf)
  · intro f
    rw [hList', List.mem_insertIdx hCount]
  · have hSearch := BalancedStatus.rank_steps_log hBal test 32
    have hEdit := BalancedStatus.insertAt_steps_log (u := e) hBal (rank test 32 tree).out
    change (rank test 32 tree).steps + (insertAt P e tree (rank test 32 tree).out).steps + 28 ≤ _
    simp only [Nat.add_mul, Nat.mul_add] at hSearch
    omega

theorem erase_verified {next : Fin n → Fin n} {x : ℝ} {e : Fin n} {tree : Tree n}
    (hBal : Balanced P tree) (hOrder : Ordered P next x tree) (he : e ∈ tree.lines) :
    let result := erase P next x e tree
    Balanced P result.out ∧ Ordered P next x result.out ∧
    (∀ f, f ∈ result.out.lines ↔ f ≠ e ∧ f ∈ tree.lines) ∧ result.steps ≤ 640 * (size tree).log2 + 420 := by
  let test := below P next x (lowerHeight P next e x)
  obtain ⟨pre, post, hSplit⟩ := List.append_of_mem he
  have hOrder' : (pre ++ e :: post).Pairwise (fun a b => lowerHeight P next a x < lowerHeight P next b x) := hSplit ▸ hOrder
  obtain ⟨hPre, hTail, hAcross⟩ := List.pairwise_append.mp hOrder'
  obtain ⟨hRight, hPost⟩ := List.pairwise_cons.mp hTail
  have hFirst : ∀ f ∈ pre, test f = true := fun f hf => decide_eq_true (hAcross f hf e List.mem_cons_self)
  have hLater : ∀ f ∈ post, ¬ test f = true := fun f hf ht => (hRight f hf).not_gt (of_decide_eq_true ht)
  have hSelf : test e = false := decide_eq_false (lt_irrefl _)
  have hRank : (rank test 32 tree).out = pre.length := by
    rw [BalancedStatus.rank_spec hBal test 32 (below_prefix hOrder), hSplit, List.countP_append,
      List.countP_cons, hSelf, List.countP_eq_length.mpr hFirst, List.countP_eq_zero.mpr hLater]
    simp
  have hIndex : (rank test 32 tree).out < size tree := by rw [hRank, hBal.size_eq, hSplit]; simp
  obtain ⟨hNew, hList, _, _⟩ := BalancedStatus.eraseAt_spec hBal _ hIndex
  have hList' : (erase P next x e tree).out.lines = pre ++ post := by
    change (eraseAt P tree (rank test 32 tree).out).out.lines = _
    rw [hList, hRank, hSplit, List.eraseIdx_append_of_length_le le_rfl, Nat.sub_self]
    rfl
  refine ⟨hNew, ?_, ?_, ?_⟩
  · unfold Ordered
    rw [hList', List.pairwise_append]
    exact ⟨hPre, hPost, fun a ha b hb => hAcross a ha b (List.mem_cons_of_mem _ hb)⟩
  · intro f
    rw [hList', hSplit, List.mem_append, List.mem_append, List.mem_cons]
    refine ⟨?_, fun ⟨hne, hm⟩ => hm.elim Or.inl (fun h => Or.inr (h.resolve_left hne))⟩
    rintro (hPre | hPost)
    · exact ⟨fun h => (hAcross _ hPre _ List.mem_cons_self).ne (congrArg (fun i => lowerHeight P next i x) h), Or.inl hPre⟩
    · exact ⟨fun h => (hRight _ hPost).ne (congrArg (fun i => lowerHeight P next i x) h.symm), Or.inr (Or.inr hPost)⟩
  · have hSearch := BalancedStatus.rank_steps_log hBal test 32
    have hEdit := BalancedStatus.eraseAt_steps_log hBal (rank test 32 tree).out
    change (rank test 32 tree).steps + (eraseAt P tree (rank test 32 tree).out).steps + 28 ≤ _
    simp only [Nat.add_mul, Nat.mul_add] at hSearch
    omega

theorem findBelow_steps (P : Input n) (next : Fin n → Fin n) (x y : ℝ) (tree : Tree n) (h : Balanced P tree) :
    (findBelow P next x y tree).steps ≤ 176 * (size tree).log2 + 112 := by
  let test := below P next x y
  have hRank := BalancedStatus.rank_steps_log h test 32
  simp only [show 32 + 32 = 64 by decide, Nat.mul_add] at hRank
  by_cases hz : (rank (below P next x y) 32 tree).out = 0
  · simp only [findBelow, ite_eq_left hz]
    change (rank test 32 tree).steps + 8 ≤ _
    omega
  · have hRead := BalancedStatus.atRank_steps_log h ((rank test 32 tree).out - 1)
    simp only [findBelow, ite_eq_right hz]
    change (rank test 32 tree).steps + (atRank tree ((rank test 32 tree).out - 1)).steps + 8 ≤ _
    omega

theorem findBelow_verified {next : Fin n → Fin n} {x y : ℝ} {tree : Tree n}
    (hBal : Balanced P tree) (hOrder : Ordered P next x tree)
    {e : Fin n} (he : e ∈ tree.lines) (hBelow : lowerHeight P next e x < y)
    (hMax : ∀ f ∈ tree.lines, lowerHeight P next f x < y → lowerHeight P next f x ≤ lowerHeight P next e x) :
    (findBelow P next x y tree).out = some e := by
  let test := below P next x y
  obtain ⟨pre, post, hSplit⟩ := List.append_of_mem he
  have hOrder' : (pre ++ e :: post).Pairwise (fun a b => lowerHeight P next a x < lowerHeight P next b x) := hSplit ▸ hOrder
  have hAcross := (List.pairwise_append.mp hOrder').2.2
  have hRight := (List.pairwise_cons.mp (List.pairwise_append.mp hOrder').2.1).1
  have hFirst : ∀ f ∈ pre, test f = true := fun f hf => decide_eq_true ((hAcross f hf e List.mem_cons_self).trans hBelow)
  have hLater : ∀ f ∈ post, ¬ test f = true := by
    intro f hf ht
    have hMem : f ∈ tree.lines := hSplit.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hf)
    exact (hRight f hf).not_ge (hMax f hMem (of_decide_eq_true ht))
  have hSelf : test e = true := decide_eq_true hBelow
  have hRank : (rank test 32 tree).out = pre.length + 1 := by
    rw [BalancedStatus.rank_spec hBal test 32 (below_prefix hOrder), hSplit, List.countP_append,
      List.countP_cons, hSelf, List.countP_eq_length.mpr hFirst, List.countP_eq_zero.mpr hLater]
    simp
  change (rank (below P next x y) 32 tree).out = pre.length + 1 at hRank
  simp only [findBelow, hRank, ite_eq_right (by omega : pre.length + 1 ≠ 0), Nat.add_sub_cancel]
  rw [BalancedStatus.atRank_spec hBal, hSplit, List.getElem?_append_right le_rfl, Nat.sub_self]
  rfl

end
end ConvexLean.PolygonVisibility.MonotoneStatus
