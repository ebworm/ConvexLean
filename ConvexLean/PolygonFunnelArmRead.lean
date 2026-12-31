import ConvexLean.PolygonFunnelRightBinary

/-! Read an internal pivot and its adjacent vertices using three indexed
lookups in the original persistent chain. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence

open scoped List
open BalancedStatus (Balanced size atRank atRank_spec atRank_steps_log)
open MeetingTree (Tree)
open Cost (Counted)

noncomputable section

variable {n : ℕ}

structure ArmCorner (n : ℕ) where
  before : Fin n
  center : Fin n
  after : Fin n

def armCornerAt (chain : Tree n) (rank : ℕ) : Counted (Option (ArmCorner n)) :=
  if rank = 0 then ⟨none,8⟩
  else
    let a := atRank chain (rank-1)
    let v := atRank chain rank
    let b := atRank chain (rank+1)
    let corner := match a.out,v.out,b.out with
      | some prev,some center,some next => some ⟨prev,center,next⟩
      | _,_,_ => none
    ⟨corner,a.steps+v.steps+b.steps+12⟩

theorem armCornerAt_steps {P : Input n} {chain : Tree n} (hChain : Balanced P chain) (rank : ℕ) :
    (armCornerAt chain rank).steps ≤ 144*(size chain).log2+108 := by
  unfold armCornerAt
  split
  · change 8 ≤ 144*(size chain).log2+108
    omega
  · have hA := atRank_steps_log hChain (rank-1)
    have hV := atRank_steps_log hChain rank
    have hB := atRank_steps_log hChain (rank+1)
    dsimp only
    omega

theorem armCornerAt_of_list {P : Input n} {chain : Tree n} (hChain : Balanced P chain)
    {pre post : List (Fin n)} {a v b : Fin n} (hList : chain.lines = pre ++ a :: v :: b :: post) :
    (armCornerAt chain (pre.length+1)).out = some ⟨a,v,b⟩ := by
  unfold armCornerAt
  rw [ite_eq_right (by omega : pre.length+1 ≠ 0)]
  change (match (atRank chain (pre.length+1-1)).out,(atRank chain (pre.length+1)).out,
    (atRank chain (pre.length+1+1)).out with
    | some x,some y,some z => some (⟨x,y,z⟩ : ArmCorner n)
    | _,_,_ => none) = _
  simp only [atRank_spec hChain,hList,Nat.add_sub_cancel,List.getElem?_append_right (Nat.le_refl _),
    List.getElem?_append_right (Nat.le_add_right _ _),List.getElem?_append_right (by omega : pre.length ≤ pre.length+1+1),
    Nat.sub_self,Nat.add_sub_cancel_left,show pre.length+1+1-pre.length = 2 by omega,List.getElem?_cons_zero,
    List.getElem?_cons_succ]

private theorem three_reads_on_list {V : Type*} {xs : List V} {a v b : V}
    (ha : xs[0]? = some a) (hv : xs[1]? = some v) (hb : xs[2]? = some b) :
    ∃ post, xs = a :: v :: b :: post := by
  cases xs with
  | nil => simp at ha
  | cons x xs =>
    cases xs with
    | nil => simp at hv
    | cons y xs =>
      cases xs with
      | nil => simp at hb
      | cons z post =>
        simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.some.injEq] at ha hv hb
        exact ⟨post,by rw [ha,hv,hb]⟩

/-- Any returned neighborhood is genuinely contiguous and the returned
rank is the middle vertex's index. -/
theorem armCornerAt_to_list {P : Input n} {chain : Tree n} (hChain : Balanced P chain)
    {rank : ℕ} {row : ArmCorner n} (hOut : (armCornerAt chain rank).out = some row) :
    ∃ pre post, chain.lines = pre ++ row.before :: row.center :: row.after :: post ∧
      rank = pre.length+1 := by
  by_cases hZero : rank = 0
  · simp [armCornerAt,hZero] at hOut
  have hRead : (match chain.lines[rank-1]?,chain.lines[rank]?,chain.lines[rank+1]? with
      | some a,some v,some b => some (⟨a,v,b⟩ : ArmCorner n)
      | _,_,_ => none) = some row := by
    simpa only [armCornerAt,ite_eq_right hZero,atRank_spec hChain] using hOut
  obtain ⟨a,v,b,ha,hv,hb,hr⟩ :
      ∃ a v b, chain.lines[rank-1]? = some a ∧ chain.lines[rank]? = some v ∧
        chain.lines[rank+1]? = some b ∧ (⟨a,v,b⟩ : ArmCorner n) = row := by
    cases ha : chain.lines[rank-1]? <;> cases hv : chain.lines[rank]? <;> cases hb : chain.lines[rank+1]? <;>
      simp_all
  subst row
  let tail := chain.lines.drop (rank-1)
  have hA : tail[0]? = some a := by simpa [tail,List.getElem?_drop] using ha
  have hV : tail[1]? = some v := by
    simpa only [tail,List.getElem?_drop,show rank-1+1 = rank by omega] using hv
  have hB : tail[2]? = some b := by
    simpa only [tail,List.getElem?_drop,show rank-1+2 = rank+1 by omega] using hb
  obtain ⟨post,hTail⟩ := three_reads_on_list hA hV hB
  let pre := chain.lines.take (rank-1)
  have hLen : rank-1 ≤ chain.lines.length := by
    have hGood : rank-1 < chain.lines.length := List.getElem?_eq_some_iff.mp ha |>.1
    exact hGood.le
  refine ⟨pre,post,?_,?_⟩
  · exact (List.take_append_drop _ _).symm.trans (congrArg (pre ++ ·) hTail)
  · unfold pre
    rw [List.length_take,Nat.min_eq_left hLen]
    omega

end

end ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence
