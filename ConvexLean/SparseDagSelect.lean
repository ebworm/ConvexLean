import ConvexLean.DagReverse

/-! Select a reachable marked node for every vertex in a numbered DAG.
    The same counted pass can run in either orientation. -/

namespace ConvexLean.DagDP.Indexed

open Cost (Counted)
open PathRepresentation (Walk)

variable {n : ℕ}

def endpoint (D : Indexed n) (marked : Fin n → Bool) (u : Fin n) (selection : Option (Fin n)) : Prop :=
  match selection with
  | none => ∀ v trace, Walk D.Arc u v trace → marked v = false
  | some v => marked v = true ∧ ∃ trace, Walk D.Arc u v trace

def selectFrom (D : Indexed n) (marked : Fin n → Bool) :
    List (Fin n) → Counted (Vector (Option (Fin n)) n)
  | [] => ⟨Vector.replicate n none,4⟩
  | u :: us =>
    let tail := selectFrom D marked us
    let next := if marked u then some u else (D.successors u).findSome? tail.out.get
    ⟨tail.out.set u.val next u.isLt,tail.steps+12*(D.successors u).length+16⟩

def selectReachable (D : Indexed n) (marked : Fin n → Bool) : Counted (Vector (Option (Fin n)) n) :=
  let r := selectFrom D marked (List.finRange n)
  ⟨r.out,r.steps+4*n⟩

private theorem selectFrom_spec (D : Indexed n) (marked : Fin n → Bool) (us : List (Fin n))
    (hOrder : us.Pairwise (· < ·))
    (hClosed : ∀ u ∈ us, ∀ v ∈ D.successors u, v ∈ us) :
    ∀ u ∈ us, D.endpoint marked u ((D.selectFrom marked us).out.get u) := by
  induction us with
  | nil => simp
  | cons v vs ih =>
    obtain ⟨hHead,hTail⟩ := List.pairwise_cons.mp hOrder
    have hTailClosed (u : Fin n) (hu : u ∈ vs) (w : Fin n) (hw : w ∈ D.successors u) : w ∈ vs := by
      rcases List.mem_cons.mp (hClosed u (List.mem_cons_of_mem _ hu) w hw) with rfl | hw'
      · exact ((hHead _ hu).not_gt (D.advances hw)).elim
      · exact hw'
    have hSucc (w : Fin n) (hw : w ∈ D.successors v) : w ∈ vs := by
      rcases List.mem_cons.mp (hClosed v (by simp) w hw) with rfl | hw'
      · exact ((D.advances hw).ne rfl).elim
      · exact hw'
    let tail := D.selectFrom marked vs
    let next := if marked v then some v else (D.successors v).findSome? tail.out.get
    have hVal : D.endpoint marked v next := by
      by_cases hV : marked v = true
      · exact (by simpa only [next,ite_eq_left hV] using
          (show D.endpoint marked v (some v) from ⟨hV,[],.nil _⟩))
      · have hFalse : marked v = false := Bool.eq_false_of_not_eq_true hV
        unfold next
        rw [ite_eq_right hV]
        cases hF : (D.successors v).findSome? tail.out.get with
        | none =>
          intro x trace hPath
          cases hPath with
          | nil => exact hFalse
          | cons hArc hRoute =>
            have hNone := List.findSome?_eq_none_iff.mp hF _ hArc
            have hEnd := ih hTail hTailClosed _ (hSucc _ hArc)
            change _ at hNone
            change D.endpoint marked _ (tail.out.get _) at hEnd
            rw [hNone] at hEnd
            exact hEnd _ _ hRoute
        | some x =>
          obtain ⟨pre,w,post,he,hGet,_⟩ := List.findSome?_eq_some_iff.mp hF
          have hArc : D.Arc v w := by
            change w ∈ D.successors v
            rw [he]
            exact List.mem_append_cons_self
          have hEnd := ih hTail hTailClosed w (hSucc _ hArc)
          change D.endpoint marked w (tail.out.get w) at hEnd
          rw [hGet] at hEnd
          obtain ⟨hX,path,hP⟩ := hEnd
          exact ⟨hX,w :: path,.cons hArc hP⟩
    intro u hu
    rcases List.mem_cons.mp hu with he | hu
    · subst u
      change D.endpoint marked v ((tail.out.set v.val next v.isLt)[v.val]'v.isLt)
      rw [Vector.getElem_set_self]
      exact hVal
    · change D.endpoint marked u ((tail.out.set v.val next v.isLt)[u.val]'u.isLt)
      rw [Vector.getElem_set_ne v.isLt u.isLt (fun he => (hHead u hu).ne (Fin.ext he))]
      exact ih hTail hTailClosed u hu

theorem selectReachable_spec (D : Indexed n) (marked : Fin n → Bool) (u : Fin n) :
    D.endpoint marked u ((D.selectReachable marked).out.get u) :=
  selectFrom_spec D marked _ (List.pairwise_lt_finRange n) (by intros; apply List.mem_finRange) u
    (List.mem_finRange u)

theorem selectReachable_complete (D : Indexed n) (marked : Fin n → Bool) {u v : Fin n} {trace : List (Fin n)}
    (hPath : Walk D.Arc u v trace) (hMarked : marked v = true) :
    ((D.selectReachable marked).out.get u).isSome := by
  have h := D.selectReachable_spec marked u
  cases he : (D.selectReachable marked).out.get u with
  | none =>
    rw [he] at h
    have he : true = false := hMarked.symm.trans (h v trace hPath)
    cases he
  | some _ => rfl

theorem selectFrom_steps (D : Indexed n) (marked : Fin n → Bool) (us : List (Fin n)) :
    (D.selectFrom marked us).steps =
      12*(us.map fun u => (D.successors u).length).sum+16*us.length+4 := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simp only [selectFrom,ih,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_succ]
    omega

theorem selectReachable_steps (D : Indexed n) (marked : Fin n → Bool) :
    (D.selectReachable marked).steps = 12*D.arcCount+20*n+4 := by
  simp only [selectReachable,selectFrom_steps,arcCount,List.length_finRange]
  omega

end ConvexLean.DagDP.Indexed
