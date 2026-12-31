import Mathlib.Data.List.Basic
import Mathlib.Order.Basic

/-! A postorder traversal of parent links with no crossings preserves
    ascending vertex order when children are visited in ascending order. -/
namespace ConvexLean.EmptyTriangleOrderedForest

variable {V : Type*} [LinearOrder V]

structure Parents (V : Type*) [LinearOrder V] where
  next : V → Option V
  forward : ∀ a b, next a = some b → a < b
  noCross : ∀ a b c d, a < b → b < c → c < d → next a = some c → next b = some d → False

inductive Ascends (P : Parents V) : V → V → Prop where
  | refl (a : V) : Ascends P a a
  | step {a b c : V} : P.next a = some b → Ascends P b c → Ascends P a c

theorem Ascends.le {P : Parents V} {x b : V} (h : Ascends P x b) : x ≤ b := by
  induction h with
  | refl => exact le_rfl
  | step hEdge _ ih => exact (P.forward _ _ hEdge).le.trans ih

theorem Ascends.trans {P : Parents V} {a b c : V} (hab : Ascends P a b) (hbc : Ascends P b c) :
    Ascends P a c := by
  induction hab with
  | refl => exact hbc
  | step hEdge _ ih => exact Ascends.step hEdge (ih hbc)

theorem Ascends.after_left_endpoint {P : Parents V} {x b : V} (h : Ascends P x b)
    {a p : V} (hParent : P.next a = some p) (hAB : a < b) (hBP : b < p) : a < x := by
  induction h with
  | refl => exact hAB
  | @step x y b hXY hy ih =>
    have hAY : a < y := ih hAB hBP
    have hYP : y < p := hy.le.trans_lt hBP
    rcases lt_trichotomy x a with hXa | hEq | hAx
    · exact (P.noCross x a y p hXa hAY hYP hXY hParent).elim
    · subst x
      have hEq : y = p := Option.some.inj (hXY.symm.trans hParent)
      exact (hYP.ne hEq).elim
    · exact hAx

private theorem descend_rows_sorted {P : Parents V} {p : V} (rows : List (V × List V))
    (hOrder : rows.Pairwise fun a b => a.1 < b.1)
    (hParent : ∀ row ∈ rows, P.next row.1 = some p)
    (hRows : ∀ row ∈ rows, row.2.Pairwise (· < ·))
    (hPath : ∀ row ∈ rows, ∀ x ∈ row.2, Ascends P x row.1) :
    (rows.flatMap Prod.snd).Pairwise (· < ·) := by
  induction rows with
  | nil => exact List.Pairwise.nil
  | cons row rows ih =>
    obtain ⟨hBefore,hTail⟩ := List.pairwise_cons.mp hOrder
    have hCons (r : V × List V) (hr : r ∈ rows) := List.mem_cons_of_mem row hr
    simp only [List.flatMap_cons, List.pairwise_append]
    refine ⟨hRows row List.mem_cons_self,
      ih hTail (fun r hr => hParent r (hCons r hr)) (fun r hr => hRows r (hCons r hr))
        (fun r hr => hPath r (hCons r hr)), ?_⟩
    intro a ha b hb
    obtain ⟨later,hLater,hMember⟩ := List.mem_flatMap.mp hb
    have hOld := hPath row List.mem_cons_self a ha
    have hNew := hPath later (hCons later hLater) b hMember
    have hSib := hBefore later hLater
    have hLP := P.forward _ _ (hParent later (hCons later hLater))
    exact hOld.le.trans_lt (hNew.after_left_endpoint (hParent row List.mem_cons_self) hSib hLP)

theorem postorder_sorted {P : Parents V} {p : V} (rows : List (V × List V))
    (hOrder : rows.Pairwise fun a b => a.1 < b.1)
    (hParent : ∀ row ∈ rows, P.next row.1 = some p)
    (hRows : ∀ row ∈ rows, row.2.Pairwise (· < ·))
    (hPath : ∀ row ∈ rows, ∀ x ∈ row.2, Ascends P x row.1) :
    (rows.flatMap Prod.snd ++ [p]).Pairwise (· < ·) := by
  rw [List.pairwise_append]
  refine ⟨descend_rows_sorted rows hOrder hParent hRows hPath, by simp, ?_⟩
  intro x hx y hy
  simp only [List.mem_singleton] at hy
  subst y
  obtain ⟨row,hRow,hMember⟩ := List.mem_flatMap.mp hx
  exact (hPath row hRow x hMember).le.trans_lt (P.forward _ _ (hParent row hRow))

/-- The pending vertices are one current path from a child back to the root. -/
def Spine (P : Parents V) (rows : V → List V) : List V → Prop
  | [] => True
  | [_] => True
  | a::b::rest => P.next a = some b ∧ (∀ x ∈ rows b, a < x) ∧ Spine P rows (b::rest)

private theorem Spine.tail {P : Parents V} {rows : V → List V} {a : V} {rest : List V}
    (h : Spine P rows (a::rest)) : Spine P rows rest := by
  cases rest with
  | nil => trivial
  | cons b rest => exact h.2.2

private theorem Spine.restrict {P : Parents V} {rows next : V → List V} {stack : List V}
    (h : Spine P rows stack) (hSubset : ∀ i a, a ∈ next i → a ∈ rows i) : Spine P next stack := by
  induction stack with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => trivial
    | cons b rest => exact ⟨h.1, fun x hx => h.2.1 x (hSubset _ _ hx), ih h.2.2⟩

private theorem Spine.bridge {P : Parents V} {rows : V → List V} {a : V} {rest : List V}
    (h : Spine P rows (a::rest)) {p : V} (hp : p ∈ rest) :
    ∃ b, Ascends P a b ∧ P.next b = some p ∧ ∀ x ∈ rows p, b < x := by
  induction rest generalizing a with
  | nil => exact (List.not_mem_nil hp).elim
  | cons b rest ih =>
    rcases List.mem_cons.mp hp with rfl | hLater
    · exact ⟨a, Ascends.refl a, h.1, h.2.1⟩
    · obtain ⟨c,hPath,hEdge,hAfter⟩ := ih h.2.2 hLater
      exact ⟨c, Ascends.step h.1 hPath, hEdge,hAfter⟩

structure Frontier (P : Parents V) (rows : V → List V) (stack emitted : List V) : Prop where
  spine : Spine P rows stack
  ordered : emitted.Pairwise (· > ·)
  earlier : ∀ a ∈ emitted, ∀ b ∈ stack, a < b
  leftOfBranches : ∀ a ∈ emitted, ∀ p ∈ stack, ∀ x ∈ rows p, ∀ y, Ascends P y x → a < y

theorem Frontier.initial (P : Parents V) (rows : V → List V) (first : V) :
    Frontier P rows [first] [] := by
  refine ⟨trivial, List.Pairwise.nil, ?_, ?_⟩
  · intro a ha
    exact (List.not_mem_nil ha).elim
  · intro a ha
    exact (List.not_mem_nil ha).elim

/-- Removing the first remaining child enters its branch. Every descendant
    of that child is still to the right of the emitted prefix. -/
theorem Frontier.descend {P : Parents V} {rows next : V → List V} {p x : V}
    {rest children emitted : List V} (h : Frontier P rows (p::rest) emitted)
    (hOwner : ∀ i a, a ∈ rows i → P.next a = some i)
    (hOld : rows p = x::children) (hSorted : (rows p).Pairwise (· < ·)) (hNew : next p = children)
    (hSubset : ∀ i a, a ∈ next i → a ∈ rows i) : Frontier P next (x::p::rest) emitted := by
  have hx : x ∈ rows p := by simp [hOld]
  have hXP := hOwner p x hx
  refine ⟨⟨hXP, ?_, h.spine.restrict hSubset⟩, h.ordered, ?_, ?_⟩
  · intro b hb
    rw [hOld] at hSorted
    rw [hNew] at hb
    exact (List.pairwise_cons.mp hSorted).1 b hb
  · intro a ha b hb
    rcases List.mem_cons.mp hb with he | hPending
    · subst b
      exact h.leftOfBranches a ha p List.mem_cons_self x hx x (Ascends.refl x)
    · exact h.earlier a ha b hPending
  · intro a ha q hq b hb y hy
    rcases List.mem_cons.mp hq with he | hPending
    · subst q
      have hChild := hOwner x b (hSubset x b hb)
      have hPath : Ascends P y x := hy.trans (Ascends.step hChild (Ascends.refl x))
      exact h.leftOfBranches a ha p List.mem_cons_self x hx y hPath
    · exact h.leftOfBranches a ha q hPending b (hSubset q b hb) y hy

/-- Returning from the current branch leaves every pending ancestor and every
    still available branch strictly to the right of the emitted vertex. -/
theorem Frontier.emit {P : Parents V} {rows : V → List V} {a : V} {rest emitted : List V}
    (h : Frontier P rows (a::rest) emitted)
    (hOwner : ∀ i x, x ∈ rows i → P.next x = some i) : Frontier P rows rest (a::emitted) := by
  refine ⟨h.spine.tail, List.pairwise_cons.mpr ⟨fun b hb => h.earlier b hb a List.mem_cons_self,h.ordered⟩,
    ?_, ?_⟩
  · intro b hb p hp
    rcases List.mem_cons.mp hb with rfl | hEarlier
    · obtain ⟨c,hPath,hCP,_⟩ := h.spine.bridge hp
      exact hPath.le.trans_lt (P.forward _ _ hCP)
    · exact h.earlier b hEarlier p (List.mem_cons_of_mem _ hp)
  · intro b hb p hp x hx y hy
    rcases List.mem_cons.mp hb with rfl | hEarlier
    · obtain ⟨c,hPath,hCP,hAfter⟩ := h.spine.bridge hp
      exact hPath.le.trans_lt (hy.after_left_endpoint hCP (hAfter x hx) (P.forward _ _ (hOwner p x hx)))
    · exact h.leftOfBranches b hEarlier p (List.mem_cons_of_mem _ hp) x hx y hy

end ConvexLean.EmptyTriangleOrderedForest
