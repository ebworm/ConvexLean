import ConvexLean.PolygonFunnelRayQuery

/-! A sparse side agenda with point updates and a cached minimum.
An empty agenda requires one constructor, even for many possible slots. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.WindowAgenda

open Cost (Counted)

noncomputable section

inductive Slot : ℕ → Type
  | here : Slot 0
  | left {d : ℕ} : Slot d → Slot (d+1)
  | right {d : ℕ} : Slot d → Slot (d+1)
  deriving DecidableEq

def Slot.index {d : ℕ} : Slot d → ℕ
  | .here => 0
  | .left slot => 2*slot.index
  | .right slot => 2*slot.index+1

def slotAt : (d : ℕ) → ℕ → Counted (Slot d)
  | 0, _ => ⟨.here,8⟩
  | d+1, i =>
    let tail := slotAt d (i/2)
    ⟨if i%2 = 0 then .left tail.out else .right tail.out,tail.steps+16⟩

theorem slotAt_verified (d i : ℕ) (h : i < 2^d) :
    (slotAt d i).out.index = i ∧ (slotAt d i).steps = 16*d+8 := by
  induction d generalizing i with
  | zero => simp only [Nat.pow_zero] at h; simp [slotAt,Slot.index,show i = 0 by omega]
  | succ d ih =>
    have hIndex : i/2 < 2^d := by rw [Nat.pow_succ] at h; omega
    obtain ⟨hTail,hSteps⟩ := ih _ hIndex
    by_cases hParity : i%2 = 0
    · simp only [slotAt,ite_eq_left hParity]
      change 2*(slotAt d (i/2)).out.index = i ∧ (slotAt d (i/2)).steps+16 = 16*(d+1)+8
      rw [hTail,hSteps]
      omega
    · simp only [slotAt,ite_eq_right hParity]
      change 2*(slotAt d (i/2)).out.index+1 = i ∧ (slotAt d (i/2)).steps+16 = 16*(d+1)+8
      rw [hTail,hSteps]
      omega

inductive Tree (α : Type) : ℕ → Type
  | empty (d : ℕ) : Tree α d
  | leaf (value : α) : Tree α 0
  | fork {d : ℕ} (left right : Tree α d) (first : Option α) : Tree α (d+1)

variable {α : Type} {d : ℕ}

def Tree.minimum : Tree α d → Option α
  | .empty _ => none
  | .leaf a => some a
  | .fork _ _ first => first

def Tree.children : Tree α (d+1) → Tree α d × Tree α d
  | .empty _ => (.empty d,.empty d)
  | .fork l r _ => (l,r)

def Tree.get : {d : ℕ} → Tree α d → Slot d → Option α
  | 0, t, .here => t.minimum
  | _+1, t, .left k => t.children.1.get k
  | _+1, t, .right k => t.children.2.get k

def earlier (key : α → ℝ) : Option α → Option α → Option α
  | none, r => r
  | l, none => l
  | some l, some r => if key l ≤ key r then some l else some r

def join (key : α → ℝ) (l r : Tree α d) : Tree α (d+1) :=
  .fork l r (earlier key l.minimum r.minimum)

def put (key : α → ℝ) : {d : ℕ} → Tree α d → Slot d → Option α → Counted (Tree α d)
  | 0, _, .here, value => ⟨value.elim (.empty 0) Tree.leaf,12⟩
  | _+1, t, .left k, value =>
    let updated := put key t.children.1 k value
    ⟨join key updated.out t.children.2,updated.steps+24⟩
  | _+1, t, .right k, value =>
    let updated := put key t.children.2 k value
    ⟨join key t.children.1 updated.out,updated.steps+24⟩

theorem put_steps (key : α → ℝ) (t : Tree α d) (k : Slot d) (value : Option α) :
    (put key t k value).steps = 24*d+12 := by
  induction k with
  | here => rfl
  | left k ih => simp [put,ih,Nat.mul_succ,Nat.add_right_comm]
  | right k ih => simp [put,ih,Nat.mul_succ,Nat.add_right_comm]

theorem put_get (key : α → ℝ) (t : Tree α d) (k q : Slot d) (value : Option α) :
    (put key t k value).out.get q = if q = k then value else t.get q := by
  induction k with
  | here => cases q; cases value <;> rfl
  | left k ih =>
    cases q with
    | left q => simp [put,Tree.get,Tree.children,join,ih]
    | right q => simp [put,Tree.get,Tree.children,join]
  | right k ih =>
    cases q with
    | left q => simp [put,Tree.get,Tree.children,join]
    | right q => simp [put,Tree.get,Tree.children,join,ih]

inductive Valid (key : α → ℝ) : {d : ℕ} → Tree α d → Prop
  | empty (d : ℕ) : Valid key (.empty d)
  | leaf (a : α) : Valid key (.leaf a)
  | fork {d : ℕ} {l r : Tree α d} : Valid key l → Valid key r → Valid key (join key l r)

private theorem Valid.children_valid {key : α → ℝ} {t : Tree α (d+1)} (h : Valid key t) :
    Valid key t.children.1 ∧ Valid key t.children.2 := by
  cases h with
  | empty => exact ⟨.empty _,.empty _⟩
  | fork hL hR => exact ⟨hL,hR⟩

theorem put_valid {key : α → ℝ} {t : Tree α d} (h : Valid key t) (k : Slot d) (value : Option α) :
    Valid key (put key t k value).out := by
  induction k with
  | here => cases value with | none => exact .empty _ | some a => exact .leaf a
  | left k ih => exact .fork (ih h.children_valid.1) h.children_valid.2
  | right k ih => exact .fork h.children_valid.1 (ih h.children_valid.2)

def Earliest (key : α → ℝ) (t : Tree α d) : Option α → Prop
  | none => ∀ k, t.get k = none
  | some a => (∃ k, t.get k = some a) ∧ ∀ k b, t.get k = some b → key a ≤ key b

private theorem empty_get (k : Slot d) : (Tree.empty d : Tree α d).get k = none := by
  induction k with
  | here => rfl
  | left k ih => exact ih
  | right k ih => exact ih

private theorem earliest_join {key : α → ℝ} {l r : Tree α d} {a b : Option α}
    (hA : Earliest key l a) (hB : Earliest key r b) : Earliest key (join key l r) (earlier key a b) := by
  have hit_left {x : α} (hX : ∃ k, l.get k = some x) : ∃ k, (join key l r).get k = some x := by
    obtain ⟨k,hK⟩ := hX
    exact ⟨.left k,hK⟩
  have hit_right {x : α} (hX : ∃ k, r.get k = some x) : ∃ k, (join key l r).get k = some x := by
    obtain ⟨k,hK⟩ := hX
    exact ⟨.right k,hK⟩
  have bound_all {x : α} (hL : ∀ k y, l.get k = some y → key x ≤ key y)
      (hR : ∀ k y, r.get k = some y → key x ≤ key y) :
      ∀ k y, (join key l r).get k = some y → key x ≤ key y := by
    intro k y hK
    cases k with
    | left k => exact hL k y hK
    | right k => exact hR k y hK
  cases a with
  | none =>
    cases b with
    | none =>
      intro k
      cases k with
      | left k => exact hA k
      | right k => exact hB k
    | some y =>
      exact ⟨hit_right hB.1,bound_all (fun k _ hK => by rw [hA k] at hK; cases hK) hB.2⟩
  | some x =>
    cases b with
    | none =>
      exact ⟨hit_left hA.1,bound_all hA.2 (fun k _ hK => by rw [hB k] at hK; cases hK)⟩
    | some y =>
      simp only [earlier]
      split_ifs with hOrder
      · exact ⟨hit_left hA.1,bound_all hA.2 (fun k z hZ => hOrder.trans (hB.2 k z hZ))⟩
      · exact ⟨hit_right hB.1,bound_all (fun k z hZ => (lt_of_not_ge hOrder).le.trans (hA.2 k z hZ)) hB.2⟩

theorem Valid.minimum_is_earliest {key : α → ℝ} {t : Tree α d} (h : Valid key t) :
    Earliest key t t.minimum := by
  induction h with
  | empty d => exact empty_get
  | leaf a =>
    change (∃ k, (Tree.leaf a).get k = some a) ∧ _
    refine ⟨⟨.here,rfl⟩,?_⟩
    intro k b hB
    cases k
    exact le_of_eq (congrArg key (Option.some.inj hB))
  | fork _ _ ihL ihR => exact earliest_join ihL ihR

def putIndex (key : α → ℝ) (t : Tree α d) (i : ℕ) (value : Option α) : Counted (Tree α d) :=
  let slot := slotAt d i
  let result := put key t slot.out value
  ⟨result.out,slot.steps+result.steps+8⟩

theorem putIndex_verified {key : α → ℝ} {t : Tree α d} (h : Valid key t)
    {i : ℕ} (hIndex : i < 2^d) (value : Option α) :
    let result := putIndex key t i value
    Valid key result.out ∧ Earliest key result.out result.out.minimum ∧
      (∀ j < 2^d, result.out.get (slotAt d j).out = if j = i then value else t.get (slotAt d j).out) ∧
      result.steps = 40*d+28 := by
  have hNew : Valid key (putIndex key t i value).out := put_valid h (slotAt d i).out value
  refine ⟨hNew,hNew.minimum_is_earliest,?_,?_⟩
  · intro j hj
    change (put key t (slotAt d i).out value).out.get (slotAt d j).out = _
    rw [put_get]
    have hEqual : (slotAt d j).out = (slotAt d i).out ↔ j = i := by
      constructor
      · intro hSlots
        have hIndices := congrArg Slot.index hSlots
        rwa [(slotAt_verified d j hj).1,(slotAt_verified d i hIndex).1] at hIndices
      · intro he
        subst j
        rfl
    simp only [hEqual]
  · simp only [putIndex,put_steps,(slotAt_verified d i hIndex).2]
    omega

end

end ConvexLean.PolygonVisibility.ParentJournal.WindowAgenda
