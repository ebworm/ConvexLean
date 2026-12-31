import ConvexLean.SparseCutAdjacency
import ConvexLean.CutInside

/-! One pass over the explicit edge list fills the crossing extrema of every
    dyadic cut. Each level has two flat arrays of padded vertex slots. -/

namespace ConvexLean.DyadicCuts.ExplicitCrossing

open Cost (Counted)
open OrderedGraph CutSchedule

abbrev Edge (n : ℕ) := Fin n × Fin n

structure Table where
  first : Array (Option ℕ)
  last : Array (Option ℕᵒᵈ)

def empty (width height : ℕ) : Table :=
  ⟨Array.replicate (height*width) none, Array.replicate (height*width) none⟩

def key (width height vertex : ℕ) : ℕ := height*width+vertex

theorem key_bound {width H k v : ℕ} (hk : k < H) (hv : v < width) :
    key width k v < H*width := by
  have h := Nat.mul_le_mul_right width (Nat.succ_le_of_lt hk)
  rw [Nat.succ_mul] at h
  unfold key
  omega

theorem key_eq_iff {width k d v w : ℕ} (hv : v < width) (hw : w < width) :
    key width k v = key width d w ↔ k = d ∧ v = w := by
  have ht : 0 < width := by omega
  have hDiv (h z : ℕ) (hz : z < width) : key width h z / width = h := by
    unfold key
    rw [Nat.add_comm, Nat.mul_comm h width, Nat.add_mul_div_left _ _ ht, Nat.div_eq_of_lt hz, Nat.zero_add]
  constructor
  · intro he
    have hk : k = d := (hDiv k v hv).symm.trans
      ((congrArg (fun x : ℕ => x / width) he).trans (hDiv d w hw))
    subst d
    exact ⟨rfl, Nat.add_left_cancel he⟩
  · rintro ⟨rfl,rfl⟩
    rfl

def level (logs : Array ℕ) {n : ℕ} (e : Edge n) : ℕ :=
  logs.getD (e.1.val ^^^ e.2.val) 0

def put {α : Type} [LinearOrder α] (a : Array (Option α)) (i : ℕ) (x : α) :
    Array (Option α) :=
  a.setIfInBounds i (some ((a.getD i none).elim x (min x)))

@[simp] theorem put_size {α : Type} [LinearOrder α] (a : Array (Option α)) (i : ℕ) (x : α) :
    (put a i x).size = a.size := by simp [put]

private theorem put_read {α : Type} [LinearOrder α] (a : Array (Option α)) (i j : ℕ) (x : α)
    (hj : j < a.size) :
    (put a i x).getD j none = if i = j then some ((a.getD j none).elim x (min x)) else a.getD j none := by
  let val := some ((a.getD i none).elim x (min x))
  have hJ : j < (a.setIfInBounds i val).size := by simpa using hj
  change (a.setIfInBounds i val).getD j none = _
  rw [← Array.getElem_eq_getD (h := hJ), Array.getElem_setIfInBounds, ← Array.getElem_eq_getD (h := hj)]
  split
  · rename_i h
    subst i
    dsimp only [val]
    rw [← Array.getElem_eq_getD (h := hj)]
  · rfl

def Best {α : Type} [LinearOrder α] (allowed : α → Prop) : Option α → Prop
  | none => ∀ a, ¬ allowed a
  | some a => allowed a ∧ ∀ b, allowed b → a ≤ b

theorem Best.congr {α : Type} [LinearOrder α] {p q : α → Prop} {x : Option α}
    (hx : Best p x) (h : ∀ y, p y ↔ q y) : Best q x := by
  cases x with
  | none => exact fun y hq => hx y ((h y).mpr hq)
  | some x => exact ⟨(h x).mp hx.1, fun y hq => hx.2 y ((h y).mpr hq)⟩

theorem Best.some_iff {α : Type} [LinearOrder α] {p : α → Prop} {x : Option α} {y : α}
    (h : Best p x) :
    x = some y ↔ p y ∧ ∀ z, p z → y ≤ z := by
  cases x with
  | none =>
    constructor
    · intro he
      cases he
    · intro hp
      exact (h y hp.1).elim
  | some a =>
    constructor
    · intro he
      have hEq := Option.some.inj he
      subst y
      exact h
    · intro hY
      exact congrArg some (le_antisymm (h.2 y hY.1) (hY.2 a h.1))

private theorem Best.insert {α : Type} [LinearOrder α] {p : α → Prop} {old : Option α}
    (hb : Best p old) (x : α) :
    Best (fun y => y = x ∨ p y) (some (old.elim x (min x))) := by
  cases old with
  | none =>
    refine ⟨Or.inl rfl, ?_⟩
    rintro z (rfl | hz)
    · rfl
    · exact (hb z hz).elim
  | some a =>
    by_cases h : x ≤ a
    · change (min x a = x ∨ p (min x a)) ∧ ∀ b, b = x ∨ p b → min x a ≤ b
      rw [min_eq_left h]
      exact ⟨Or.inl rfl, fun z hz => hz.elim (fun he => he.symm.le) (fun hp => h.trans (hb.2 z hp))⟩
    · change (min x a = x ∨ p (min x a)) ∧ ∀ b, b = x ∨ p b → min x a ≤ b
      rw [min_eq_right (le_of_not_ge h)]
      exact ⟨Or.inr hb.1, fun z hz => hz.elim (fun he => he ▸ le_of_not_ge h) (hb.2 z)⟩

def add {n : ℕ} (logs : Array ℕ) (width : ℕ) (e : Edge n) (A : Table) : Table :=
  let k := level logs e
  ⟨put A.first (key width k e.1.val) e.2.val, put A.last (key width k e.2.val) (OrderDual.toDual e.1.val)⟩

def scatter {n : ℕ} (logs : Array ℕ) (width : ℕ) : List (Edge n) → Table → ℕ → Counted Table
  | [], table, fee => ⟨table,fee⟩
  | e :: es, table, fee => scatter logs width es (add logs width e table) (fee+64)

theorem scatter_steps {n : ℕ} (logs : Array ℕ) (width : ℕ) (es : List (Edge n)) (T : Table) (fee : ℕ) :
    (scatter logs width es T fee).steps = fee+64*es.length := by
  induction es generalizing T fee with
  | nil => rfl
  | cons e es ih => simp only [scatter, ih, List.length_cons, Nat.mul_succ]; omega

def candidates {n : ℕ} (logs : Array ℕ) (es : List (Edge n)) (k x y : ℕ) : Prop :=
  ∃ e ∈ es, level logs e = k ∧ e.1.val = x ∧ e.2.val = y

structure Valid {n : ℕ} (logs : Array ℕ) (width H : ℕ) (es : List (Edge n)) (A : Table) : Prop where
  first_size : A.first.size = H*width
  last_size : A.last.size = H*width
  first : ∀ k x, k < H → x < width →
    Best (candidates logs es k x) (A.first.getD (key width k x) none)
  last : ∀ k y, k < H → y < width →
    Best (fun x : ℕᵒᵈ => candidates logs es k (OrderDual.ofDual x) y) (A.last.getD (key width k y) none)

private theorem empty_valid {n : ℕ} (logs : Array ℕ) (width H : ℕ) :
    Valid logs width H ([] : List (Edge n)) (empty width H) := by
  refine ⟨by simp [empty],by simp [empty],?_,?_⟩
  all_goals
    intro k x hk hx
    simp [empty, Array.getD, key_bound hk hx, Best, candidates]

private theorem add_valid {n width H : ℕ} {logs : Array ℕ} {es : List (Edge n)} {T : Table}
    (hN : n ≤ width) (hT : Valid logs width H es T) (e : Edge n) :
    Valid logs width H (e :: es) (add logs width e T) := by
  refine ⟨by simp [add,hT.first_size],by simp [add,hT.last_size],?_,?_⟩
  · intro k x hk hx
    have hIn : key width k x < T.first.size := hT.first_size ▸ key_bound hk hx
    have ha : e.1.val < width := e.1.isLt.trans_le hN
    change Best _ ((put T.first (key width (level logs e) e.1.val) e.2.val).getD (key width k x) none)
    simp only [put_read _ _ _ _ hIn, key_eq_iff ha hx]
    by_cases h : level logs e = k ∧ e.1.val = x
    · rw [ite_eq_left h]
      apply ((hT.first k x hk hx).insert e.2.val).congr
      intro y
      simp only [candidates,List.mem_cons]
      constructor
      · rintro (rfl | ⟨f,hf,hk',hx',hy'⟩)
        · exact ⟨e,Or.inl rfl,h.1,h.2,rfl⟩
        · exact ⟨f,Or.inr hf,hk',hx',hy'⟩
      · rintro ⟨f,rfl | hf,hk',hx',hy'⟩
        · exact Or.inl hy'.symm
        · exact Or.inr ⟨f,hf,hk',hx',hy'⟩
    · rw [ite_eq_right h]
      apply (hT.first k x hk hx).congr
      intro y
      simp only [candidates,List.mem_cons]
      constructor
      · rintro ⟨f,hf,hk',hx',hy'⟩
        exact ⟨f,Or.inr hf,hk',hx',hy'⟩
      · rintro ⟨f,rfl | hf,hk',hx',hy'⟩
        · exact (h ⟨hk',hx'⟩).elim
        · exact ⟨f,hf,hk',hx',hy'⟩
  · intro k y hk hy
    have hIn : key width k y < T.last.size := hT.last_size ▸ key_bound hk hy
    have hb : e.2.val < width := e.2.isLt.trans_le hN
    change Best _ ((put T.last (key width (level logs e) e.2.val) (OrderDual.toDual e.1.val)).getD (key width k y) none)
    simp only [put_read _ _ _ _ hIn, key_eq_iff hb hy]
    by_cases h : level logs e = k ∧ e.2.val = y
    · rw [ite_eq_left h]
      apply ((hT.last k y hk hy).insert (OrderDual.toDual e.1.val)).congr
      intro x
      simp only [candidates,List.mem_cons]
      constructor
      · rintro (rfl | ⟨f,hf,hk',hx',hy'⟩)
        · exact ⟨e,Or.inl rfl,h.1,rfl,h.2⟩
        · exact ⟨f,Or.inr hf,hk',hx',hy'⟩
      · rintro ⟨f,rfl | hf,hk',hx',hy'⟩
        · exact Or.inl (congrArg OrderDual.toDual hx'.symm)
        · exact Or.inr ⟨f,hf,hk',hx',hy'⟩
    · rw [ite_eq_right h]
      apply (hT.last k y hk hy).congr
      intro x
      simp only [candidates,List.mem_cons]
      constructor
      · rintro ⟨f,hf,hk',hx',hy'⟩
        exact ⟨f,Or.inr hf,hk',hx',hy'⟩
      · rintro ⟨f,rfl | hf,hk',hx',hy'⟩
        · exact (h ⟨hk',hy'⟩).elim
        · exact ⟨f,hf,hk',hx',hy'⟩

theorem scatter_valid {n width H : ℕ} {logs : Array ℕ} (hN : n ≤ width)
    (es past : List (Edge n)) (T : Table) (fee : ℕ) (hT : Valid logs width H past T) :
    Valid logs width H (es ++ past) (scatter logs width es T fee).out := by
  induction es generalizing past T fee with
  | nil => exact hT
  | cons e es ih =>
    have hh := ih (e :: past) (add logs width e T) (fee+64) (add_valid hN hT e)
    have hEq (k x y : ℕ) :
        candidates logs (es ++ e :: past) k x y ↔ candidates logs ((e :: es) ++ past) k x y := by
      simp only [candidates,List.mem_append,List.mem_cons]
      constructor <;>
        rintro ⟨f,hf,hk,hx,hy⟩ <;>
        exact ⟨f,by tauto,hk,hx,hy⟩
    exact ⟨hh.first_size,hh.last_size,
      fun k x hk hx => (hh.first k x hk hx).congr (hEq k x),
      fun k y hk hy => (hh.last k y hk hy).congr (fun x => hEq k (OrderDual.ofDual x) y)⟩

def fill {n : ℕ} (H : ℕ) (es : List (Edge n)) : Counted Table :=
  let width := 1 <<< H
  let logs := SparseCutAdjacency.logarithms width
  scatter logs.out width es (empty width H) (logs.steps+8*H*width+20)

theorem fill_steps {n : ℕ} (H : ℕ) (es : List (Edge n)) :
    (fill H es).steps = 64*es.length+(8*H+12)*2^H+24 := by
  simp only [fill, scatter_steps, SparseCutAdjacency.logarithms_steps, Nat.shiftLeft_eq, Nat.one_mul]
  ring

theorem fill_valid {n H : ℕ} (hPad : n ≤ 2^H) (es : List (Edge n)) :
    Valid (SparseCutAdjacency.logarithms (2^H)).out (2^H) H es (fill H es).out := by
  simpa only [fill, Nat.shiftLeft_eq, Nat.one_mul, List.append_nil] using
    scatter_valid hPad es [] (empty (2^H) H) _
      (empty_valid (SparseCutAdjacency.logarithms (2^H)).out (2^H) H)

end ConvexLean.DyadicCuts.ExplicitCrossing
