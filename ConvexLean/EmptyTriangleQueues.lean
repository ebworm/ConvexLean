import ConvexLean.Cost
import Init.Data.Vector.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import ConvexLean.EmptyTriangleStageRows

/-! The waiting-queue enumeration of visible pairs in an already angularly
    ordered star polygon. This module accounts for the queue and stack work.
    The geometric visibility invariant is a separate proof obligation. -/
namespace ConvexLean.EmptyTriangleQueues

open Cost (Counted)
open scoped BigOperators

variable {n : Nat}

abbrev Edge (n : Nat) := Fin n × Fin n
abbrev Incidence (n : Nat) := Fin n × Nat

private def setAt {A : Type} (row : Vector A n) (i : Fin n) (value : A) : Vector A n :=
  row.set i.val value i.isLt

@[simp] private theorem get_setAt {A : Type} (row : Vector A n) (i j : Fin n) (value : A) :
    (setAt row i value).get j = if j = i then value else row.get j := by
  by_cases h : j = i
  · subst j
    change (row.set i.val value i.isLt)[i.val] = _
    simp
  · have h' : i.val ≠ j.val := fun he => h (Fin.ext he.symm)
    change (row.set i.val value i.isLt)[j.val] = _
    simp [Vector.getElem_set_ne _ _ h', h]
    rfl

structure Waiting (n : Nat) where
  heads : Vector (Option (Fin n)) n
  tails : Vector (Option (Fin n)) n
  links : Vector (Option (Fin n)) n

private def Waiting.empty (n : Nat) : Waiting n :=
  ⟨Vector.replicate n none, Vector.replicate n none, Vector.replicate n none⟩

private def Waiting.popKnown (queues : Waiting n) (i first : Fin n) : Waiting n :=
  let next := queues.links.get first
  ⟨setAt queues.heads i next,
    if next.isNone then setAt queues.tails i none else queues.tails,
    setAt queues.links first none⟩

private def Waiting.push (queues : Waiting n) (j i : Fin n) : Waiting n :=
  match queues.tails.get j with
  | none => ⟨setAt queues.heads j (some i), setAt queues.tails j (some i), setAt queues.links i none⟩
  | some last =>
    ⟨queues.heads, setAt queues.tails j (some i), setAt (setAt queues.links last (some i)) i none⟩

private def edit {A : Type} (rows : Fin n → A) (key : Fin n) (value : A) : Fin n → A :=
  fun j => if j = key then value else rows j

private def follows (links : Vector (Option (Fin n)) n) (after : Option (Fin n)) : List (Fin n) → Prop
  | [] => True
  | i::rest => links.get i = rest.head?.or after ∧ follows links after rest

private theorem follows_congr {a b : Vector (Option (Fin n)) n} {after : Option (Fin n)}
    {xs : List (Fin n)} (h : follows a after xs) (hSame : ∀ x ∈ xs, b.get x = a.get x) :
    follows b after xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    exact ⟨(hSame x List.mem_cons_self).trans h.1,
      ih h.2 (fun y hy => hSame y (List.mem_cons_of_mem _ hy))⟩

private theorem follows_append {links : Vector (Option (Fin n)) n} {after : Option (Fin n)}
    (xs ys : List (Fin n)) :
    follows links after (xs ++ ys) ↔
      follows links (ys.head?.or after) xs ∧ follows links after ys := by
  induction xs with
  | nil => simp [follows]
  | cons x xs ih =>
    have hHead : (xs ++ ys).head?.or after = xs.head?.or (ys.head?.or after) := by cases xs <;> rfl
    simp only [List.cons_append, follows, ih, hHead, and_assoc]

private theorem follows_rewire {a b : Vector (Option (Fin n)) n} {after : Fin n}
    {xs : List (Fin n)} (h : follows a none xs) (hNodup : xs.Nodup)
    (hNext : ∀ i ∈ xs, b.get i = if xs.getLast? = some i then some after else a.get i) :
    follows b (some after) xs := by
  induction xs with
  | nil => trivial
  | cons i xs ih =>
    cases xs with
    | nil => exact ⟨by simpa using hNext i List.mem_cons_self, trivial⟩
    | cons j xs =>
      have hNo : (j::xs).getLast? ≠ some i :=
        fun he => (List.nodup_cons.mp hNodup).1 (List.mem_of_getLast? he)
      refine ⟨?_, ih h.2 (List.nodup_cons.mp hNodup).2 ?_⟩
      · have he : b.get i = a.get i := by
          simpa [hNo] using hNext i List.mem_cons_self
        simpa using he.trans h.1
      · intro x hx
        simpa using hNext x (List.mem_cons_of_mem _ hx)

private structure Represents (w : Waiting n) (rows : Fin n → List (Fin n)) : Prop where
  heads : ∀ j, w.heads.get j = (rows j).head?
  tails : ∀ j, w.tails.get j = (rows j).getLast?
  links : ∀ j, follows w.links none (rows j)
  distinct : ∀ j, (rows j).Nodup
  unique : ∀ i j x, x ∈ rows i → x ∈ rows j → i = j

private theorem Waiting.empty_represents (n : Nat) : Represents (Waiting.empty n) (fun _ => []) := by
  refine ⟨?_, ?_, fun _ => trivial, fun _ => List.nodup_nil, ?_⟩
  · intro j
    change (Vector.replicate n (none : Option (Fin n)))[j.val] = none
    simp
  · intro j
    change (Vector.replicate n (none : Option (Fin n)))[j.val] = none
    simp
  · intro i j x hi
    exact (List.not_mem_nil hi).elim

private theorem Represents.pop {w : Waiting n} {rows : Fin n → List (Fin n)}
    (h : Represents w rows) {key first : Fin n} {rest : List (Fin n)}
    (hRow : rows key = first::rest) :
    Represents (w.popKnown key first) (edit rows key rest) := by
  have hLinks := h.links key
  rw [hRow] at hLinks
  have hNext : w.links.get first = rest.head? := by simpa [follows] using hLinks.1
  have hNd := h.distinct key
  rw [hRow, List.nodup_cons] at hNd
  have hSubset : ∀ j x, x ∈ edit rows key rest j → x ∈ rows j := by
    intro j x hx
    by_cases hEq : j = key
    · subst j
      rw [hRow]
      exact List.mem_cons_of_mem _ (by simpa [edit] using hx)
    · simpa [edit, hEq] using hx
  refine ⟨?_, ?_, ?_, ?_, fun i j x hi hj => h.unique i j x (hSubset _ _ hi) (hSubset _ _ hj)⟩
  · intro j
    by_cases hEq : j = key <;> simp [Waiting.popKnown, hNext, edit, hEq, h.heads]
  · intro j
    by_cases hEq : j = key
    · subst j
      cases rest <;> simp [Waiting.popKnown, hNext, edit, h.tails, hRow]
    · cases rest <;> simp [Waiting.popKnown, hNext, edit, hEq, h.tails]
  · intro j
    have hSame : ∀ x ∈ edit rows key rest j, x ≠ first := by
      intro x hx he
      subst x
      have hOwner := h.unique j key first (hSubset j first hx) (by simp [hRow])
      subst j
      exact hNd.1 (by simpa [edit] using hx)
    by_cases hEq : j = key
    · subst j
      have hTail : follows w.links none rest := hLinks.2
      apply follows_congr (show follows w.links none (edit rows key rest key) by simpa [edit] using hTail)
      intro x hx
      simp [Waiting.popKnown, hSame x hx]
    · apply follows_congr (show follows w.links none (edit rows key rest j) by simpa [edit, hEq] using h.links j)
      intro x hx
      simp [Waiting.popKnown, hSame x hx]
  · intro j
    by_cases hEq : j = key
    · subst j
      simpa [edit] using hNd.2
    · simpa [edit, hEq] using h.distinct j

private theorem Represents.push {w : Waiting n} {rows : Fin n → List (Fin n)}
    (h : Represents w rows) {key item : Fin n} (hFresh : ∀ j, item ∉ rows j) :
    Represents (w.push key item) (edit rows key (rows key ++ [item])) := by
  let new := edit rows key (rows key ++ [item])
  have hMember : ∀ j x, x ∈ new j ↔ x ∈ rows j ∨ j = key ∧ x = item := by
    intro j x
    by_cases hEq : j = key <;> simp [new, edit, hEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hEq : j = key
    · subst j
      cases hLast : (rows key).getLast? with
      | none =>
        have hEmpty : rows key = [] := by
          cases hRow : rows key with
          | nil => rfl
          | cons x xs => simp [hRow] at hLast
        simp [Waiting.push, h.tails, hEmpty, edit]
      | some _ =>
        rw [show (w.push key item).heads = w.heads by simp [Waiting.push, h.tails, hLast], h.heads]
        simp only [edit]
        cases hRow : rows key with
        | nil => simp [hRow] at hLast
        | cons x xs => rfl
    · cases hLast : (rows key).getLast? <;> simp [Waiting.push, h.tails, hLast, h.heads, edit, hEq]
  · intro j
    by_cases hEq : j = key <;> cases hLast : (rows key).getLast? <;>
      simp [Waiting.push, h.tails, hLast, edit, hEq]
  · intro j
    change follows (w.push key item).links none (new j)
    cases hLast : (rows key).getLast? with
    | none =>
      have hEmpty : rows key = [] := by
        cases hRow : rows key with
        | nil => rfl
        | cons x xs => simp [hRow] at hLast
      by_cases hEq : j = key
      · subst j
        simp [new, edit, hEmpty, Waiting.push, h.tails, follows]
      · rw [show new j = rows j by simp [new, edit, hEq]]
        apply follows_congr (h.links j)
        intro x hx
        have hNe : x ≠ item := fun he => hFresh j (he ▸ hx)
        simp [Waiting.push, h.tails, hLast, hNe]
    | some last =>
      have hLastMem : last ∈ rows key := List.mem_of_getLast? hLast
      let links := setAt (setAt w.links last (some item)) item none
      have hLinks : (w.push key item).links = links := by simp [Waiting.push, h.tails, hLast, links]
      rw [hLinks]
      by_cases hEq : j = key
      · subst j
        rw [show new key = rows key ++ [item] by simp [new, edit], follows_append]
        refine ⟨?_, by simp [links, follows]⟩
        change follows links (some item) (rows key)
        apply follows_rewire (h.links key) (h.distinct key)
        intro x hx
        have hNe : x ≠ item := fun he => hFresh key (he ▸ hx)
        simp [links, hNe, hLast, eq_comm]
      · rw [show new j = rows j by simp [new, edit, hEq]]
        apply follows_congr (h.links j)
        intro x hx
        have hNeItem : x ≠ item := fun he => hFresh j (he ▸ hx)
        have hNeLast : x ≠ last := fun he => hEq (h.unique j key last (he ▸ hx) hLastMem)
        simp [links, hNeItem, hNeLast]
  · intro j
    by_cases hEq : j = key
    · subst j
      change (new key).Nodup
      rw [show new key = rows key ++ [item] by simp [new, edit], List.nodup_append]
      refine ⟨h.distinct key, by simp, ?_⟩
      intro x hx y hy he
      simp only [List.mem_singleton] at hy
      exact hFresh key ((he.trans hy) ▸ hx)
    · simpa [new, edit, hEq] using h.distinct j
  · intro i j x hi hj
    rcases (hMember i x).mp hi with hOldI | ⟨hiKey, hiItem⟩
    · rcases (hMember j x).mp hj with hOldJ | ⟨_, hjItem⟩
      · exact h.unique i j x hOldI hOldJ
      · exact (hFresh i (hjItem ▸ hOldI)).elim
    · rcases (hMember j x).mp hj with hOldJ | ⟨hjKey, _⟩
      · exact (hFresh j (hiItem ▸ hOldJ)).elim
      · exact hiKey.trans hjKey.symm

structure State (n : Nat) where
  queues : Waiting n
  target : Nat
  pending : List (Fin n)
  edges : List (Edge n)
  incoming : Vector (List (Incidence n)) n
  outgoing : Vector (List (Incidence n)) n
  nextId : Nat

private def seed (n j : Nat) : List (Fin n) :=
  if h : j < n then [⟨j-1, by omega⟩] else []

def initial (n : Nat) : State n :=
  ⟨Waiting.empty n, 1, seed n 1, [], Vector.replicate n [], Vector.replicate n [], 0⟩

private def record (s : State n) (i j : Fin n) (rest : List (Fin n)) : State n :=
  let target := if rest.isEmpty then j.val+1 else j.val
  let pending := if rest.isEmpty then seed n (j.val+1) else rest
  ⟨s.queues.push j i, target, pending, (i,j)::s.edges,
    setAt s.incoming j ((i,s.nextId)::s.incoming.get j),
    setAt s.outgoing i ((j,s.nextId)::s.outgoing.get i), s.nextId+1⟩

private def probe (leftTurn : Fin n → Fin n → Fin n → Bool) (s : State n)
    (i j : Fin n) (rest : List (Fin n)) : State n :=
  match s.queues.heads.get i with
  | none => record s i j rest
  | some first =>
    if leftTurn first i j then
      { s with queues := s.queues.popKnown i first, pending := first::i::rest }
    else record s i j rest

private structure Valid (s : State n) (rows : Fin n → List (Fin n)) : Prop where
  queues : Represents s.queues rows
  positive : 0 < s.target
  live : s.pending = [] ↔ n ≤ s.target
  sources : ∀ a ∈ s.pending, a.val < s.target
  free : ∀ a ∈ s.pending, ∀ b, a ∉ rows b
  pendingDistinct : s.pending.Nodup
  queueOrder : ∀ b a, a ∈ rows b → a.val < b.val ∧ b.val ≤ s.target
  edgeOrder : ∀ a b, (a,b) ∈ s.edges → b.val ≤ s.target ∧ (b.val = s.target → a ∈ rows b)
  distinct : s.edges.Nodup

private theorem initial_valid (n : Nat) : Valid (initial n) (fun _ => []) := by
  refine ⟨Waiting.empty_represents n, by change 0 < 1; decide, ?_, ?_, ?_, ?_, ?_, ?_, List.nodup_nil⟩
  · change seed n 1 = [] ↔ n ≤ 1
    by_cases hn : 1 < n
    · simp [seed, hn, Nat.not_le.mpr hn]
    · simp [seed, hn, Nat.le_of_not_lt hn]
  · intro a ha
    change a ∈ seed n 1 at ha
    by_cases hn : 1 < n
    · have he : a = (⟨1-1, by omega⟩ : Fin n) := by simpa [seed, hn] using ha
      rw [he]
      change 0 < 1
      decide
    · simp [seed, hn] at ha
  · intro a ha b
    simp
  · change (seed n 1).Nodup
    by_cases hn : 1 < n <;> simp [seed, hn]
  · intro b a ha
    exact (List.not_mem_nil ha).elim
  · intro a b h
    exact (List.not_mem_nil h).elim

private theorem record_valid {s : State n} {rows : Fin n → List (Fin n)} (h : Valid s rows)
    {i j : Fin n} {rest : List (Fin n)} (hPending : s.pending = i::rest)
    (hTarget : s.target = j.val) : Valid (record s i j rest) (edit rows j (rows j ++ [i])) := by
  let next := edit rows j (rows j ++ [i])
  have hHead : i ∈ s.pending := by simp [hPending]
  have hSource : i.val < j.val := by simpa [hTarget] using h.sources i hHead
  have hPositive : 0 < j.val := by simpa [hTarget] using h.positive
  have hTail : ∀ a ∈ rest, a ∈ s.pending := by
    intro a ha
    rw [hPending]
    exact List.mem_cons_of_mem _ ha
  have hPendingNd : i ∉ rest ∧ rest.Nodup := by
    have hNd := h.pendingDistinct
    rwa [hPending, List.nodup_cons] at hNd
  have hMember : ∀ b a, a ∈ next b ↔ a ∈ rows b ∨ b = j ∧ a = i := by
    intro b a
    by_cases he : b = j <;> simp [next, edit, he]
  have hQueued : ∀ b a, a ∈ next b → a.val < b.val ∧ b.val ≤ j.val := by
    intro b a ha
    rcases (hMember b a).mp ha with hOld | ⟨rfl,rfl⟩
    · simpa [hTarget] using h.queueOrder b a hOld
    · exact ⟨hSource, Nat.le_refl _⟩
  have hEdge : ∀ a b, (a,b) ∈ (i,j)::s.edges → b.val ≤ j.val ∧ (b.val = j.val → a ∈ next b) := by
    intro a b ha
    rcases List.mem_cons.mp ha with he | hOld
    · cases he
      exact ⟨Nat.le_refl _, fun _ => (hMember j i).mpr (Or.inr ⟨rfl,rfl⟩)⟩
    · obtain ⟨hLe,hOwn⟩ := h.edgeOrder a b hOld
      exact ⟨by simpa [hTarget] using hLe,
        fun he => (hMember b a).mpr (Or.inl (hOwn (he.trans hTarget.symm)))⟩
  have hDistinct : ((i,j)::s.edges).Nodup := by
    refine List.nodup_cons.mpr ⟨fun he => ?_, h.distinct⟩
    exact h.free i hHead j ((h.edgeOrder i j he).2 hTarget.symm)
  have hRep := h.queues.push (h.free i hHead) (key := j)
  cases rest with
  | nil =>
    change Valid ⟨_, j.val+1, seed n (j.val+1), _, _, _, _⟩ next
    refine ⟨hRep, by change 0 < j.val+1; omega, ?_, ?_, ?_, ?_, ?_, ?_, hDistinct⟩
    · change seed n (j.val+1) = [] ↔ n ≤ j.val+1
      by_cases hn : j.val+1 < n
      · simp [seed, hn, Nat.not_le.mpr hn]
      · simp [seed, hn, Nat.le_of_not_lt hn]
    · intro a ha
      by_cases hn : j.val+1 < n
      · have he : a = j := by simpa [seed, hn, Fin.ext_iff] using ha
        simp [he]
      · simp [seed, hn] at ha
    · intro a ha b hb
      by_cases hn : j.val+1 < n
      · have he : a = j := by simpa [seed, hn, Fin.ext_iff] using ha
        obtain ⟨hLt,hLe⟩ := hQueued b a hb
        have hVal : a.val = j.val := congrArg Fin.val he
        omega
      · simp [seed, hn] at ha
    · by_cases hn : j.val+1 < n <;> simp [seed, hn]
    · intro b a ha
      obtain ⟨hLt,hLe⟩ := hQueued b a ha
      exact ⟨hLt, Nat.le_succ_of_le hLe⟩
    · intro a b ha
      obtain ⟨hLe,_⟩ := hEdge a b ha
      refine ⟨Nat.le_succ_of_le hLe, fun he => ?_⟩
      change b.val = j.val+1 at he
      omega
  | cons x rest =>
    change Valid ⟨_, j.val, x::rest, _, _, _, _⟩ next
    refine ⟨hRep, hPositive, ?_, ?_, ?_, hPendingNd.2, hQueued, hEdge, hDistinct⟩
    · have hj := j.isLt
      simp
    · intro a ha
      simpa [hTarget] using h.sources a (hTail a ha)
    · intro a ha b hb
      rcases (hMember b a).mp hb with hOld | ⟨rfl,rfl⟩
      · exact h.free a (hTail a ha) _ hOld
      · exact hPendingNd.1 ha

private theorem pop_valid {s : State n} {rows : Fin n → List (Fin n)} (h : Valid s rows)
    {i j first : Fin n} {rest tail : List (Fin n)} (hPending : s.pending = i::rest)
    (hTarget : s.target = j.val) (hRow : rows i = first::tail) :
    Valid {s with queues := s.queues.popKnown i first, pending := first::i::rest}
      (edit rows i tail) := by
  let next := edit rows i tail
  have hOwned : first ∈ rows i := by simp [hRow]
  have hSubset : ∀ b a, a ∈ next b → a ∈ rows b := by
    intro b a ha
    by_cases he : b = i
    · subst b
      rw [hRow]
      exact List.mem_cons_of_mem _ (by simpa [next, edit] using ha)
    · simpa [next, edit, he] using ha
  have hDistinctTail : first ∉ tail := by
    have hNd := h.queues.distinct i
    rw [hRow, List.nodup_cons] at hNd
    exact hNd.1
  have hi : i ∈ s.pending := by simp [hPending]
  have hiTarget : i.val < s.target := h.sources i hi
  have hFirst : first.val < i.val := (h.queueOrder i first hOwned).1
  have hSep : first ∉ s.pending := fun he => h.free first he i hOwned
  have hNonempty : s.target < n := by simp [hTarget]
  let moved : State n := {s with queues := s.queues.popKnown i first, pending := first::i::rest}
  change Valid moved next
  refine ⟨h.queues.pop hRow, h.positive, ?_, ?_, ?_, ?_, ?_, ?_, h.distinct⟩
  · simp [moved, Nat.not_le.mpr hNonempty]
  · intro a ha
    change a ∈ first::i::rest at ha
    rcases List.mem_cons.mp ha with he | hOld
    · change a.val < s.target
      rw [he]
      omega
    · exact h.sources a (hPending.symm ▸ hOld)
  · intro a ha b hb
    change a ∈ first::i::rest at ha
    rcases List.mem_cons.mp ha with he | hOld
    · have hOwner := h.queues.unique b i a (hSubset b a hb) (he.symm ▸ hOwned)
      subst b
      have hMem : a ∈ tail := by simpa [next, edit] using hb
      exact hDistinctTail (he ▸ hMem)
    · exact h.free a (hPending.symm ▸ hOld) b (hSubset b a hb)
  · change (first::i::rest).Nodup
    rw [← hPending, List.nodup_cons]
    exact ⟨hSep,h.pendingDistinct⟩
  · exact fun b a ha => h.queueOrder b a (hSubset b a ha)
  · intro a b ha
    obtain ⟨hLe,hRowOwn⟩ := h.edgeOrder a b ha
    refine ⟨hLe, fun he => ?_⟩
    have hNe : b ≠ i := fun hb => by
      have he' := congrArg Fin.val hb
      change b.val = s.target at he
      omega
    simpa [next, edit, hNe] using hRowOwn he

private theorem probe_valid (leftTurn : Fin n → Fin n → Fin n → Bool)
    {s : State n} {rows : Fin n → List (Fin n)} (h : Valid s rows)
    {i j : Fin n} {rest : List (Fin n)} (hPending : s.pending = i::rest)
    (hTarget : s.target = j.val) : ∃ next, Valid (probe leftTurn s i j rest) next := by
  cases hh : s.queues.heads.get i with
  | none => exact ⟨_, by simpa only [probe, hh] using record_valid h hPending hTarget⟩
  | some first =>
    cases ht : leftTurn first i j
    · exact ⟨_, by simpa [probe, hh, ht] using record_valid h hPending hTarget⟩
    · have hHead : (rows i).head? = some first := (h.queues.heads i).symm.trans hh
      obtain ⟨tail,hRow⟩ := List.head?_eq_some_iff.mp hHead
      exact ⟨_, by simpa [probe, hh, ht] using pop_valid h hPending hTarget hRow⟩

private structure Sound (visible : Fin n → Fin n → Prop)
    (s : State n) (rows : Fin n → List (Fin n)) : Prop where
  recorded : ∀ a b, (a,b) ∈ s.edges → visible a b
  queued : ∀ b a, a ∈ rows b → visible a b
  pending : ∀ a ∈ s.pending, ∀ j : Fin n, s.target = j.val → visible a j

private theorem initial_sound (visible : Fin n → Fin n → Prop)
    (hAdjacent : ∀ a b : Fin n, a.val+1 = b.val → visible a b) :
    Sound visible (initial n) (fun _ => []) := by
  refine ⟨fun a b he => (List.not_mem_nil he).elim, fun b a he => (List.not_mem_nil he).elim, ?_⟩
  intro a ha j hj
  change a ∈ seed n 1 at ha
  change 1 = j.val at hj
  have hOne : 1 < n := by rw [hj]; exact j.isLt
  have he : a.val = 0 := by
    simpa [seed, hOne, Fin.ext_iff] using ha
  exact hAdjacent a j (by omega)

private theorem record_sound {visible : Fin n → Fin n → Prop}
    (hAdjacent : ∀ a b : Fin n, a.val+1 = b.val → visible a b)
    {s : State n} {rows : Fin n → List (Fin n)} (h : Sound visible s rows)
    {i j : Fin n} {rest : List (Fin n)} (hPending : s.pending = i::rest) (hTarget : s.target = j.val) :
    Sound visible (record s i j rest) (edit rows j (rows j ++ [i])) := by
  have hEdge := h.pending i (show i ∈ s.pending by simp [hPending]) j hTarget
  refine ⟨?_, ?_, ?_⟩
  · intro a b ha
    change (a,b) ∈ (i,j)::s.edges at ha
    rcases List.mem_cons.mp ha with hNew | hOld
    · cases hNew
      exact hEdge
    · exact h.recorded a b hOld
  · intro b a ha
    by_cases hEq : b = j
    · subst b
      simp only [edit, ite_true, List.mem_append, List.mem_singleton] at ha
      rcases ha with hOld | rfl
      · exact h.queued j a hOld
      · exact hEdge
    · exact h.queued b a (by simpa [edit,hEq] using ha)
  · intro a ha next hNext
    cases rest with
    | nil =>
      change a ∈ seed n (j.val+1) at ha
      change j.val+1 = next.val at hNext
      have hLt : j.val+1 < n := by rw [hNext]; exact next.isLt
      have he : a.val = j.val := by simpa [seed, hLt, Fin.ext_iff] using ha
      exact hAdjacent a next (by omega)
    | cons b rest =>
      change a ∈ b::rest at ha
      change j.val = next.val at hNext
      exact h.pending a (hPending.symm ▸ List.mem_cons_of_mem _ ha) next (hTarget.trans hNext)

private theorem pop_sound {visible : Fin n → Fin n → Prop}
    {s : State n} {rows : Fin n → List (Fin n)} (h : Sound visible s rows)
    {i first : Fin n} {rest tail : List (Fin n)} (hPending : s.pending = i::rest)
    (hFirst : ∀ j : Fin n, s.target = j.val → visible first j) (hRow : rows i = first::tail) :
    Sound visible {s with queues := s.queues.popKnown i first, pending := first::i::rest}
      (edit rows i tail) := by
  refine ⟨h.recorded, ?_, ?_⟩
  · intro b a ha
    by_cases hEq : b = i
    · subst b
      apply h.queued i a
      rw [hRow]
      exact List.mem_cons_of_mem _ (by simpa [edit] using ha)
    · exact h.queued b a (by simpa [edit,hEq] using ha)
  · intro a ha j hj
    change a ∈ first::i::rest at ha
    rcases List.mem_cons.mp ha with rfl | hOld
    · exact hFirst j hj
    · exact h.pending a (hPending.symm ▸ hOld) j hj

private theorem probe_sound (leftTurn : Fin n → Fin n → Fin n → Bool)
    (visible : Fin n → Fin n → Prop)
    (hAdjacent : ∀ a b : Fin n, a.val+1 = b.val → visible a b)
    (hCombine : ∀ a b c, visible a b → visible b c → leftTurn a b c = true → visible a c)
    {s : State n} {i j : Fin n} {rest : List (Fin n)}
    (h : ∃ rows, Valid s rows ∧ Sound visible s rows)
    (hPending : s.pending = i::rest) (hTarget : s.target = j.val) :
    ∃ rows, Valid (probe leftTurn s i j rest) rows ∧ Sound visible (probe leftTurn s i j rest) rows := by
  obtain ⟨rows,hValid,hSound⟩ := h
  have hRecord : Valid (record s i j rest) (edit rows j (rows j ++ [i])) ∧
      Sound visible (record s i j rest) (edit rows j (rows j ++ [i])) :=
    ⟨record_valid hValid hPending hTarget, record_sound hAdjacent hSound hPending hTarget⟩
  cases hh : s.queues.heads.get i with
  | none => exact ⟨_, by simpa only [probe, hh] using hRecord⟩
  | some first =>
    cases ht : leftTurn first i j
    · exact ⟨_, by simpa [probe, hh, ht] using hRecord⟩
    · have hHead : (rows i).head? = some first := (hValid.queues.heads i).symm.trans hh
      obtain ⟨tail,hRow⟩ := List.head?_eq_some_iff.mp hHead
      have hFirst (k : Fin n) (hk : s.target = k.val) : visible first k := by
        have he : j = k := Fin.ext (hTarget.symm.trans hk)
        subst k
        exact hCombine first i j (hSound.queued i first (by simp [hRow]))
          (hSound.pending i (by simp [hPending]) j hTarget) ht
      refine ⟨edit rows i tail, ?_⟩
      simpa [probe, hh, ht] using
        (And.intro (pop_valid hValid hPending hTarget hRow) (pop_sound hSound hPending hFirst hRow))

def mass (s : State n) : Nat := 2*s.edges.length+s.pending.length+(n-(s.target+1))

private theorem record_mass (s : State n) (i j : Fin n) (rest : List (Fin n))
    (h : s.pending = i::rest) (hTarget : s.target = j.val) :
    mass (record s i j rest) = mass s+1 := by
  cases rest with
  | nil =>
    have hj := j.isLt
    by_cases hNext : j.val+1 < n <;> simp [mass, record, h, hTarget, seed, hNext] <;> omega
  | cons x rest => simp [mass, record, h, hTarget]; omega

private theorem probe_mass (leftTurn : Fin n → Fin n → Fin n → Bool) (s : State n)
    (i j : Fin n) (rest : List (Fin n)) (h : s.pending = i::rest) (hTarget : s.target = j.val) :
    mass (probe leftTurn s i j rest) = mass s+1 := by
  cases hh : s.queues.heads.get i with
  | none => simpa only [probe, hh] using record_mass s i j rest h hTarget
  | some a =>
    cases ht : leftTurn a i j
    · simpa [probe, hh, ht] using record_mass s i j rest h hTarget
    · simp [probe, hh, ht, mass, h]
      omega

/-- Use a pending probe stack so that each loop iteration performs a bounded
    number of array operations. A successful front advances before its caller. -/
def run (leftTurn : Fin n → Fin n → Fin n → Bool) : Nat → State n → Cost.Counted (State n)
  | 0, s => ⟨s,4⟩
  | fuel+1, s =>
    if h : s.target < n then
      match s.pending with
      | [] => ⟨s,4⟩
      | i::rest =>
        let next := run leftTurn fuel (probe leftTurn s i ⟨s.target,h⟩ rest)
        ⟨next.out,next.steps+64⟩
    else ⟨s,4⟩

private theorem run_preserves (leftTurn : Fin n → Fin n → Fin n → Bool) (fuel : Nat)
    (invariant : State n → Prop)
    (hStep : ∀ s i j rest, invariant s → s.pending = i::rest → s.target = j.val →
      invariant (probe leftTurn s i j rest)) (s : State n) (h : invariant s) :
    invariant (run leftTurn fuel s).out := by
  induction fuel generalizing s with
  | zero => exact h
  | succ fuel ih =>
    by_cases hTarget : s.target < n
    · cases hPending : s.pending with
      | nil => simpa [run, hTarget, hPending] using h
      | cons i rest =>
        let j : Fin n := ⟨s.target,hTarget⟩
        have hNext := hStep s i j rest h hPending rfl
        simpa [run, hTarget, hPending, j] using ih _ hNext
    · simpa [run, hTarget] using h

private theorem run_valid (leftTurn : Fin n → Fin n → Fin n → Bool) (fuel : Nat)
    {s : State n} {rows : Fin n → List (Fin n)} (h : Valid s rows) :
    ∃ next, Valid (run leftTurn fuel s).out next :=
  run_preserves leftTurn fuel (fun s => ∃ rows, Valid s rows)
    (fun _ _ _ _ ⟨_, h⟩ hPending hTarget => probe_valid leftTurn h hPending hTarget) s ⟨rows,h⟩

private theorem full_fuel_if_open (leftTurn : Fin n → Fin n → Fin n → Bool) (fuel : Nat)
    (s : State n) (hOpen : (run leftTurn fuel s).out.target < n)
    (hPending : (run leftTurn fuel s).out.pending ≠ []) :
    (run leftTurn fuel s).steps = 64*fuel+4 := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    by_cases hTarget : s.target < n
    · cases h : s.pending with
      | nil => simp [run, hTarget, h] at hPending
      | cons i rest =>
        let next := probe leftTurn s i ⟨s.target,hTarget⟩ rest
        have he := ih next (by simpa [run, hTarget, h, next] using hOpen)
          (by simpa [run, hTarget, h, next] using hPending)
        simp only [run, dite_eq_left hTarget, h]
        change (run leftTurn fuel next).steps+64 = _
        rw [he, Nat.mul_succ]
    · simp [run, hTarget] at hOpen

theorem run_steps_mass (leftTurn : Fin n → Fin n → Fin n → Bool) (fuel : Nat) (s : State n) :
    (run leftTurn fuel s).steps + 64*mass s = 64*mass (run leftTurn fuel s).out + 4 := by
  induction fuel generalizing s with
  | zero => simp [run, Nat.add_comm]
  | succ fuel ih =>
    by_cases hTarget : s.target < n
    · cases h : s.pending with
      | nil => simp [run, hTarget, h, Nat.add_comm]
      | cons i rest =>
        let j : Fin n := ⟨s.target,hTarget⟩
        let next := run leftTurn fuel (probe leftTurn s i j rest)
        have hBudget : next.steps + 64*mass (probe leftTurn s i j rest) = 64*mass next.out+4 := ih _
        have hMass := probe_mass leftTurn s i j rest h (show s.target = j.val by rfl)
        simp only [run, dite_eq_left hTarget, h]
        change next.steps+64+64*mass s = 64*mass next.out+4
        simp only [hMass, Nat.mul_add, Nat.mul_one] at hBudget
        omega
    · simp [run, hTarget, Nat.add_comm]

/-- The quadratic fuel is a safety cap. On completion, the steps are charged
    to reported edges, regardless of the magnitude of the cap. -/
def report (leftTurn : Fin n → Fin n → Fin n → Bool) : Cost.Counted (State n) :=
  let result := run leftTurn (2*(n*n)+2*n+1) (initial n)
  ⟨result.out,result.steps+64*n+16⟩

theorem report_sound (leftTurn : Fin n → Fin n → Fin n → Bool)
    (visible : Fin n → Fin n → Prop)
    (hAdjacent : ∀ a b : Fin n, a.val+1 = b.val → visible a b)
    (hCombine : ∀ a b c, visible a b → visible b c → leftTurn a b c = true → visible a c) :
    ∀ a b, (a,b) ∈ (report leftTurn).out.edges → visible a b := by
  let invariant (s : State n) := ∃ rows, Valid s rows ∧ Sound visible s rows
  have hStep : ∀ s i j rest, invariant s → s.pending = i::rest → s.target = j.val →
      invariant (probe leftTurn s i j rest) :=
    fun _ _ _ _ => probe_sound leftTurn visible hAdjacent hCombine
  have hStart : invariant (initial n) := ⟨_, initial_valid n, initial_sound visible hAdjacent⟩
  obtain ⟨_,_,hSound⟩ := run_preserves leftTurn (2*(n*n)+2*n+1) invariant hStep (initial n) hStart
  exact hSound.recorded

theorem report_complete (leftTurn : Fin n → Fin n → Fin n → Bool) :
    n ≤ (report leftTurn).out.target ∧ (report leftTurn).out.pending = [] ∧
      (report leftTurn).out.edges.Nodup := by
  let fuel := 2*(n*n)+2*n+1
  let result := run leftTurn fuel (initial n)
  obtain ⟨rows,hValid⟩ := run_valid leftTurn fuel (initial_valid n)
  have hDone : n ≤ result.out.target := by
    by_contra hn
    have hOpen : result.out.target < n := Nat.lt_of_not_ge hn
    have hPending : result.out.pending ≠ [] := fun he => hn (hValid.live.mp he)
    have hFull : result.steps = 64*fuel+4 := full_fuel_if_open leftTurn fuel _ hOpen hPending
    have hMass : result.steps+64*mass (initial n) = 64*mass result.out+4 := run_steps_mass _ _ _
    have hEdges : result.out.edges.length ≤ n*n := by
      have hNd : result.out.edges.Nodup := hValid.distinct
      rw [← List.toFinset_card_of_nodup hNd]
      simpa only [Fintype.card_prod, Fintype.card_fin] using Finset.card_le_univ result.out.edges.toFinset
    have hStack : result.out.pending.length ≤ n := by
      have hNd : result.out.pending.Nodup := hValid.pendingDistinct
      rw [← List.toFinset_card_of_nodup hNd]
      simpa only [Fintype.card_fin] using Finset.card_le_univ result.out.pending.toFinset
    have hRest : n-(result.out.target+1) ≤ n := Nat.sub_le _ _
    have hMax : mass result.out ≤ fuel-1 := by
      simp only [mass, fuel, Nat.add_sub_cancel]
      omega
    omega
  exact ⟨hDone, hValid.live.mpr hDone, hValid.distinct⟩

theorem report_steps (leftTurn : Fin n → Fin n → Fin n → Bool) :
    (report leftTurn).steps ≤ 128*(report leftTurn).out.edges.length+64*n+20 := by
  obtain ⟨hDone,hEmpty,_⟩ := report_complete leftTurn
  let result := run leftTurn (2*(n*n)+2*n+1) (initial n)
  have h : result.steps + 64*mass (initial n) = 64*mass result.out+4 := run_steps_mass _ _ _
  have hOut : result.out.pending = [] := hEmpty
  have hNone : n-(result.out.target+1) = 0 := by
    have hTarget : n ≤ result.out.target := hDone
    omega
  simp only [mass,hOut,List.length_nil,Nat.add_zero,hNone] at h
  change result.steps+64*n+16 ≤ _
  change _ ≤ 128*result.out.edges.length+64*n+20
  simp only [← Nat.mul_assoc] at h
  omega

open EmptyTriangleOrderedForest (Parents Frontier)
open EmptyTriangleLatestNeighbors (Rules)
open EmptyTriangleStageRows (AtTarget)

private def branches (j : Fin n) (rows : Fin n → List (Fin n)) (b : Fin n) : List (Fin n) :=
  if b = j then [] else rows b

private structure Phase (visible : Fin n → Fin n → Prop) (turn : Fin n → Fin n → Fin n → Bool)
    (j : Fin n) (p : Parents (Fin n)) (rows : Fin n → List (Fin n))
    (pending reported : List (Fin n)) : Prop where
  models : EmptyTriangleLatestNeighbors.Represents visible j.val p
  owned : AtTarget rows j p pending reported
  frontier : Frontier p (branches j rows) pending reported
  sorted : ∀ k, (rows k).Pairwise (· < ·)
  blocked : ∀ b ∈ reported, ∀ a ∈ rows b, turn a b j ≠ true
  root : ∀ a : Fin n, a.val+1 = j.val → a ∈ pending ∨ a ∈ reported

private theorem Phase.branch_owner {visible : Fin n → Fin n → Prop} {turn : Fin n → Fin n → Fin n → Bool}
    {j : Fin n} {p : Parents (Fin n)} {rows : Fin n → List (Fin n)} {pending reported : List (Fin n)}
    (h : Phase visible turn j p rows pending reported) :
    ∀ b a, a ∈ branches j rows b → p.next a = some b := by
  intro b a ha
  by_cases hb : b = j
  · simp [branches,hb] at ha
  · have hmem : a ∈ rows b := by simpa [branches,hb] using ha
    exact (by simpa [hb] using (h.owned b a).mp hmem :
      p.next a = some b ∧ a ∉ pending ∧ a ∉ reported).1

private theorem Phase.descend {visible : Fin n → Fin n → Prop} {turn : Fin n → Fin n → Fin n → Bool}
    {j i first : Fin n} {p : Parents (Fin n)} {rows : Fin n → List (Fin n)} {rest tail reported : List (Fin n)}
    (h : Phase visible turn j p rows (i::rest) reported) (hi : i ≠ j) (hRow : rows i = first::tail)
    (hNd : first ∉ tail) : Phase visible turn j p (edit rows i tail) (first::i::rest) reported := by
  let next := edit rows i tail
  have hSubset : ∀ b a, a ∈ next b → a ∈ rows b := by
    intro b a ha
    by_cases he : b = i
    · subst b
      exact hRow.symm ▸ List.mem_cons_of_mem _ (by simpa [next,edit] using ha)
    · simpa [next,edit,he] using ha
  have hBranchSubset : ∀ b a, a ∈ branches j next b → a ∈ branches j rows b := by
    intro b a ha
    by_cases he : b = j
    · simp [branches,he] at ha
    · simpa [branches,he] using hSubset b a (by simpa [branches,he] using ha)
  refine ⟨h.models, h.owned.descend hi hRow hNd, ?_, ?_, ?_, ?_⟩
  · apply h.frontier.descend h.branch_owner (children := tail)
    · simp [branches,hi,hRow]
    · simpa [branches,hi] using h.sorted i
    · simp [branches,edit,hi]
    · exact hBranchSubset
  · intro b
    by_cases he : b = i
    · subst b
      have hs := h.sorted i
      rw [hRow, List.pairwise_cons] at hs
      simpa [next,edit] using hs.2
    · simpa [next,edit,he] using h.sorted b
  · exact fun b hb a ha => h.blocked b hb a (hSubset b a ha)
  · intro a ha
    exact (h.root a ha).imp (List.mem_cons_of_mem _) id

private theorem Phase.emit {visible : Fin n → Fin n → Prop} {turn : Fin n → Fin n → Fin n → Bool}
    {j i : Fin n} {p : Parents (Fin n)} {rows : Fin n → List (Fin n)} {rest reported : List (Fin n)}
    (h : Phase visible turn j p rows (i::rest) reported) (hStop : ∀ a ∈ rows i, turn a i j ≠ true)
    (hVisible : ∀ a ∈ reported, visible a j) (rules : Rules visible turn) (hi : i ≠ j) :
    Phase visible turn j p (edit rows j (rows j ++ [i])) rest (i::reported) := by
  let next := edit rows j (rows j ++ [i])
  have hBranches : branches j next = branches j rows := by
    funext b
    by_cases hb : b = j <;> simp [branches,next,edit,hb]
  refine ⟨h.models, h.owned.emit, ?_, ?_, ?_, ?_⟩
  · rw [show branches j (edit rows j (rows j ++ [i])) = branches j rows from hBranches]
    exact h.frontier.emit h.branch_owner
  · intro b
    by_cases hb : b = j
    · subst b
      simp only [edit, ite_true, List.pairwise_append]
      refine ⟨h.sorted j, by simp, ?_⟩
      intro a ha x hx
      have haSeen : a ∈ reported := by simpa using (h.owned j a).mp ha
      simp only [List.mem_singleton] at hx
      subst x
      exact h.frontier.earlier a haSeen i List.mem_cons_self
    · simpa [edit,hb] using h.sorted b
  · intro b hb a ha
    rcases List.mem_cons.mp hb with he | hOld
    · subst b
      exact hStop a (by simpa [edit,hi] using ha)
    · have hbNe : b ≠ j := (rules.ordered b j (hVisible b hOld)).ne
      exact h.blocked b hOld a (by simpa [edit,hbNe] using ha)
  · intro a ha
    rcases h.root a ha with hPending | hReported
    · rcases List.mem_cons.mp hPending with he | hTail
      · exact Or.inr (List.mem_cons.mpr (Or.inl he))
      · exact Or.inl hTail
    · exact Or.inr (List.mem_cons_of_mem _ hReported)

private theorem Phase.advance {visible : Fin n → Fin n → Prop} {turn : Fin n → Fin n → Fin n → Bool}
    {j k : Fin n} {p : Parents (Fin n)} {rows : Fin n → List (Fin n)} {reported : List (Fin n)}
    (h : Phase visible turn j p rows [] reported) (rules : Rules visible turn)
    (hReported : ∀ a, a ∈ reported ↔ visible a j) (hStep : j.val+1 = k.val) :
    Phase visible turn k (EmptyTriangleLatestNeighbors.advance rules p j h.models) rows [j] [] := by
  refine ⟨by simpa only [hStep] using EmptyTriangleLatestNeighbors.advance_represents rules p j h.models,
    h.owned.advance rules hStep h.models hReported, Frontier.initial _ _ _, h.sorted, ?_, ?_⟩
  · intro b hb
    exact (List.not_mem_nil hb).elim
  · intro a ha
    have he : a = j := Fin.ext (by omega)
    exact Or.inl (List.mem_singleton.mpr he)

private def Exact (visible : Fin n → Fin n → Prop) (turn : Fin n → Fin n → Fin n → Bool)
    (s : State n) : Prop :=
  ∃ rows, Valid s rows ∧ Sound visible s rows ∧
    (∀ k, ((s.incoming.get k).map Prod.fst).Pairwise (· > ·)) ∧
    (∀ k : Fin n, s.target < k.val → s.incoming.get k = []) ∧
    (∀ a b : Fin n, b.val < s.target → ((a,b) ∈ s.edges ↔ visible a b)) ∧
    ∀ j : Fin n, s.target = j.val → ∃ p reported, Phase visible turn j p rows s.pending reported ∧
      (∀ a, a ∈ reported ↔ (a,j) ∈ s.edges) ∧ reported = (s.incoming.get j).map Prod.fst

private theorem initial_incoming (k : Fin n) : (initial n).incoming.get k = [] := by
  change (Vector.replicate n ([] : List (Incidence n)))[k.val] = []
  simp

private theorem initial_exact {visible : Fin n → Fin n → Prop} {turn : Fin n → Fin n → Fin n → Bool}
    (rules : Rules visible turn) : Exact visible turn (initial n) := by
  refine ⟨fun _ => [], initial_valid n, initial_sound visible rules.adjacent,
    fun k => by simp [initial_incoming], fun k _ => initial_incoming k, ?_, ?_⟩
  · intro a b hb
    refine ⟨fun he => (List.not_mem_nil he).elim, fun he => ?_⟩
    have hLt : a.val < b.val := rules.ordered a b he
    change b.val < 1 at hb
    omega
  · intro j hj
    change 1 = j.val at hj
    have hRank : 1 < n := by rw [hj]; exact j.isLt
    let first : Fin n := ⟨0,by omega⟩
    have hSeed : (initial n).pending = [first] := by simp [initial,seed,hRank,first]
    refine ⟨EmptyTriangleLatestNeighbors.initialParents n, [], ?_, by simp [initial], by simp [initial_incoming]⟩
    rw [hSeed]
    refine ⟨?_, ?_, Frontier.initial _ _ _, fun _ => List.Pairwise.nil, ?_, ?_⟩
    · rw [← hj]
      exact EmptyTriangleLatestNeighbors.initial_represents rules
    · intro k a
      by_cases hk : k = j <;> simp [hk,EmptyTriangleLatestNeighbors.initialParents]
    · intro b hb
      exact (List.not_mem_nil hb).elim
    · intro a ha
      have he : a = first := Fin.ext (by change a.val = 0; omega)
      exact Or.inl (List.mem_singleton.mpr he)

private theorem record_exact {visible : Fin n → Fin n → Prop} {turn : Fin n → Fin n → Fin n → Bool}
    (rules : Rules visible turn) {s : State n} {i j : Fin n} {rest : List (Fin n)}
    (h : Exact visible turn s) (hPending : s.pending = i::rest) (hTarget : s.target = j.val)
    (hTest : ∀ a, s.queues.heads.get i = some a → turn a i j ≠ true) :
    Exact visible turn (record s i j rest) := by
  obtain ⟨rows,hValid,hSound,hSortIncoming,hEmptyIncoming,hPrior,hCurrent⟩ := h
  obtain ⟨p,reported,hPhase,hSeen,hMatch⟩ := hCurrent j hTarget
  rw [hPending] at hPhase
  have hi : i ∈ s.pending := by simp [hPending]
  have hIJ : i < j := by simpa [hTarget] using hValid.sources i hi
  let next := edit rows j (rows j ++ [i])
  have hNewValid := record_valid hValid hPending hTarget
  have hNewSound := record_sound rules.adjacent hSound hPending hTarget
  have hStop : ∀ a ∈ rows i, turn a i j ≠ true := by
    intro a ha haTurn
    have hSort := hPhase.sorted i
    cases hRow : rows i with
    | nil => simp [hRow] at ha
    | cons first tail =>
      rw [hRow, List.pairwise_cons] at hSort
      have hHead : s.queues.heads.get i = some first := by simp [hValid.queues.heads,hRow]
      apply hTest first hHead
      rcases List.mem_cons.mp (hRow ▸ ha) with he | hTail
      · subst a
        exact haTurn
      · have hFirst : visible first i := hSound.queued i first (by simp [hRow])
        exact rules.turnPrefix first a i j (hSort.1 a hTail) hFirst (hSound.queued i a ha) hIJ haTurn
  have hVs : ∀ a ∈ reported, visible a j := fun a ha => hSound.recorded a j ((hSeen a).mp ha)
  have hPhase' : Phase visible turn j p next rest (i::reported) := hPhase.emit hStop hVs rules hIJ.ne
  have hSeen' : ∀ a, a ∈ i::reported ↔ (a,j) ∈ (record s i j rest).edges := by
    intro a
    simp [record,hSeen]
  have hMatch' : i::reported = ((record s i j rest).incoming.get j).map Prod.fst := by simp [record,hMatch]
  have hSortIncoming' (k : Fin n) : (((record s i j rest).incoming.get k).map Prod.fst).Pairwise (· > ·) := by
    by_cases hk : k = j
    · subst k
      rw [← hMatch']
      exact hPhase'.frontier.ordered
    · simpa [record,hk] using hSortIncoming k
  have hEmptyIncoming' (k : Fin n) (hk : (record s i j rest).target < k.val) :
      (record s i j rest).incoming.get k = [] := by
    have hLe : j.val ≤ (record s i j rest).target := by cases rest <;> simp [record]
    have hLt : j.val < k.val := hLe.trans_lt hk
    have hNe : k ≠ j := fun he => by rw [he] at hLt; exact (Nat.lt_irrefl _) hLt
    simp [record,hNe,hEmptyIncoming k (by simpa [hTarget] using hLt)]
  have hOld : ∀ a b : Fin n, b ≠ j → ((a,b) ∈ (record s i j rest).edges ↔ (a,b) ∈ s.edges) := by
    intro a b hb
    simp [record,hb]
  refine ⟨next,hNewValid,hNewSound,hSortIncoming',hEmptyIncoming',?_⟩
  cases rest with
  | nil =>
    have hEqv : ∀ a, a ∈ i::reported ↔ visible a j := by
      intro a
      refine ⟨fun ha => hNewSound.recorded a j ((hSeen' a).mp ha), ?_⟩
      apply hPhase'.owned.coverage rules hPhase'.models _ hPhase'.blocked a
      intro b hb
      exact (hPhase'.root b hb).resolve_left List.not_mem_nil
    refine ⟨?_, ?_⟩
    · intro a b hb
      change b.val < j.val+1 at hb
      by_cases he : b = j
      · subst b
        exact (hSeen' a).symm.trans (hEqv a)
      · have hNeVal : b.val ≠ j.val := fun hv => he (Fin.ext hv)
        have hLt : b.val < s.target := by omega
        exact (hOld a b he).trans (hPrior a b hLt)
    · intro k hk
      change j.val+1 = k.val at hk
      have hkNe : j ≠ k := fun he => by have hv := congrArg Fin.val he; omega
      have hkLive : j.val+1 < n := by rw [hk]; exact k.isLt
      have hSeed : (record s i j []).pending = [j] := by simp [record,seed,hkLive]
      refine ⟨_,[], hSeed.symm ▸ hPhase'.advance rules hEqv hk, ?_, ?_⟩
      · intro a
        rw [hOld a k hkNe.symm]
        simp only [List.not_mem_nil, false_iff]
        intro he
        have hK := (hValid.edgeOrder a k he).1
        omega
      · have hEmpty := hEmptyIncoming k (by omega)
        simp [record,hkNe.symm,hEmpty]
  | cons x rest =>
    refine ⟨?_, ?_⟩
    · intro a b hb
      change b.val < j.val at hb
      have hNe : b ≠ j := fun he => by rw [he] at hb; exact (Nat.lt_irrefl _) hb
      exact (hOld a b hNe).trans (hPrior a b (by simpa [hTarget] using hb))
    · intro k hk
      change j.val = k.val at hk
      have he := Fin.ext hk
      subst k
      exact ⟨p,i::reported,hPhase',hSeen',hMatch'⟩

private theorem pop_exact {visible : Fin n → Fin n → Prop} {turn : Fin n → Fin n → Fin n → Bool}
    (rules : Rules visible turn) {s : State n} {i j first : Fin n} {rest : List (Fin n)}
    (h : Exact visible turn s) (hPending : s.pending = i::rest) (hTarget : s.target = j.val)
    (hHead : s.queues.heads.get i = some first) (hTurn : turn first i j = true) :
    Exact visible turn {s with queues := s.queues.popKnown i first, pending := first::i::rest} := by
  obtain ⟨rows,hValid,hSound,hSortIncoming,hEmptyIncoming,hPrior,hCurrent⟩ := h
  obtain ⟨p,reported,hPhase,hSeen,hMatch⟩ := hCurrent j hTarget
  have hListHead : (rows i).head? = some first := (hValid.queues.heads i).symm.trans hHead
  obtain ⟨tail,hRow⟩ := List.head?_eq_some_iff.mp hListHead
  have hNd := hValid.queues.distinct i
  rw [hRow, List.nodup_cons] at hNd
  have hi : i ∈ s.pending := by simp [hPending]
  have hIJ : i < j := by simpa [hTarget] using hValid.sources i hi
  have hFirst (k : Fin n) (hk : s.target = k.val) : visible first k := by
    have he : k = j := Fin.ext (hk.symm.trans hTarget)
    subst k
    exact rules.combine first i j (hSound.queued i first (by simp [hRow]))
      (hSound.pending i hi j hTarget) hTurn
  rw [hPending] at hPhase
  have hPhase' := hPhase.descend hIJ.ne hRow hNd.1
  refine ⟨edit rows i tail, pop_valid hValid hPending hTarget hRow, pop_sound hSound hPending hFirst hRow,
    hSortIncoming,hEmptyIncoming,hPrior, ?_⟩
  intro k hk
  change s.target = k.val at hk
  have he : k = j := Fin.ext (hk.symm.trans hTarget)
  subst k
  exact ⟨p,reported,hPhase',hSeen,hMatch⟩

private theorem probe_exact {visible : Fin n → Fin n → Prop} {turn : Fin n → Fin n → Fin n → Bool}
    (rules : Rules visible turn) {s : State n} {i j : Fin n} {rest : List (Fin n)}
    (h : Exact visible turn s) (hPending : s.pending = i::rest) (hTarget : s.target = j.val) :
    Exact visible turn (probe turn s i j rest) := by
  cases hh : s.queues.heads.get i with
  | none =>
    simp only [probe, hh]
    exact record_exact rules h hPending hTarget (by simp [hh])
  | some first =>
    cases ht : turn first i j
    · simp [probe,hh,ht]
      apply record_exact rules h hPending hTarget
      intro a ha
      have he : first = a := Option.some.inj (hh.symm.trans ha)
      subst a
      simp [ht]
    · simpa [probe,hh,ht] using pop_exact rules h hPending hTarget hh ht

/-- The actual output-sensitive queue run enumerates every edge of the
    supplied visibility relation exactly once. -/
theorem report_exact {visible : Fin n → Fin n → Prop} {turn : Fin n → Fin n → Fin n → Bool}
    (rules : Rules visible turn) :
    ∀ a b, (a,b) ∈ (report turn).out.edges ↔ visible a b := by
  have hDone := (report_complete turn).1
  obtain ⟨_,_,_,_,_,hPrior,_⟩ := run_preserves turn (2*(n*n)+2*n+1) (Exact visible turn)
    (fun _ _ _ _ => probe_exact rules) (initial n) (initial_exact rules)
  exact fun a b => hPrior a b (b.isLt.trans_le hDone)

theorem report_incoming_reverse_order {visible : Fin n → Fin n → Prop}
    {turn : Fin n → Fin n → Fin n → Bool} (rules : Rules visible turn) :
    ∀ k, (((report turn).out.incoming.get k).map Prod.fst).Pairwise (· > ·) := by
  obtain ⟨_,_,_,hSorted,_,_,_⟩ := run_preserves turn (2*(n*n)+2*n+1) (Exact visible turn)
    (fun _ _ _ _ => probe_exact rules) (initial n) (initial_exact rules)
  exact hSorted

/-- Specification of the emission stamps on the reverse-chronological log. -/
def stamps : List (Edge n) → List (Edge n × Nat)
  | [] => []
  | e::rest => (e,rest.length)::stamps rest

def incomingAt (q : Fin n) (es : List (Edge n × Nat)) : List (Incidence n) :=
  es.filterMap fun h => if h.1.2 = q then some (h.1.1,h.2) else none

def outgoingAt (p : Fin n) (es : List (Edge n × Nat)) : List (Incidence n) :=
  es.filterMap fun h => if h.1.1 = p then some (h.1.2,h.2) else none

private structure Indexed (s : State n) : Prop where
  nextId : s.nextId = s.edges.length
  incoming : ∀ q, s.incoming.get q = incomingAt q (stamps s.edges)
  outgoing : ∀ p, s.outgoing.get p = outgoingAt p (stamps s.edges)

private theorem initial_indexed (n : Nat) : Indexed (initial n) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro q
    change (Vector.replicate n ([] : List (Incidence n)))[q.val] = []
    simp
  · intro p
    change (Vector.replicate n ([] : List (Incidence n)))[p.val] = []
    simp

private theorem record_indexed {s : State n} (h : Indexed s) (i j : Fin n) (rest : List (Fin n)) :
    Indexed (record s i j rest) := by
  refine ⟨by simp [record,h.nextId], ?_, ?_⟩
  · intro q
    by_cases hEq : q = j
    · subst q
      simp [record, incomingAt, stamps, h.nextId, h.incoming]
    · simp [record, incomingAt, stamps, h.incoming, hEq, Ne.symm hEq]
  · intro p
    by_cases hEq : p = i
    · subst p
      simp [record, outgoingAt, stamps, h.nextId, h.outgoing]
    · simp [record, outgoingAt, stamps, h.outgoing, hEq, Ne.symm hEq]

private theorem probe_indexed (turn : Fin n → Fin n → Fin n → Bool) {s : State n}
    (h : Indexed s) (i j : Fin n) (rest : List (Fin n)) : Indexed (probe turn s i j rest) := by
  cases hh : s.queues.heads.get i with
  | none => simpa only [probe, hh] using record_indexed h i j rest
  | some first =>
    cases ht : turn first i j
    · simpa [probe,hh,ht] using record_indexed h i j rest
    · simp only [probe, hh, ht, ite_true]
      exact ⟨h.nextId, h.incoming, h.outgoing⟩

theorem report_incidence_ids (turn : Fin n → Fin n → Fin n → Bool) :
    let s := (report turn).out
    s.nextId = s.edges.length ∧ (∀ q, s.incoming.get q = incomingAt q (stamps s.edges)) ∧
      (∀ p, s.outgoing.get p = outgoingAt p (stamps s.edges)) := by
  have h := run_preserves turn (2*(n*n)+2*n+1) Indexed
    (fun _ i j rest h _ _ => probe_indexed turn h i j rest) (initial n) (initial_indexed n)
  exact ⟨h.nextId, h.incoming, h.outgoing⟩

theorem incoming_id_iff (turn : Fin n → Fin n → Fin n → Bool) (i j : Fin n) (id : Nat) :
    (i,id) ∈ (report turn).out.incoming.get j ↔ ((i,j),id) ∈ stamps (report turn).out.edges := by
  rw [(report_incidence_ids turn).2.1 j]
  constructor
  · intro h
    obtain ⟨⟨⟨a,b⟩,stamp⟩,he,hf⟩ := List.mem_filterMap.mp h
    by_cases hEq : b = j
    · subst b
      simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at hf
      rcases hf with ⟨rfl,rfl⟩
      exact he
    · simp [hEq] at hf
  · intro h
    exact List.mem_filterMap.mpr ⟨((i,j),id), h, by simp⟩

theorem outgoing_id_iff (turn : Fin n → Fin n → Fin n → Bool) (i j : Fin n) (id : Nat) :
    (j,id) ∈ (report turn).out.outgoing.get i ↔ ((i,j),id) ∈ stamps (report turn).out.edges := by
  rw [(report_incidence_ids turn).2.2 i]
  constructor
  · intro h
    obtain ⟨⟨⟨a,b⟩,stamp⟩,he,hf⟩ := List.mem_filterMap.mp h
    by_cases hEq : a = i
    · subst a
      simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at hf
      rcases hf with ⟨rfl,rfl⟩
      exact he
    · simp [hEq] at hf
  · intro h
    exact List.mem_filterMap.mpr ⟨((i,j),id), h, by simp⟩

theorem stamp_lt {es : List (Edge n)} {e : Edge n} {id : Nat} (h : (e,id) ∈ stamps es) : id < es.length := by
  induction es with
  | nil => exact (List.not_mem_nil h).elim
  | cons a rest ih =>
    rcases List.mem_cons.mp h with he | he
    · have hs := congrArg Prod.snd he
      simp only [List.length_cons]
      omega
    · exact (ih he).trans (by simp)

private theorem stamp_edge_mem {es : List (Edge n)} {e : Edge n} {id : Nat} (h : (e,id) ∈ stamps es) : e ∈ es := by
  induction es with
  | nil => exact (List.not_mem_nil h).elim
  | cons a rest ih =>
    rcases List.mem_cons.mp h with he | he
    · exact List.mem_cons.mpr (Or.inl (congrArg Prod.fst he))
    · exact List.mem_cons_of_mem _ (ih he)

theorem incoming_edge_mem (turn : Fin n → Fin n → Fin n → Bool) {i j : Fin n} {id : Nat}
    (h : (i,id) ∈ (report turn).out.incoming.get j) : (i,j) ∈ (report turn).out.edges :=
  stamp_edge_mem ((incoming_id_iff turn i j id).mp h)

theorem outgoing_edge_mem (turn : Fin n → Fin n → Fin n → Bool) {i j : Fin n} {id : Nat}
    (h : (j,id) ∈ (report turn).out.outgoing.get i) : (i,j) ∈ (report turn).out.edges :=
  stamp_edge_mem ((outgoing_id_iff turn i j id).mp h)

private theorem Indexed.outgoing_edge {s : State n} (h : Indexed s) {i j : Fin n}
    (hInc : j ∈ (s.outgoing.get i).map Prod.fst) : (i,j) ∈ s.edges := by
  obtain ⟨⟨b,id⟩,hb,hbJ⟩ := List.mem_map.mp hInc
  change b = j at hbJ
  subst b
  rw [h.outgoing i] at hb
  obtain ⟨⟨⟨a,b⟩,stamp⟩,he,hf⟩ := List.mem_filterMap.mp hb
  by_cases hEq : a = i
  · subst a
    simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at hf
    rcases hf with ⟨rfl,rfl⟩
    exact stamp_edge_mem he
  · simp [hEq] at hf

private def OrderedOutgoing (s : State n) : Prop :=
  ∀ k, ((s.outgoing.get k).map Prod.fst).Pairwise (· > ·)

private theorem record_ordered_outgoing {s : State n} {rows : Fin n → List (Fin n)} {i j : Fin n}
    {rest : List (Fin n)} (h : OrderedOutgoing s) (hIndexed : Indexed s) (hValid : Valid s rows)
    (hPending : s.pending = i::rest) (hTarget : s.target = j.val) : OrderedOutgoing (record s i j rest) := by
  intro k
  by_cases hEq : k = i
  · subst k
    simp only [record, get_setAt, ite_true, List.map_cons, List.pairwise_cons]
    refine ⟨?_, h i⟩
    intro b hb
    have he := hIndexed.outgoing_edge hb
    have hLe : b.val ≤ j.val := by simpa [hTarget] using (hValid.edgeOrder i b he).1
    have hNe : b.val ≠ j.val := by
      intro heVal
      have hOwned := (hValid.edgeOrder i b he).2 (heVal.trans hTarget.symm)
      exact hValid.free i (by simp [hPending]) b hOwned
    change b.val < j.val
    exact lt_of_le_of_ne hLe hNe
  · simpa [record,hEq] using h k

theorem report_outgoing_reverse_order (turn : Fin n → Fin n → Fin n → Bool) :
    ∀ k, (((report turn).out.outgoing.get k).map Prod.fst).Pairwise (· > ·) := by
  let invariant (s : State n) := (∃ rows, Valid s rows) ∧ Indexed s ∧ OrderedOutgoing s
  have hStep : ∀ s i j rest, invariant s → s.pending = i::rest → s.target = j.val →
      invariant (probe turn s i j rest) := by
    intro s i j rest h hPending hTarget
    obtain ⟨⟨rows,hValid⟩,hIndexed,hOrdered⟩ := h
    refine ⟨probe_valid turn hValid hPending hTarget, probe_indexed turn hIndexed i j rest,?_⟩
    have hRecord := record_ordered_outgoing hOrdered hIndexed hValid hPending hTarget
    cases hh : s.queues.heads.get i with
    | none => simpa only [probe,hh] using hRecord
    | some a =>
      cases ht : turn a i j
      · simpa [probe,hh,ht] using hRecord
      · simpa [probe,hh,ht,OrderedOutgoing] using hOrdered
  have hStart : invariant (initial n) := ⟨⟨_,initial_valid n⟩,initial_indexed n,by
    intro k
    have hEmpty : (initial n).outgoing.get k = [] := by
      change (Vector.replicate n ([] : List (Incidence n)))[k.val] = []
      simp
    simp [hEmpty]⟩
  exact (run_preserves turn (2*(n*n)+2*n+1) invariant hStep (initial n) hStart).2.2

theorem stamp_unique_edge {es : List (Edge n)} {e f : Edge n} {id : Nat}
    (he : (e,id) ∈ stamps es) (hf : (f,id) ∈ stamps es) : e = f := by
  induction es with
  | nil => exact (List.not_mem_nil he).elim
  | cons a rest ih =>
    rcases List.mem_cons.mp he with hE | hE <;> rcases List.mem_cons.mp hf with hF | hF
    · exact (congrArg Prod.fst hE).trans (congrArg Prod.fst hF).symm
    · exact ((stamp_lt hF).ne (congrArg Prod.snd hE)).elim
    · exact ((stamp_lt hE).ne (congrArg Prod.snd hF)).elim
    · exact ih hE hF

theorem stamp_exists {es : List (Edge n)} {e : Edge n} (he : e ∈ es) :
    ∃ id, (e,id) ∈ stamps es := by
  induction es with
  | nil => exact (List.not_mem_nil he).elim
  | cons a rest ih =>
    rcases List.mem_cons.mp he with rfl | hOld
    · exact ⟨rest.length,List.mem_cons_self⟩
    · obtain ⟨id,h⟩ := ih hOld
      exact ⟨id,List.mem_cons_of_mem _ h⟩

private theorem stamps_length (es : List (Edge n)) : (stamps es).length = es.length := by
  induction es with
  | nil => rfl
  | cons a rest ih => simp [stamps,ih]

private theorem bucket_rows_volume {A B : Type} (key : A → Fin n) (value : A → B) (xs : List A) :
    (∑ i : Fin n, (xs.filterMap fun x => if key x = i then some (value x) else none).length) = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hRow (i : Fin n) :
        ((x::xs).filterMap fun w => if key w = i then some (value w) else none).length =
          (xs.filterMap fun w => if key w = i then some (value w) else none).length +
            if key x = i then 1 else 0 := by
      by_cases hEq : key x = i <;> simp [hEq]
    simp_rw [hRow]
    rw [Finset.sum_add_distrib, ih]
    have hUnit : (∑ i : Fin n, if key x = i then (1 : Nat) else 0) = 1 := by
      rw [Finset.sum_eq_single (key x)]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · intro h
        exact (h (Finset.mem_univ _)).elim
    rw [hUnit, List.length_cons]

/-- Both actual adjacency arrays contain one entry per reported edge. -/
theorem report_incidence_volume (turn : Fin n → Fin n → Fin n → Bool) :
    let s := (report turn).out
    (∑ q : Fin n, (s.incoming.get q).length) = s.edges.length ∧
      (∑ p : Fin n, (s.outgoing.get p).length) = s.edges.length := by
  let s := (report turn).out
  obtain ⟨_,hIn,hOut⟩ := report_incidence_ids turn
  change (∑ q : Fin n, (s.incoming.get q).length) = s.edges.length ∧
    (∑ p : Fin n, (s.outgoing.get p).length) = s.edges.length
  refine ⟨?_,?_⟩
  · simp_rw [show ∀ q, s.incoming.get q = incomingAt q (stamps s.edges) from hIn]
    exact (bucket_rows_volume (fun x : Edge n × Nat => x.1.2) (fun x => (x.1.1,x.2)) _).trans
      (stamps_length s.edges)
  · simp_rw [show ∀ p, s.outgoing.get p = outgoingAt p (stamps s.edges) from hOut]
    exact (bucket_rows_volume (fun x : Edge n × Nat => x.1.1) (fun x => (x.1.2,x.2)) _).trans
      (stamps_length s.edges)

end ConvexLean.EmptyTriangleQueues
