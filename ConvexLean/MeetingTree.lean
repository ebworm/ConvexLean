import ConvexLean.KineticLayer
import ConvexLean.Cost
import Mathlib.Data.List.Chain

/-! Cached adjacency candidates for the kinetic line order. A branch
    recomputes its cache using only the two child caches and their boundary
    pair. The event geometry below distinguishes pre- and post-event ties. -/
noncomputable section
namespace ConvexLean.MeetingTree

open scoped List
open ChainReplacement (Edge lineAt)
open Directions (Rightward edgeSlope)
open Cost (Counted)

variable {n : Nat}

/-- Adjacent pairs in the bottom-to-top order of the active lines. -/
def neighbors : List (Fin n) → List (Edge n)
  | [] => []
  | [_] => []
  | u :: v :: rest => (u, v) :: neighbors (v :: rest)

private def boundary (xs ys : List (Fin n)) : Option (Edge n) := do
  let u ← xs.getLast?
  let v ← ys.head?
  pure (u, v)

private theorem neighbors_append (xs ys : List (Fin n)) :
    neighbors (xs ++ ys) = neighbors xs ++ (boundary xs ys).toList ++ neighbors ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => cases ys <;> rfl
    | cons b xs => simpa [neighbors, boundary, List.getLast?_cons_cons] using congrArg ((a, b) :: ·) ih

theorem neighbors_append_boundary {xs ys : List (Fin n)} {u v : Fin n}
    (hLast : xs.getLast? = some u) (hFirst : ys.head? = some v) :
    neighbors (xs ++ ys) = neighbors xs ++ (u,v) :: neighbors ys := by
  rw [neighbors_append]
  simp [boundary,hLast,hFirst,List.append_assoc]

theorem neighbors_length (xs : List (Fin n)) : (neighbors xs).length = xs.length - 1 := by
  induction xs using List.twoStepInduction with
  | nil => rfl
  | singleton => rfl
  | cons_cons a b xs _ ih => simp [neighbors,ih b]

theorem neighbors_mem {xs : List (Fin n)} {u v : Fin n} :
    (u, v) ∈ neighbors xs ↔ ∃ pre post, xs = pre ++ u :: v :: post := by
  induction xs using List.twoStepInduction with
  | nil => simp [neighbors]
  | singleton a =>
    constructor
    · simp [neighbors]
    · rintro ⟨pre, post, h⟩
      have hh := congrArg List.length h
      simp at hh
      omega
  | cons_cons a b xs _ ih =>
    constructor
    · intro h
      rcases List.mem_cons.mp h with he | htail
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact ⟨[], xs, rfl⟩
      · obtain ⟨pre, post, h⟩ := (ih b).mp htail
        exact ⟨a :: pre, post, congrArg (a :: ·) h⟩
    · rintro ⟨pre, post, h⟩
      cases pre with
      | nil =>
        obtain ⟨ha, htail⟩ := List.cons.inj h
        obtain ⟨hb, _⟩ := List.cons.inj htail
        exact List.mem_cons.mpr (Or.inl (Prod.ext ha.symm hb.symm))
      | cons c pre =>
        have ht := (List.cons.inj h).2
        exact List.mem_cons.mpr (Or.inr ((ih b).mpr ⟨pre, post, ht⟩))

structure Meeting (n : Nat) where
  pair : Edge n
  time : ℝ

/-- The lower line can catch the upper one only when its x is smaller. -/
def meeting (P : Input n) (e : Edge n) : Option (Meeting n) :=
  if (P.pt e.1).1 < (P.pt e.2).1 then some ⟨e, edgeSlope P e⟩ else none

def timeOf (m : Option (Meeting n)) : WithTop ℝ :=
  match m with
  | none => ⊤
  | some t => (t.time : ℝ)

private def select (a b : Option (Meeting n)) : Option (Meeting n) :=
  match a, b with
  | none, b => b
  | some a, none => some a
  | some a, some b => if a.time ≤ b.time then some a else some b

private theorem time_select (a b : Option (Meeting n)) :
    timeOf (select a b) = min (timeOf a) (timeOf b) := by
  cases a with
  | none => simp [select, timeOf]
  | some a =>
    cases b with
    | none => simp [select, timeOf]
    | some b =>
      by_cases h : a.time ≤ b.time
      · simp [select, h, timeOf]
      · have hc : (b.time : WithTop ℝ) ≤ a.time := by simpa using (lt_of_not_ge h).le
        simp [select, h, timeOf, min_eq_right hc]

private theorem select_member {a b : Option (Meeting n)} {m : Meeting n}
    (h : select a b = some m) : a = some m ∨ b = some m := by
  cases a with
  | none => exact Or.inr h
  | some a =>
    cases b with
    | none => exact Or.inl h
    | some b =>
      by_cases ht : a.time ≤ b.time
      · exact Or.inl (by simpa [select, ht] using h)
      · exact Or.inr (by simpa [select, ht] using h)

private def minTime (P : Input n) : List (Edge n) → WithTop ℝ
  | [] => ⊤
  | e :: es => min (timeOf (meeting P e)) (minTime P es)

private theorem minTime_append (P : Input n) (es fs : List (Edge n)) :
    minTime P (es ++ fs) = min (minTime P es) (minTime P fs) := by
  induction es with
  | nil => simp [minTime]
  | cons a es ih => simp [minTime, ih, min_assoc]

private theorem minTime_le (P : Input n) {es : List (Edge n)} {e : Edge n} (he : e ∈ es) :
    minTime P es ≤ timeOf (meeting P e) := by
  induction es with
  | nil => simp at he
  | cons a es ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact min_le_left ..
    · exact (min_le_right _ _).trans (ih he)

private theorem le_minTime (P : Input n) (es : List (Edge n)) (s : WithTop ℝ)
    (h : ∀ e ∈ es, s ≤ timeOf (meeting P e)) : s ≤ minTime P es := by
  induction es with
  | nil => exact le_top
  | cons a es ih =>
    exact le_min (h a (by simp)) (ih fun e he => h e (List.mem_cons_of_mem _ he))

structure Cache (n : Nat) where
  first : Option (Fin n)
  last : Option (Fin n)
  next : Option (Meeting n)
  height : Nat
  count : Nat

private def between (P : Input n) (a b : Cache n) : Option (Meeting n) := do
  let u ← a.last
  let v ← b.first
  meeting P (u, v)

def combine (P : Input n) (a b : Cache n) : Cache n :=
  ⟨a.first.or b.first, b.last.or a.last, select a.next (select (between P a b) b.next),
    max a.height b.height + 1, a.count + b.count⟩

inductive Tree (n : Nat) where
  | nil
  | leaf (u : Fin n)
  | branch (left right : Tree n) (cache : Cache n)

def Tree.lines : Tree n → List (Fin n)
  | .nil => []
  | .leaf u => [u]
  | .branch left right _ => left.lines ++ right.lines

def Tree.root : Tree n → Cache n
  | .nil => ⟨none, none, none, 0, 0⟩
  | .leaf u => ⟨some u, some u, none, 1, 1⟩
  | .branch _ _ cache => cache

def join (P : Input n) (a b : Tree n) : Tree n := .branch a b (combine P a.root b.root)

inductive Valid (P : Input n) : Tree n → Prop
  | nil : Valid P .nil
  | leaf (u : Fin n) : Valid P (.leaf u)
  | join : Valid P a → Valid P b → Valid P (join P a b)

private theorem boundary_time (P : Input n) (xs ys : List (Fin n)) (a b : Cache n)
    (ha : a.last = xs.getLast?) (hb : b.first = ys.head?) :
    timeOf (between P a b) = minTime P (boundary xs ys).toList := by
  unfold between boundary
  rw [ha, hb]
  cases xs.getLast? with
  | none => rfl
  | some u =>
    cases ys.head? with
    | none => rfl
    | some v => simp [minTime]

private theorem boundary_member {P : Input n} {xs ys : List (Fin n)} {a b : Cache n}
    {m : Meeting n} (ha : a.last = xs.getLast?) (hb : b.first = ys.head?)
    (h : between P a b = some m) : m.pair ∈ (boundary xs ys).toList ∧ meeting P m.pair = some m := by
  unfold between at h
  rw [ha, hb] at h
  cases hu : xs.getLast? with
  | none => simp [hu] at h
  | some u =>
    cases hv : ys.head? with
    | none => simp [hu, hv] at h
    | some v =>
      have h' : meeting P (u, v) = some m := by simpa [hu, hv] using h
      have he : m.pair = (u, v) := by
        unfold meeting at h'
        split at h'
        · exact (congrArg Meeting.pair (Option.some.inj h')).symm
        · cases h'
      exact ⟨by simp [boundary, hu, hv, he], he.symm ▸ h'⟩

/-- Each cached minimum is the minimum over the actual adjacent leaf pairs,
    and every finite cached entry gives an adjacent witness for that time. -/
theorem root_spec {P : Input n} {t : Tree n} (h : Valid P t) :
    t.root.first = t.lines.head? ∧ t.root.last = t.lines.getLast? ∧
      timeOf t.root.next = minTime P (neighbors t.lines) ∧
      ∀ m, t.root.next = some m → m.pair ∈ neighbors t.lines ∧ meeting P m.pair = some m := by
  induction h with
  | nil => simp [Tree.root, Tree.lines, minTime, neighbors, timeOf]
  | leaf u => simp [Tree.root, Tree.lines, minTime, neighbors, timeOf]
  | @join a b ha hb iha ihb =>
    obtain ⟨haFirst, haLast, haTime, haPair⟩ := iha
    obtain ⟨hbFirst, hbLast, hbTime, hbPair⟩ := ihb
    refine ⟨?_, ?_, ?_, ?_⟩
    · change a.root.first.or b.root.first = (a.lines ++ b.lines).head?
      rw [haFirst, hbFirst, List.head?_append]
    · change b.root.last.or a.root.last = (a.lines ++ b.lines).getLast?
      rw [haLast, hbLast]
      cases h : b.lines with
      | nil => simp
      | cons _ _ => simp [List.getLast?_append_cons]
    · change timeOf (select a.root.next (select (between P a.root b.root) b.root.next)) =
        minTime P (neighbors (a.lines ++ b.lines))
      rw [time_select, time_select, haTime, hbTime, boundary_time P a.lines b.lines _ _ haLast hbFirst,
        neighbors_append, minTime_append, minTime_append]
      exact (min_assoc _ _ _).symm
    · intro m hm
      change select a.root.next (select (between P a.root b.root) b.root.next) = some m at hm
      change m.pair ∈ neighbors (a.lines ++ b.lines) ∧ meeting P m.pair = some m
      rw [neighbors_append]
      rcases select_member hm with hLeft | hElse
      · obtain ⟨he, hc⟩ := haPair m hLeft
        exact ⟨List.mem_append_left _ (List.mem_append_left _ he), hc⟩
      · rcases select_member hElse with hBoundary | hRight
        · obtain ⟨he, hc⟩ := boundary_member haLast hbFirst hBoundary
          exact ⟨List.mem_append_left _ (List.mem_append_right _ he), hc⟩
        · obtain ⟨he, hc⟩ := hbPair m hRight
          exact ⟨List.mem_append_right _ he, hc⟩

theorem root_time_le {P : Input n} {t : Tree n} (h : Valid P t) {e : Edge n}
    (he : e ∈ neighbors t.lines) : timeOf t.root.next ≤ timeOf (meeting P e) := by
  rw [(root_spec h).2.2.1]
  exact minTime_le P he

theorem le_root_time {P : Input n} {t : Tree n} (h : Valid P t) (s : WithTop ℝ)
    (hAdj : ∀ e ∈ neighbors t.lines, s ≤ timeOf (meeting P e)) : s ≤ timeOf t.root.next := by
  rw [(root_spec h).2.2.1]
  exact le_minTime P _ s hAdj

/-- Status order immediately before the meeting parameter. At a tie, x
    increases because the larger x belongs to the faster-descending line. -/
def Before (P : Input n) (time : ℝ) (u v : Fin n) : Prop :=
  lineAt P u time ≤ lineAt P v time ∧
    (lineAt P u time = lineAt P v time → (P.pt u).1 < (P.pt v).1)

/-- After the batch, equal-height insertions are ordered by decreasing x. -/
def After (P : Input n) (time : ℝ) (u v : Fin n) : Prop :=
  lineAt P u time ≤ lineAt P v time ∧
    (lineAt P u time = lineAt P v time → (P.pt v).1 < (P.pt u).1)

private theorem before_of_sublist {P : Input n} {time : ℝ} {xs : List (Fin n)} {u v : Fin n}
    (hBefore : xs.Pairwise (Before P time)) (hSub : [u, v] <+ xs) : Before P time u v :=
  List.pairwise_cons.mp (hBefore.sublist hSub) |>.1 v (by simp)

private theorem sublist_of_neighbor {xs : List (Fin n)} {u v : Fin n}
    (he : (u, v) ∈ neighbors xs) : [u, v] <+ xs := by
  obtain ⟨pre, post, rfl⟩ := neighbors_mem.mp he
  exact (((List.nil_sublist post).cons_cons v).cons_cons u).trans (List.sublist_append_right pre _)

theorem tied_pair_detected {P : Input n} {time : ℝ} {xs : List (Fin n)} {u v : Fin n}
    (hBefore : xs.Pairwise (Before P time)) (hSub : [u, v] <+ xs)
    (hTie : lineAt P u time = lineAt P v time) :
    ∃ e ∈ neighbors xs, meeting P e = some ⟨e, time⟩ := by
  by_contra! hNone
  let r : Fin n → Fin n → Prop := fun a b => lineAt P a time < lineAt P b time
  letI : IsTrans (Fin n) r := ⟨fun _ _ _ h₁ h₂ => h₁.trans h₂⟩
  have hChain : xs.IsChain r := List.isChain_iff_forall_rel_of_append_cons_cons.mpr (by
    intro a b pre post h
    have hAdj : (a, b) ∈ neighbors xs := neighbors_mem.mpr ⟨pre, post, h⟩
    have hBeforePair := before_of_sublist hBefore (sublist_of_neighbor hAdj)
    apply lt_of_le_of_ne hBeforePair.1
    intro he
    have hx := hBeforePair.2 he
    have hSlope := (ChainReplacement.meeting_iff hx).mp he
    exact hNone (a, b) hAdj (by simp [meeting, hx, hSlope]))
  have hs := (List.pairwise_cons.mp ((List.isChain_iff_pairwise.mp hChain).sublist hSub)).1 v (by simp)
  exact hs.ne hTie

theorem no_past_candidate {P : Input n} {time : ℝ} {xs : List (Fin n)}
    (hBefore : xs.Pairwise (Before P time)) (e : Edge n) (he : e ∈ neighbors xs) :
    (time : WithTop ℝ) ≤ timeOf (meeting P e) := by
  obtain ⟨u, v⟩ := e
  have hh := before_of_sublist hBefore (sublist_of_neighbor he)
  by_cases hx : (P.pt u).1 < (P.pt v).1
  · have hNow : time ≤ edgeSlope P (u, v) := by
      apply le_of_not_gt
      intro hp
      exact (ChainReplacement.higher_after_meeting hx hp).not_ge hh.1
    simpa [meeting, hx, timeOf] using (show (time : WithTop ℝ) ≤ edgeSlope P (u, v) by simpa using hNow)
  · simp [meeting, hx, timeOf]

theorem root_detects {P : Input n} {t : Tree n} {time : ℝ} {u v : Fin n}
    (h : Valid P t) (hBefore : t.lines.Pairwise (Before P time))
    (hSub : [u, v] <+ t.lines) (hTie : lineAt P u time = lineAt P v time) :
    timeOf t.root.next = (time : WithTop ℝ) := by
  obtain ⟨e, he, hm⟩ := tied_pair_detected hBefore hSub hTie
  have hu := root_time_le h he
  rw [hm] at hu
  exact le_antisymm hu (le_root_time h _ (no_past_candidate hBefore))

theorem strictly_future_candidate {P : Input n} {time : ℝ} {xs : List (Fin n)}
    (hAfter : xs.Pairwise (After P time)) (e : Edge n) (he : e ∈ neighbors xs) :
    (time : WithTop ℝ) < timeOf (meeting P e) := by
  obtain ⟨u, v⟩ := e
  have hSub := sublist_of_neighbor he
  have hh := List.pairwise_cons.mp (hAfter.sublist hSub) |>.1 v (by simp)
  by_cases hx : (P.pt u).1 < (P.pt v).1
  · have hNext : time < edgeSlope P (u, v) := by
      rcases lt_trichotomy time (edgeSlope P (u, v)) with h | h | h
      · exact h
      · have hTie := (ChainReplacement.meeting_iff hx).mpr h.symm
        exact (hx.not_gt (hh.2 hTie)).elim
      · exact ((ChainReplacement.higher_after_meeting hx h).not_ge hh.1).elim
    simpa [meeting, hx, timeOf] using (show (time : WithTop ℝ) < edgeSlope P (u, v) by simpa using hNext)
  · simp [meeting, hx, timeOf]

private theorem before_trans {P : Input n} {time : ℝ} {a b c : Fin n}
    (h₁ : Before P time a b) (h₂ : Before P time b c) : Before P time a c := by
  refine ⟨h₁.1.trans h₂.1, ?_⟩
  intro he
  have hab := h₁.1.antisymm (by rw [he]; exact h₂.1)
  have hbc := h₂.1.antisymm (by rw [← he]; exact h₁.1)
  exact (h₁.2 hab).trans (h₂.2 hbc)

private theorem pairwise_of_neighbors {r : Fin n → Fin n → Prop} [IsTrans (Fin n) r]
    {xs : List (Fin n)} (h : ∀ e ∈ neighbors xs, r e.1 e.2) : xs.Pairwise r :=
  List.isChain_iff_pairwise.mp (List.isChain_iff_forall_rel_of_append_cons_cons.mpr fun {u v pre post} he =>
    h (u, v) (neighbors_mem.mpr ⟨pre, post, he⟩))

/-- Advancing only as far as the root candidate preserves the active order.
    Catching pairs tie in increasing x at the new parameter. The other
    adjacent pairs acquire strict height separation as time advances. -/
theorem advance_before {P : Input n} {t : Tree n} {previous time : ℝ}
    (h : Valid P t) (hx : Function.Injective fun i => (P.pt i).1) (hn : t.lines.Nodup)
    (hAfter : t.lines.Pairwise (After P previous)) (hTime : previous < time)
    (hRoot : (time : WithTop ℝ) ≤ timeOf t.root.next) : t.lines.Pairwise (Before P time) := by
  letI : IsTrans (Fin n) (Before P time) := ⟨fun _ _ _ => before_trans⟩
  apply pairwise_of_neighbors
  intro e he
  obtain ⟨u, v⟩ := e
  have hSub := sublist_of_neighbor he
  have hOld := List.pairwise_cons.mp (hAfter.sublist hSub) |>.1 v (by simp)
  rcases lt_trichotomy (P.pt u).1 (P.pt v).1 with hlt | heq | hgt
  · have hBound := hRoot.trans (root_time_le h he)
    have hNext : time ≤ edgeSlope P (u, v) := by simpa [meeting, hlt, timeOf] using hBound
    refine ⟨?_, fun _ => hlt⟩
    apply sub_nonneg.mp
    rw [ChainReplacement.line_sub hlt]
    exact mul_nonneg (sub_nonneg.mpr hNext) (sub_nonneg.mpr hlt.le)
  · have hEq := hx heq
    have hDistinct := List.nodup_cons.mp (hn.sublist hSub) |>.1
    exact (hDistinct (by simp [hEq])).elim
  · have hDiff : lineAt P v time - lineAt P u time =
        (lineAt P v previous - lineAt P u previous) +
          (time - previous) * ((P.pt u).1 - (P.pt v).1) := by
      unfold ChainReplacement.lineAt
      ring
    have hLt : lineAt P u time < lineAt P v time := by
      apply sub_pos.mp
      rw [hDiff]
      exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hOld.1)
        (mul_pos (sub_pos.mpr hTime) (sub_pos.mpr hgt))
    exact ⟨hLt.le, fun he => (hLt.ne he).elim⟩

/-- After processing the last meeting at a given parameter, the remaining
    active heights are strictly increasing. This permits the later insertion
    phase to impose the opposite tie order. -/
theorem strict_after_meetings {P : Input n} {t : Tree n} {time : ℝ} (h : Valid P t)
    (hBefore : t.lines.Pairwise (Before P time)) (hDone : (time : WithTop ℝ) < timeOf t.root.next) :
    t.lines.Pairwise fun u v => lineAt P u time < lineAt P v time := by
  let r : Fin n → Fin n → Prop := fun u v => lineAt P u time < lineAt P v time
  letI : IsTrans (Fin n) r := ⟨fun _ _ _ h₁ h₂ => h₁.trans h₂⟩
  change t.lines.Pairwise r
  apply pairwise_of_neighbors
  intro e he
  obtain ⟨u, v⟩ := e
  have hb := before_of_sublist hBefore (sublist_of_neighbor he)
  apply lt_of_le_of_ne hb.1
  intro heq
  have hx := hb.2 heq
  have ht := (ChainReplacement.meeting_iff hx).mp heq
  have hBound := hDone.trans_le (root_time_le h he)
  simpa [meeting, hx, ht, timeOf] using hBound

/-- A saved path stores the untouched sibling at each edited ancestor. -/
inductive Sibling (n : Nat) where
  | onLeft (right : Tree n)
  | onRight (left : Tree n)

def Sibling.Valid (P : Input n) : Sibling n → Prop
  | .onLeft right => MeetingTree.Valid P right
  | .onRight left => MeetingTree.Valid P left

/-- Recompute the branch cache once for each ancestor on the saved path. -/
def rebuild (P : Input n) : Tree n → List (Sibling n) → Counted (Tree n)
  | t, [] => ⟨t, 4⟩
  | t, .onLeft right :: path =>
    let next := rebuild P (join P t right) path
    ⟨next.out, next.steps + 32⟩
  | t, .onRight left :: path =>
    let next := rebuild P (join P left t) path
    ⟨next.out, next.steps + 32⟩

theorem rebuild_valid {P : Input n} {t : Tree n} {path : List (Sibling n)}
    (h : Valid P t) (hp : ∀ s ∈ path, s.Valid P) : Valid P (rebuild P t path).out := by
  induction path generalizing t with
  | nil => exact h
  | cons s path ih =>
    have ht : ∀ s ∈ path, s.Valid P := fun c hc => hp c (List.mem_cons_of_mem _ hc)
    have hs := hp s (List.mem_cons_self ..)
    cases s with
    | onLeft right => exact ih (.join h hs) ht
    | onRight left => exact ih (.join hs h) ht

theorem rebuild_steps (P : Input n) (t : Tree n) (path : List (Sibling n)) :
    (rebuild P t path).steps = 32 * path.length + 4 := by
  induction path generalizing t with
  | nil => rfl
  | cons s path ih =>
    cases s <;> simp only [rebuild, ih, List.length_cons, Nat.mul_succ] <;> omega

end ConvexLean.MeetingTree

namespace ConvexLean.MeetingTree

open Cost (Counted)
open ChainReplacement (Edge)

variable {n : ℕ}

private def selectWith (le : Meeting n → Meeting n → Counted Bool) : Option (Meeting n) → Option (Meeting n) → Counted (Option (Meeting n))
  | none, b => ⟨b, 4⟩
  | some a, none => ⟨some a, 4⟩
  | some a, some b =>
    let check := le a b
    ⟨(if check.out then some a else some b), check.steps + 8⟩

private theorem selectWith_ref (P : Input n) (le : Meeting n → Meeting n → Counted Bool) (a b : Option (Meeting n))
    (ha : ∀ m, a = some m → meeting P m.pair = some m)
    (hb : ∀ m, b = some m → meeting P m.pair = some m)
    (hle : ∀ a b, meeting P a.pair = some a → meeting P b.pair = some b → ((le a b).out = true ↔ a.time ≤ b.time)) :
    (selectWith le a b).out = select a b := by
  cases a with
  | none => rfl
  | some x =>
    cases b with
    | none => rfl
    | some y =>
      have h := hle x y (ha x rfl) (hb y rfl)
      by_cases hOrder : x.time ≤ y.time
      · simp only [selectWith, select, ite_eq_left hOrder, ite_eq_left (h.mpr hOrder)]
      · simp only [selectWith, select, ite_eq_right hOrder, ite_eq_right (mt h.mp hOrder)]

private theorem selectWith_steps (le : Meeting n → Meeting n → Counted Bool) (bound : ℕ)
    (hFee : ∀ a b, (le a b).steps ≤ bound) (a b : Option (Meeting n)) : (selectWith le a b).steps ≤ bound+8 := by
  cases a with
  | none => change 4 ≤ _; omega
  | some x =>
    cases b with
    | none => change 4 ≤ _; omega
    | some y => exact Nat.add_le_add_right (hFee x y) 8

private def betweenWith (meet : Edge n → Counted (Option (Meeting n))) (a b : Cache n) : Counted (Option (Meeting n)) :=
  match a.last, b.first with
  | some u, some v => meet (u,v)
  | _, _ => ⟨none, 4⟩

private theorem betweenWith_ref (P : Input n) (meet : Edge n → Counted (Option (Meeting n)))
    (hm : ∀ e, (meet e).out = meeting P e) (a b : Cache n) : (betweenWith meet a b).out = between P a b := by
  cases ha : a.last <;> cases hb : b.first <;> simp [betweenWith, between, ha, hb, hm]

private theorem between_sound {P : Input n} {a b : Cache n} {m : Meeting n}
    (h : between P a b = some m) : meeting P m.pair = some m := by
  unfold between at h
  cases ha : a.last with
  | none => simp [ha] at h
  | some u =>
    cases hb : b.first with
    | none => simp [ha,hb] at h
    | some v =>
      have hMeet : meeting P (u,v) = some m := by simpa [ha,hb] using h
      have hPair : m.pair = (u,v) := by
        have he := hMeet
        unfold meeting at he
        split at he
        · cases he; rfl
        · cases he
      simpa only [hPair] using hMeet

def combineWith (meet : Edge n → Counted (Option (Meeting n))) (le : Meeting n → Meeting n → Counted Bool)
    (a b : Cache n) : Counted (Cache n) :=
  let adjacent := betweenWith meet a b
  let suffix := selectWith le adjacent.out b.next
  let all := selectWith le a.next suffix.out
  ⟨⟨a.first.or b.first, b.last.or a.last, all.out, max a.height b.height+1, a.count+b.count⟩,
    adjacent.steps + suffix.steps + all.steps + 20⟩

theorem combineWith_ref (P : Input n) (meet : Edge n → Counted (Option (Meeting n))) (le : Meeting n → Meeting n → Counted Bool)
    (hm : ∀ e, (meet e).out = meeting P e)
    (hle : ∀ a b, meeting P a.pair = some a → meeting P b.pair = some b → ((le a b).out = true ↔ a.time ≤ b.time))
    (a b : Cache n) (ha : ∀ m, a.next = some m → meeting P m.pair = some m)
    (hb : ∀ m, b.next = some m → meeting P m.pair = some m) :
    (combineWith meet le a b).out = combine P a b := by
  let adjacent := betweenWith meet a b
  let suffix := selectWith le adjacent.out b.next
  have hAdj : adjacent.out = between P a b := betweenWith_ref P meet hm a b
  have hAdjSound (m : Meeting n) (h : adjacent.out = some m) : meeting P m.pair = some m := between_sound (hAdj.symm.trans h)
  have hSuffix : suffix.out = select (between P a b) b.next := by
    have h := selectWith_ref P le adjacent.out b.next hAdjSound hb hle
    change suffix.out = _ at h
    rw [h, hAdj]
  have hs (m : Meeting n) (h : suffix.out = some m) : meeting P m.pair = some m := by
    have he := select_member (hSuffix.symm.trans h)
    exact he.elim between_sound (hb m)
  have hAll := selectWith_ref P le a.next suffix.out ha hs hle
  unfold combineWith combine
  change (⟨a.first.or b.first, b.last.or a.last, (selectWith le a.next suffix.out).out, max a.height b.height+1, a.count+b.count⟩ : Cache n) = _
  rw [hAll, hSuffix]

theorem combineWith_steps (meet : Edge n → Counted (Option (Meeting n))) (le : Meeting n → Meeting n → Counted Bool)
    (meetFee compareFee : ℕ) (hMeet : ∀ e, (meet e).steps ≤ meetFee) (hLe : ∀ a b, (le a b).steps ≤ compareFee) (a b : Cache n) :
    (combineWith meet le a b).steps ≤ max 4 meetFee + 2*(compareFee+8)+20 := by
  let adjacent := betweenWith meet a b
  let suffix := selectWith le adjacent.out b.next
  have hA : adjacent.steps ≤ max 4 meetFee := by
    cases ha : a.last <;> cases hb : b.first <;> simp only [adjacent, betweenWith, ha, hb]
    · exact Nat.le_max_left _ _
    · exact Nat.le_max_left _ _
    · exact Nat.le_max_left _ _
    · exact (hMeet _).trans (Nat.le_max_right _ _)
  have hB := selectWith_steps le compareFee hLe adjacent.out b.next
  have hC := selectWith_steps le compareFee hLe a.next suffix.out
  change adjacent.steps + (selectWith le adjacent.out b.next).steps + (selectWith le a.next suffix.out).steps + 20 ≤ _
  omega

end ConvexLean.MeetingTree
