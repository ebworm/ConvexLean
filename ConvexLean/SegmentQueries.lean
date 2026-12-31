import ConvexLean.QueryAggregates
import ConvexLean.Cost
import Mathlib.Data.Finset.Card

/-! Counted boundary queries on a cached segment tree. -/

namespace ConvexLean.QueryAggregates.SegmentQueries

open Cost (Counted)
open scoped List

def present (xs : List (Option ℕ)) : Finset ℕ := (xs.filterMap id).toFinset

@[simp] theorem present_append (xs ys : List (Option ℕ)) :
    present (xs ++ ys) = present xs ∪ present ys := by
  ext x
  simp [present, List.filterMap_append]

theorem present_mono {xs ys : List (Option ℕ)} (h : xs <+ ys) : present xs ⊆ present ys := by
  intro x hx
  obtain ⟨p, hp, he⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hx)
  exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨p, h.subset hp, he⟩)

inductive Tree
  | leaf (current : Option ℕ)
  | branch (leftWidth : ℕ) (aggregate : Option ℕ) (left right : Tree)

namespace Tree

def contents : Tree → List (Option ℕ)
  | .leaf a => [a]
  | .branch _ _ l r => l.contents ++ r.contents

def root : Tree → Option ℕ
  | .leaf a => a
  | .branch _ a _ _ => a

def height : Tree → ℕ
  | .leaf _ => 0
  | .branch _ _ l r => max l.height r.height + 1

def Valid (g : Store) : Tree → Prop
  | .leaf a => OptionalMatches g (present [a]) a
  | .branch width a l r =>
      width = l.contents.length ∧ Valid g l ∧ Valid g r ∧
      Disjoint (present l.contents) (present r.contents) ∧ OptionalMatches g (present (l.contents ++ r.contents)) a

theorem Valid.matches {g : Store} {t : Tree} (h : Valid g t) :
    OptionalMatches g (present t.contents) t.root := by
  cases t with
  | leaf => exact h
  | branch => exact h.2.2.2.2

theorem Valid.extend {g g' : Store} {t : Tree} (h : Valid g t) (he : Extends g g') (hg' : Forward g') :
    Valid g' t := by
  induction t with
  | leaf a => exact OptionalMatches.extend h he hg'
  | branch w a l r ihl ihr =>
    exact ⟨h.1, ihl h.2.1, ihr h.2.2.1, h.2.2.2.1, OptionalMatches.extend h.2.2.2.2 he hg'⟩

end Tree

abbrev Answer := Counted (Store × Option ℕ)

structure AnswerSound (g : Store) (xs : List (Option ℕ)) (ans : Answer) : Prop where
  growth : Extends g ans.out.1
  forward : Forward ans.out.1
  tracks : OptionalMatches ans.out.1 (present xs) ans.out.2

def takeQuery (g : Store) (t : Tree) (stop : ℕ) : Answer :=
  match t with
  | .leaf a => ⟨(g, if stop = 0 then none else a), 8⟩
  | .branch width _ l r =>
    if stop ≤ width then
      let found := takeQuery g l stop
      ⟨found.out, found.steps + 12⟩
    else
      let found := takeQuery g r (stop - width)
      ⟨join found.out.1 l.root found.out.2, found.steps + 20⟩

theorem prefix_sound {g : Store} {t : Tree} (hg : Forward g) (ht : Tree.Valid g t) (stop : ℕ) :
    AnswerSound g (t.contents.take stop) (takeQuery g t stop) := by
  induction t generalizing g stop with
  | leaf a =>
    cases stop with
    | zero => exact ⟨Extends.refl g, hg, rfl⟩
    | succ stop =>
      refine ⟨Extends.refl g, hg, ?_⟩
      simpa [Tree.Valid, Tree.contents, takeQuery] using ht
  | branch width a l r ihl ihr =>
    obtain ⟨hw, hl, hr, hd, _⟩ := ht
    by_cases hstop : stop ≤ width
    · rw [takeQuery, ite_eq_left hstop, Tree.contents, List.take_append_of_le_length (hw ▸ hstop)]
      exact ⟨(ihl hg hl stop).growth, (ihl hg hl stop).forward, (ihl hg hl stop).tracks⟩
    · have hfound := ihr hg hr (stop - width)
      let found := takeQuery g r (stop - width)
      have hL := hl.matches.extend hfound.growth hfound.forward
      have hDisj := hd.mono_right (present_mono (List.take_sublist (stop - width) r.contents))
      have hJoin := join_spec hfound.forward hL hfound.tracks hDisj
      have hKey : (l.contents ++ r.contents).take stop = l.contents ++ r.contents.take (stop - width) := by
        rw [List.take_append, List.take_of_length_le (by omega), hw]
      rw [takeQuery, ite_eq_right hstop, Tree.contents, hKey]
      exact ⟨hfound.growth.trans (join_extends found.out.1 l.root found.out.2), hJoin.1,
        by simpa only [present_append] using hJoin.2⟩

theorem prefix_steps (g : Store) (t : Tree) (stop : ℕ) :
    (takeQuery g t stop).steps ≤ 20 * t.height + 8 := by
  induction t generalizing stop with
  | leaf => exact Nat.le_refl _
  | branch width _ l r ihl ihr =>
    by_cases h : stop ≤ width
    · simp only [takeQuery, Tree.height, ite_eq_left h, Nat.mul_succ]
      have hb := Nat.mul_le_mul_left 20 (Nat.le_max_left l.height r.height)
      have hc := ihl stop
      omega
    · simp only [takeQuery, Tree.height, ite_eq_right h, Nat.mul_succ]
      have hb := Nat.mul_le_mul_left 20 (Nat.le_max_right l.height r.height)
      have hc := ihr (stop - width)
      omega

def dropQuery (g : Store) (t : Tree) (start : ℕ) : Answer :=
  match t with
  | .leaf a => ⟨(g, if start = 0 then a else none), 8⟩
  | .branch width _ l r =>
    if width ≤ start then
      let found := dropQuery g r (start - width)
      ⟨found.out, found.steps + 12⟩
    else
      let found := dropQuery g l start
      ⟨join found.out.1 found.out.2 r.root, found.steps + 20⟩

theorem suffix_sound {g : Store} {t : Tree} (hg : Forward g) (ht : Tree.Valid g t) (start : ℕ) :
    AnswerSound g (t.contents.drop start) (dropQuery g t start) := by
  induction t generalizing g start with
  | leaf a =>
    cases start with
    | zero => exact ⟨Extends.refl g, hg, ht⟩
    | succ start =>
      refine ⟨Extends.refl g, hg, ?_⟩
      simp [Tree.contents, dropQuery, present, OptionalMatches]
  | branch width a l r ihl ihr =>
    obtain ⟨hw, hl, hr, hd, _⟩ := ht
    by_cases hstart : width ≤ start
    · have hKey : (l.contents ++ r.contents).drop start = r.contents.drop (start - width) := by
        rw [List.drop_append, List.drop_of_length_le (hw ▸ hstart), List.nil_append, hw]
      rw [dropQuery, ite_eq_left hstart, Tree.contents, hKey]
      exact ⟨(ihr hg hr _).growth, (ihr hg hr _).forward, (ihr hg hr _).tracks⟩
    · have hfound := ihl hg hl start
      let found := dropQuery g l start
      have hR := hr.matches.extend hfound.growth hfound.forward
      have hDisj := hd.mono_left (present_mono (List.drop_sublist start l.contents))
      have hJoin := join_spec hfound.forward hfound.tracks hR hDisj
      have hStartLen : start ≤ l.contents.length := by omega
      rw [dropQuery, ite_eq_right hstart, Tree.contents, List.drop_append_of_le_length hStartLen]
      exact ⟨hfound.growth.trans (join_extends found.out.1 found.out.2 r.root), hJoin.1,
        by simpa only [present_append] using hJoin.2⟩

theorem suffix_steps (g : Store) (t : Tree) (start : ℕ) :
    (dropQuery g t start).steps ≤ 20 * t.height + 8 := by
  induction t generalizing start with
  | leaf => exact Nat.le_refl _
  | branch width _ l r ihl ihr =>
    by_cases h : width ≤ start
    · simp only [dropQuery, Tree.height, ite_eq_left h, Nat.mul_succ]
      have hb := Nat.mul_le_mul_left 20 (Nat.le_max_right l.height r.height)
      have hc := ihr (start - width)
      omega
    · simp only [dropQuery, Tree.height, ite_eq_right h, Nat.mul_succ]
      have hb := Nat.mul_le_mul_left 20 (Nat.le_max_left l.height r.height)
      have hc := ihl start
      omega

/-- Half-open intervals of the key order. -/
def slice {α : Type*} (xs : List α) (lo hi : ℕ) : List α := (xs.drop lo).take (hi - lo)

def intervalQuery (g : Store) (t : Tree) (lo hi : ℕ) : Answer :=
  if hi ≤ lo then ⟨(g, none), 8⟩
  else match t with
  | .leaf a => ⟨(g, if lo = 0 then a else none), 8⟩
  | .branch width _ l r =>
    if hi ≤ width then
      let found := intervalQuery g l lo hi
      ⟨found.out, found.steps + 12⟩
    else if width ≤ lo then
      let found := intervalQuery g r (lo - width) (hi - width)
      ⟨found.out, found.steps + 16⟩
    else
      let a := dropQuery g l lo
      let b := takeQuery a.out.1 r (hi - width)
      ⟨join b.out.1 a.out.2 b.out.2, a.steps + b.steps + 24⟩

private theorem slice_left {α : Type*} (l r : List α) {lo hi : ℕ}
    (hlo : lo ≤ hi) (hhi : hi ≤ l.length) : slice (l ++ r) lo hi = slice l lo hi := by
  unfold slice
  rw [List.drop_append_of_le_length (hlo.trans hhi), List.take_append_of_le_length]
  simp only [List.length_drop]
  omega

private theorem slice_right {α : Type*} (l r : List α) {lo hi : ℕ}
    (hlo : l.length ≤ lo) (hhi : lo ≤ hi) :
    slice (l ++ r) lo hi = slice r (lo - l.length) (hi - l.length) := by
  unfold slice
  rw [List.drop_append, List.drop_of_length_le hlo, List.nil_append]
  have he : hi - l.length - (lo - l.length) = hi - lo := by omega
  rw [he]

private theorem slice_crossing {α : Type*} (l r : List α) {lo hi : ℕ}
    (hlo : lo < l.length) (hhi : l.length < hi) :
    slice (l ++ r) lo hi = l.drop lo ++ r.take (hi - l.length) := by
  unfold slice
  rw [List.drop_append_of_le_length hlo.le, List.take_append,
    List.take_of_length_le (by rw [List.length_drop]; omega)]
  simp only [List.length_drop]
  have he : hi - lo - (l.length - lo) = hi - l.length := by omega
  rw [he]

theorem interval_sound {g : Store} {t : Tree} (hg : Forward g) (ht : Tree.Valid g t) (lo hi : ℕ) :
    AnswerSound g (slice t.contents lo hi) (intervalQuery g t lo hi) := by
  induction t generalizing g lo hi with
  | leaf a =>
    by_cases h : hi ≤ lo
    · simp only [intervalQuery, ite_eq_left h, slice, Nat.sub_eq_zero_of_le h, List.take_zero]
      exact ⟨Extends.refl g, hg, rfl⟩
    · cases lo with
      | zero =>
        cases hi with
        | zero => exact (h le_rfl).elim
        | succ hi =>
          refine ⟨Extends.refl g, hg, ?_⟩
          simpa [Tree.Valid, intervalQuery, Tree.contents, slice] using ht
      | succ lo =>
        simp only [intervalQuery, ite_eq_right h, Nat.succ_ne_zero, ite_false, Tree.contents, slice]
        refine ⟨Extends.refl g, hg, ?_⟩
        simp [present, OptionalMatches]
  | branch width a l r ihl ihr =>
    obtain ⟨hw, hl, hr, hd, _⟩ := ht
    by_cases he : hi ≤ lo
    · simp only [intervalQuery, ite_eq_left he, slice, Nat.sub_eq_zero_of_le he, List.take_zero]
      exact ⟨Extends.refl g, hg, rfl⟩
    have hlo : lo ≤ hi := by omega
    by_cases hLeft : hi ≤ width
    · rw [intervalQuery, ite_eq_right he, ite_eq_left hLeft, Tree.contents,
        slice_left l.contents r.contents hlo (hw ▸ hLeft)]
      exact ⟨(ihl hg hl lo hi).growth, (ihl hg hl lo hi).forward, (ihl hg hl lo hi).tracks⟩
    · by_cases hRight : width ≤ lo
      · rw [intervalQuery, ite_eq_right he, ite_eq_right hLeft, ite_eq_left hRight,
          Tree.contents, slice_right l.contents r.contents (hw ▸ hRight) hlo, ← hw]
        exact ⟨(ihr hg hr _ _).growth, (ihr hg hr _ _).forward, (ihr hg hr _ _).tracks⟩
      · have hA := suffix_sound hg hl lo
        have hB := prefix_sound hA.forward (hr.extend hA.growth hA.forward) (hi - width)
        have hDA := hd.mono_left (present_mono (List.drop_sublist lo l.contents))
        have hDAB := hDA.mono_right (present_mono (List.take_sublist (hi - width) r.contents))
        have hJ := join_spec hB.forward (hA.tracks.extend hB.growth hB.forward) hB.tracks hDAB
        rw [intervalQuery, ite_eq_right he, ite_eq_right hLeft, ite_eq_right hRight,
          Tree.contents, slice_crossing l.contents r.contents (by omega) (by omega), ← hw]
        exact ⟨hA.growth.trans (hB.growth.trans (join_extends _ _ _)), hJ.1,
          by simpa only [present_append] using hJ.2⟩

theorem interval_steps (g : Store) (t : Tree) (lo hi : ℕ) :
    (intervalQuery g t lo hi).steps ≤ 40 * t.height + 40 := by
  induction t generalizing lo hi with
  | leaf =>
    by_cases h : hi ≤ lo <;> simp [intervalQuery, Tree.height, h]
  | branch width _ l r ihl ihr =>
    by_cases he : hi ≤ lo
    · simp [intervalQuery, he, Tree.height]
    · by_cases hLeft : hi ≤ width
      · simp only [intervalQuery, ite_eq_right he, ite_eq_left hLeft, Tree.height, Nat.mul_succ]
        have hb := Nat.mul_le_mul_left 40 (Nat.le_max_left l.height r.height)
        have hc := ihl lo hi
        omega
      · by_cases hRight : width ≤ lo
        · simp only [intervalQuery, ite_eq_right he, ite_eq_right hLeft, ite_eq_left hRight,
            Tree.height, Nat.mul_succ]
          have hb := Nat.mul_le_mul_left 40 (Nat.le_max_right l.height r.height)
          have hc := ihr (lo - width) (hi - width)
          omega
        · simp only [intervalQuery, ite_eq_right he, ite_eq_right hLeft, ite_eq_right hRight,
            Tree.height, Nat.mul_succ]
          have hl := suffix_steps g l lo
          have hr := prefix_steps (dropQuery g l lo).out.1 r (hi - width)
          have hml := Nat.mul_le_mul_left 20 (Nat.le_max_left l.height r.height)
          have hmr := Nat.mul_le_mul_left 20 (Nat.le_max_right l.height r.height)
          omega

end ConvexLean.QueryAggregates.SegmentQueries
