import Lean

/-! Abstract score semantics for a single turn. A block contains edges with
    the same direction, stored in REVERSE execution order. Blocks themselves
    occur in forward angular order. This file does not charge RAM costs. -/
namespace ConvexLean.Scan

@[elab_as_elim] theorem reverseInduction {α : Type} {motive : List α → Prop} (xs : List α)
    (nil : motive []) (append_singleton : ∀ ys y, motive ys → motive (ys ++ [y])) : motive xs := by
  have aux (ys : List α) : motive ys.reverse := by
    induction ys with
    | nil => exact nil
    | cons y ys ih => simpa using append_singleton ys.reverse y ih
  simpa using aux xs.reverse

variable {V : Type}
abbrev Edge (α : Type) := α × α
abbrev Table (α : Type) := α → Option Nat

def better : Option Nat → Option Nat → Option Nat
  | none, b => b
  | some a, none => some a
  | some a, some b => some (max a b)

def Meets (s : Option Nat) (k : Nat) : Prop := ∃ j, s = some j ∧ k ≤ j

theorem meets_better (a b : Option Nat) (k : Nat) :
    Meets (better a b) k ↔ Meets a k ∨ Meets b k := by
  cases a <;> cases b <;> simp [Meets, better] <;> omega

theorem meets_succ (a : Option Nat) (k : Nat) :
    Meets (a.map Nat.succ) k ↔ ∃ j, Meets a j ∧ k ≤ j + 1 := by
  cases a with
  | none => simp [Meets]
  | some t =>
    constructor
    · rintro ⟨z, hz, hk⟩
      change some (t + 1) = some z at hz
      have he := Option.some.inj hz
      subst z
      exact ⟨t, ⟨t, rfl, Nat.le_refl _⟩, hk⟩
    · rintro ⟨j, ⟨z, hz, hj⟩, hk⟩
      have he := Option.some.inj hz
      subst z
      exact ⟨t + 1, rfl, Nat.le_trans hk (Nat.succ_le_succ hj)⟩

section Scores
variable [DecidableEq V]

def relax (src dst : Table V) (e : Edge V) : Table V := fun v =>
  if v = e.2 then better (dst v) ((src e.1).map Nat.succ) else dst v

def frozen (s : Table V) : List (Edge V) → Table V
  | [] => s
  | e :: es => relax s (frozen s es) e

def inPlace (s : Table V) : List (Edge V) → Table V
  | [] => s
  | e :: es =>
    let t := inPlace s es
    relax t t e

def Safe (es : List (Edge V)) : Prop :=
  es.Pairwise (fun e f => e.1 ≠ f.2)

theorem untouched (s : Table V) (es : List (Edge V)) (v : V)
    (h : ∀ e ∈ es, v ≠ e.2) : frozen s es v = s v := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have hn := h e (List.mem_cons_self ..)
    have ht : ∀ f ∈ es, v ≠ f.2 := fun f hf => h f (List.mem_cons_of_mem _ hf)
    simp only [frozen, relax, ite_eq_right hn, ih ht]

theorem inPlace_eq_frozen (s : Table V) (es : List (Edge V)) (h : Safe es) :
    inPlace s es = frozen s es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨hn, ht⟩ := List.pairwise_cons.mp h
    have hu := untouched s es e.1 hn
    funext v
    simp only [inPlace, frozen, ih ht, relax, hu]

/-- P v k means that a walk of at least k edges is available. -/
def extend (P : V → Nat → Prop) (es : List (Edge V)) (v : V) (k : Nat) : Prop :=
  P v k ∨ ∃ e ∈ es, v = e.2 ∧ ∃ j, P e.1 j ∧ k ≤ j + 1

omit [DecidableEq V] in
private theorem extend_cons (P : V → Nat → Prop) (e : Edge V) (es : List (Edge V))
    (v : V) (k : Nat) :
    extend P (e :: es) v k ↔ extend P es v k ∨ (v = e.2 ∧ ∃ j, P e.1 j ∧ k ≤ j + 1) := by
  constructor
  · rintro (h | ⟨f, hf, hv, h⟩)
    · exact Or.inl (Or.inl h)
    · rcases List.mem_cons.mp hf with rfl | hm
      · exact Or.inr ⟨hv, h⟩
      · exact Or.inl (Or.inr ⟨f, hm, hv, h⟩)
  · rintro ((h | ⟨f, hf, hv, h⟩) | ⟨hv, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨f, List.mem_cons_of_mem _ hf, hv, h⟩
    · exact Or.inr ⟨e, List.mem_cons_self .., hv, h⟩

theorem frozen_spec (s : Table V) (es : List (Edge V)) (v : V) (k : Nat) :
    Meets (frozen s es v) k ↔ extend (fun u j => Meets (s u) j) es v k := by
  induction es with
  | nil => simp [frozen, extend]
  | cons e es ih =>
    rw [frozen, extend_cons]
    unfold relax
    by_cases hv : v = e.2
    · rw [ite_eq_left hv, meets_better, ih, meets_succ]
      simp [hv]
    · rw [ite_eq_right hv, ih]
      simp [hv]

def initial (p : V) : Table V := fun v => if v = p then some 0 else none

def run (p : V) (bs : List (List (Edge V))) : Table V :=
  bs.foldl inPlace (initial p)

/-- Independent logical recurrence. Each block contributes at most one edge. -/
def reachable (p : V) (bs : List (List (Edge V))) : V → Nat → Prop :=
  bs.foldl extend (fun v k => v = p ∧ k = 0)

theorem fold_spec (bs : List (List (Edge V))) (h : ∀ b ∈ bs, Safe b)
    (s : Table V) (P : V → Nat → Prop)
    (hs : ∀ v k, Meets (s v) k ↔ P v k) :
    ∀ v k, Meets ((bs.foldl inPlace s) v) k ↔ (bs.foldl extend P) v k := by
  induction bs generalizing s P with
  | nil => exact hs
  | cons b bs ih =>
    have hb := h b (List.mem_cons_self ..)
    have ht : ∀ c ∈ bs, Safe c := fun c hc => h c (List.mem_cons_of_mem _ hc)
    apply ih ht (inPlace s b) (extend P b)
    intro v k
    rw [inPlace_eq_frozen s b hb, frozen_spec]
    simp only [extend, hs]

theorem run_spec (p : V) (bs : List (List (Edge V))) (h : ∀ b ∈ bs, Safe b) :
    ∀ v k, Meets (run p bs v) k ↔ reachable p bs v k := by
  unfold run reachable
  apply fold_spec bs h
  intro v k
  by_cases hv : v = p <;> simp [initial, Meets, hv]

end Scores

/-! Walk semantics in chronological order. The reversed indices of the
    underlying relations give structural elimination at the last block. -/

inductive SelectedRev : List (List (Edge V)) → List (Edge V) → Prop
  | nil : SelectedRev [] []
  | skip : SelectedRev bs es → SelectedRev (b :: bs) es
  | take : e ∈ b → SelectedRev bs es → SelectedRev (b :: bs) (e :: es)

/-- Choose zero or one edge in each block, in block order. -/
def Selected (bs : List (List (Edge V))) (es : List (Edge V)) : Prop :=
  SelectedRev bs.reverse es.reverse

namespace Selected

theorem nil : Selected ([] : List (List (Edge V))) [] := SelectedRev.nil

theorem skip {bs : List (List (Edge V))} {b : List (Edge V)} {es : List (Edge V)}
    (h : Selected bs es) : Selected (bs ++ [b]) es := by
  simpa [Selected] using (SelectedRev.skip (b := b) h)

theorem take {bs : List (List (Edge V))} {b : List (Edge V)} {es : List (Edge V)}
    {e : Edge V} (he : e ∈ b) (h : Selected bs es) : Selected (bs ++ [b]) (es ++ [e]) := by
  simpa [Selected] using (SelectedRev.take he h)

theorem nil_iff {es : List (Edge V)} : Selected [] es ↔ es = [] := by
  constructor
  · intro h
    have hr : SelectedRev [] es.reverse := h
    have he : es.reverse = [] := by
      generalize es.reverse = rs at hr ⊢
      cases hr
      rfl
    simpa using congrArg List.reverse he
  · rintro rfl
    exact nil

theorem snoc_iff {bs : List (List (Edge V))} {b : List (Edge V)} {es : List (Edge V)} :
    Selected (bs ++ [b]) es ↔
      Selected bs es ∨ ∃ e ∈ b, ∃ old, es = old ++ [e] ∧ Selected bs old := by
  constructor
  · intro h
    have hr : SelectedRev (b :: bs.reverse) es.reverse := by
      simpa [Selected] using h
    generalize hrev : es.reverse = rs at hr
    cases hr with
    | skip h =>
      apply Or.inl
      change SelectedRev bs.reverse es.reverse
      rw [hrev]
      exact h
    | take he h =>
      rename_i e old
      refine Or.inr ⟨e, he, old.reverse, ?_, ?_⟩
      · simpa using congrArg List.reverse hrev
      · simpa [Selected] using h
  · rintro (h | ⟨e, he, old, rfl, h⟩)
    · exact skip h
    · exact take he h

theorem length_le {bs : List (List (Edge V))} {es : List (Edge V)}
    (h : Selected bs es) : es.length ≤ bs.length := by
  have aux {rs : List (List (Edge V))} {ws : List (Edge V)}
      (hr : SelectedRev rs ws) : ws.length ≤ rs.length := by
    induction hr with
    | nil => exact Nat.le_refl _
    | skip _ ih => simpa only [List.length_cons] using Nat.le_succ_of_le ih
    | take _ _ ih => simpa only [List.length_cons] using Nat.succ_le_succ ih
  simpa using aux h

theorem length_le_sum {bs : List (List (Edge V))} {es : List (Edge V)}
    (h : Selected bs es) : es.length ≤ (bs.map List.length).sum := by
  have aux {rs : List (List (Edge V))} {ws : List (Edge V)}
      (hr : SelectedRev rs ws) : ws.length ≤ (rs.map List.length).sum := by
    induction hr with
    | nil => exact Nat.le_refl _
    | skip _ ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.le_trans ih (Nat.le_add_left _ _)
    | take he _ ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have hpos := List.length_pos_of_mem he
      omega
  simpa [List.map_reverse, List.sum_reverse] using aux h

end Selected

inductive PathRev (p : V) : V → List (Edge V) → Prop
  | nil : PathRev p p []
  | take : PathRev p e.1 es → PathRev p e.2 (e :: es)

/-- The path starts at `p`, has adjacent ends, and finishes at `v`. -/
def Path (p v : V) (es : List (Edge V)) : Prop := PathRev p v es.reverse

namespace Path

theorem nil (p : V) : Path p p [] := PathRev.nil

theorem take {p : V} {e : Edge V} {es : List (Edge V)} (h : Path p e.1 es) :
    Path p e.2 (es ++ [e]) := by
  simpa [Path] using (PathRev.take (e := e) h)

theorem nil_iff {p v : V} : Path p v [] ↔ v = p := by
  constructor
  · intro h
    have hr : PathRev p v [] := h
    cases hr
    rfl
  · rintro rfl
    exact nil _

theorem snoc_iff {p v : V} {e : Edge V} {es : List (Edge V)} :
    Path p v (es ++ [e]) ↔ v = e.2 ∧ Path p e.1 es := by
  constructor
  · intro h
    have hr : PathRev p v (e :: es.reverse) := by simpa [Path] using h
    cases hr with
    | take h => exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩
    exact take h

end Path

def Walk (p : V) (bs : List (List (Edge V))) (v : V) (es : List (Edge V)) : Prop :=
  Selected bs es ∧ Path p v es

theorem reachable_iff_walk (p : V) (bs : List (List (Edge V))) (v : V) (k : Nat) :
    reachable p bs v k ↔ ∃ es, Walk p bs v es ∧ k ≤ es.length := by
  induction bs using reverseInduction generalizing v k with
  | nil =>
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨[], ⟨Selected.nil, Path.nil _⟩, Nat.le_refl _⟩
    · rintro ⟨es, ⟨hs, hp⟩, hk⟩
      have he := Selected.nil_iff.mp hs
      subst es
      exact ⟨Path.nil_iff.mp hp, Nat.eq_zero_of_le_zero hk⟩
  | append_singleton bs b ih =>
    have he : reachable p (bs ++ [b]) = extend (reachable p bs) b := by
      simp only [reachable, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [he]
    constructor
    · rintro (h | ⟨e, he, rfl, j, h, hk⟩)
      · obtain ⟨es, ⟨hs, hp⟩, hk⟩ := (ih v k).mp h
        exact ⟨es, ⟨hs.skip, hp⟩, hk⟩
      · obtain ⟨es, ⟨hs, hp⟩, hj⟩ := (ih e.1 j).mp h
        refine ⟨es ++ [e], ⟨hs.take he, hp.take⟩, ?_⟩
        simpa using Nat.le_trans hk (Nat.succ_le_succ hj)
    · rintro ⟨es, ⟨hs, hp⟩, hk⟩
      rcases Selected.snoc_iff.mp hs with hskip | ⟨e, he, old, heq, htake⟩
      · exact Or.inl ((ih v k).mpr ⟨es, ⟨hskip, hp⟩, hk⟩)
      · subst es
        obtain ⟨hv, hpath⟩ := Path.snoc_iff.mp hp
        subst v
        exact Or.inr ⟨e, he, rfl, old.length, (ih e.1 old.length).mpr
          ⟨old, ⟨htake, hpath⟩, Nat.le_refl _⟩, by simpa using hk⟩

variable [DecidableEq V]

theorem run_walk_spec (p : V) (bs : List (List (Edge V))) (h : ∀ b ∈ bs, Safe b)
    (v : V) (k : Nat) : Meets (run p bs v) k ↔ ∃ es, Walk p bs v es ∧ k ≤ es.length :=
  (run_spec p bs h v k).trans (reachable_iff_walk p bs v k)

theorem run_some_iff (p : V) (bs : List (List (Edge V))) (h : ∀ b ∈ bs, Safe b)
    (v : V) (m : Nat) :
    run p bs v = some m ↔
      (∃ es, Walk p bs v es ∧ es.length = m) ∧
        ∀ es, Walk p bs v es → es.length ≤ m := by
  constructor
  · intro hr
    have hmax (es : List (Edge V)) (hs : Walk p bs v es) : es.length ≤ m := by
      obtain ⟨j, hj, hle⟩ := (run_walk_spec p bs h v es.length).mpr
        ⟨es, hs, Nat.le_refl _⟩
      rw [hr] at hj
      have he := Option.some.inj hj
      subst j
      exact hle
    obtain ⟨es, hs, hle⟩ := (run_walk_spec p bs h v m).mp ⟨m, hr, Nat.le_refl _⟩
    exact ⟨⟨es, hs, Nat.le_antisymm (hmax es hs) hle⟩, hmax⟩
  · rintro ⟨⟨es, hs, hl⟩, hall⟩
    obtain ⟨j, hj, hle⟩ := (run_walk_spec p bs h v m).mpr ⟨es, hs, by simp [hl]⟩
    obtain ⟨ws, hw, hlen⟩ := (run_walk_spec p bs h v j).mp ⟨j, hj, Nat.le_refl _⟩
    have he : j = m := Nat.le_antisymm (Nat.le_trans hlen (hall ws hw)) hle
    simpa [he] using hj

theorem run_none_iff (p : V) (bs : List (List (Edge V))) (h : ∀ b ∈ bs, Safe b)
    (v : V) : run p bs v = none ↔ ∀ es, ¬ Walk p bs v es := by
  constructor
  · intro hr es hs
    obtain ⟨j, hj, _⟩ := (run_walk_spec p bs h v 0).mpr ⟨es, hs, Nat.zero_le _⟩
    simp [hr] at hj
  · intro hnone
    cases hr : run p bs v with
    | none => rfl
    | some j =>
      obtain ⟨es, hs, _⟩ := (run_walk_spec p bs h v j).mp ⟨j, hr, Nat.le_refl _⟩
      exact (hnone es hs).elim

end ConvexLean.Scan
