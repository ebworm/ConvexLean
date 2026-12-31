import ConvexLean.PathRepresentation
import Mathlib.Data.Finset.Basic

/-! Append-only query DAG nodes. A pointer update can leave a previously
returned aggregate in place because all new arcs enter the new node. -/

namespace ConvexLean.QueryAggregates

open PathRepresentation

structure Entry where
  output : Bool
  parents : List ℕ

abbrev Store := Array Entry

def Arc (store : Store) (a b : ℕ) : Prop := ∃ hb : b < store.size, a ∈ (store[b]'hb).parents

def Output (store : Store) (a : ℕ) : Prop := ∃ ha : a < store.size, (store[a]'ha).output = true

def Forward (store : Store) : Prop := ∀ ⦃a b⦄, Arc store a b → a < b

theorem arc_push_old {g : Store} {entry : Entry} {a b : ℕ} (hb : b < g.size) :
    Arc (g.push entry) a b ↔ Arc g a b := by
  constructor
  · rintro ⟨_, h⟩
    exact ⟨hb, by simpa only [Array.getElem_push_lt hb] using h⟩
  · rintro ⟨_, h⟩
    refine ⟨by simp only [Array.size_push]; omega, ?_⟩
    simpa only [Array.getElem_push_lt hb] using h

@[simp] theorem arc_push_new {g : Store} {entry : Entry} {a : ℕ} :
    Arc (g.push entry) a g.size ↔ a ∈ entry.parents := by
  constructor
  · rintro ⟨_, ha⟩
    simpa only [Array.getElem_push_eq] using ha
  · intro ha
    exact ⟨by simp, by simpa only [Array.getElem_push_eq] using ha⟩

theorem output_push_old {g : Store} {entry : Entry} {a : ℕ} (ha : a < g.size) :
    Output (g.push entry) a ↔ Output g a := by
  constructor
  · rintro ⟨_, h⟩
    exact ⟨ha, by simpa only [Array.getElem_push_lt ha] using h⟩
  · rintro ⟨_, h⟩
    refine ⟨by simp only [Array.size_push]; omega, ?_⟩
    simpa only [Array.getElem_push_lt ha] using h

@[simp] theorem output_push_new {g : Store} {entry : Entry} :
    Output (g.push entry) g.size ↔ entry.output = true := by
  constructor
  · rintro ⟨_, ha⟩
    simpa only [Array.getElem_push_eq] using ha
  · intro ha
    exact ⟨by simp, by simpa only [Array.getElem_push_eq] using ha⟩

theorem forward_push {g : Store} {entry : Entry} (hg : Forward g)
    (hParents : ∀ a ∈ entry.parents, a < g.size) : Forward (g.push entry) := by
  intro a b hab
  have hb : b ≤ g.size := by
    have hb := hab.1
    rw [Array.size_push] at hb
    omega
  rcases Nat.eq_or_lt_of_le hb with hb | hb
  · subst b
    exact hParents a (arc_push_new.mp hab)
  · exact hg ((arc_push_old hb).mp hab)

theorem walk_le {g : Store} (hg : Forward g) {a b : ℕ} {xs : List ℕ}
    (h : Walk (Arc g) a b xs) : a ≤ b := by
  induction h with
  | nil => rfl
  | cons he _ ih => exact (hg he).le.trans ih

theorem walk_push {g : Store} {entry : Entry} {a b : ℕ} {xs : List ℕ}
    (h : Walk (Arc g) a b xs) : Walk (Arc (g.push entry)) a b xs := by
  induction h with
  | nil => exact .nil _
  | cons he _ ih => exact .cons ((arc_push_old he.1).mpr he) ih

/-- Appending a node leaves every path to an older node unchanged. -/
theorem walk_push_old {g : Store} {entry : Entry} (hg : Forward (g.push entry))
    {a b : ℕ} {xs : List ℕ} (hb : b < g.size) :
    Walk (Arc (g.push entry)) a b xs ↔ Walk (Arc g) a b xs := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil _
    | cons he ht ih =>
      have hv := Nat.lt_of_le_of_lt (walk_le hg ht) hb
      exact .cons ((arc_push_old hv).mp he) (ih hb)
  · exact walk_push

theorem enter_new_iff {g : Store} {entry : Entry} (hg : Forward (g.push entry))
    {o : ℕ} (ho : o < g.size) {xs : List ℕ} : Walk (Arc (g.push entry)) o g.size xs ↔
    ∃ p ∈ entry.parents, ∃ pre, Walk (Arc g) o p pre ∧ xs = pre ++ [g.size] := by
  constructor
  · intro h
    cases xs using List.reverseRecOn with
    | nil => cases h; omega
    | append_singleton pre last =>
      obtain ⟨p, hpre, hlast⟩ := Walk.append_iff.mp h
      cases hlast with
      | cons hArc hEmpty =>
        cases hEmpty
        exact ⟨p, arc_push_new.mp hArc, pre, (walk_push_old hg (hg hArc)).mp hpre, rfl⟩
  · rintro ⟨p, hp, pre, hpre, rfl⟩
    exact (walk_push hpre).append (.cons (arc_push_new.mpr hp) (.nil _))

structure Matches (g : Store) (outputs : Finset ℕ) (node : ℕ) : Prop where
  valid : node < g.size
  outputs_valid : ∀ x ∈ outputs, Output g x
  sound : ∀ {x xs}, Output g x → Walk (Arc g) x node xs → x ∈ outputs
  unique : ∀ x ∈ outputs, ∃! xs, Walk (Arc g) x node xs

theorem Matches.push {g : Store} {A : Finset ℕ} {a : ℕ} {entry : Entry}
    (h : Matches g A a) (hg : Forward (g.push entry)) : Matches (g.push entry) A a := by
  refine ⟨by simpa only [Array.size_push] using h.valid.trans (Nat.lt_succ_self _), ?_, ?_, ?_⟩
  · intro x hx
    have ho := h.outputs_valid x hx
    exact (output_push_old ho.1).mpr ho
  · intro x xs hx hWalk
    have hx' := (walk_le hg hWalk).trans_lt h.valid
    exact h.sound ((output_push_old hx').mp hx) ((walk_push_old hg h.valid).mp hWalk)
  · intro x hx
    obtain ⟨xs, hs, hu⟩ := h.unique x hx
    exact ⟨xs, walk_push hs, fun ys hy => hu ys ((walk_push_old hg h.valid).mp hy)⟩

/-- Joining disjoint aggregates gives exactly one path for each of their outputs. -/
theorem matches_join {g : Store} {A B : Finset ℕ} {a b : ℕ} (hg : Forward g)
    (hA : Matches g A a) (hB : Matches g B b) (hd : Disjoint A B) :
    Matches (g.push ⟨false, [a, b]⟩) (A ∪ B) g.size := by
  have hForward : Forward (g.push ⟨false, [a, b]⟩) := forward_push (entry := ⟨false, [a, b]⟩) hg (by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hA.valid
    obtain rfl := List.mem_singleton.mp hu
    exact hB.valid)
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro x hx
    have h : Output g x := (Finset.mem_union.mp hx).elim (hA.outputs_valid x) (hB.outputs_valid x)
    exact (output_push_old h.1).mpr h
  · intro x xs hx hxs
    have hx' := hx.1
    rw [Array.size_push] at hx'
    rcases (Nat.le_of_lt_succ hx').eq_or_lt with he | hl
    · subst x
      simp at hx
    · have hOutput := (output_push_old hl).mp hx
      obtain ⟨p, hp, pre, hpre, _⟩ := (enter_new_iff hForward hl).mp hxs
      rcases List.mem_cons.mp hp with rfl | hp
      · exact Finset.mem_union_left _ (hA.sound hOutput hpre)
      obtain rfl := List.mem_singleton.mp hp
      exact Finset.mem_union_right _ (hB.sound hOutput hpre)
  · intro x hx
    rcases Finset.mem_union.mp hx with hxA | hxB
    · have hOutput := hA.outputs_valid x hxA
      obtain ⟨pre, hpre, hUniq⟩ := hA.unique x hxA
      refine ⟨pre ++ [g.size], (enter_new_iff hForward hOutput.1).mpr ⟨a, by simp, pre, hpre, rfl⟩, ?_⟩
      intro ys hy
      obtain ⟨p, hp, w, hw, rfl⟩ := (enter_new_iff hForward hOutput.1).mp hy
      rcases List.mem_cons.mp hp with rfl | hp
      · rw [hUniq w hw]
      obtain rfl := List.mem_singleton.mp hp
      exact (Finset.disjoint_left.mp hd hxA (hB.sound hOutput hw)).elim
    · have hOutput := hB.outputs_valid x hxB
      obtain ⟨pre, hpre, hUniq⟩ := hB.unique x hxB
      refine ⟨pre ++ [g.size], (enter_new_iff hForward hOutput.1).mpr ⟨b, by simp, pre, hpre, rfl⟩, ?_⟩
      intro ys hy
      obtain ⟨p, hp, w, hw, rfl⟩ := (enter_new_iff hForward hOutput.1).mp hy
      rcases List.mem_cons.mp hp with rfl | hp
      · exact (Finset.disjoint_left.mp hd (hA.sound hOutput hw) hxB).elim
      obtain rfl := List.mem_singleton.mp hp
      rw [hUniq w hw]

theorem matches_fresh_output (g : Store) (hg : Forward g) :
    Matches (g.push ⟨true, []⟩) {g.size} g.size := by
  have hf : Forward (g.push ⟨true, []⟩) := forward_push (entry := ⟨true, []⟩) hg (by simp)
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro x hx
    obtain rfl := Finset.mem_singleton.mp hx
    simp
  · intro x xs _ hw
    have hx := walk_le hf hw
    rcases Nat.eq_or_lt_of_le hx with rfl | hl
    · simp
    · obtain ⟨p, hp, _, _, _⟩ := (enter_new_iff hf hl).mp hw
      simp at hp
  · intro x hx
    obtain rfl := Finset.mem_singleton.mp hx
    refine ⟨[], .nil _, ?_⟩
    intro xs h
    cases h with
    | nil => rfl
    | cons ha ht => exact ((Nat.not_lt_of_ge (walk_le hf ht)) (hf ha)).elim

/-- An arrival node attached to an aggregate receives exactly the same paths. -/
theorem matches_fresh_input {g : Store} {A : Finset ℕ} {a : ℕ} (hg : Forward g)
    (hA : Matches g A a) : Matches (g.push ⟨false, [a]⟩) A g.size := by
  have hf : Forward (g.push ⟨false, [a]⟩) := forward_push (entry := ⟨false, [a]⟩) hg (by
    intro u hu
    obtain rfl := List.mem_singleton.mp hu
    exact hA.valid)
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro x hx
    have ho := hA.outputs_valid x hx
    exact (output_push_old ho.1).mpr ho
  · intro x xs ho hw
    have hx := walk_le hf hw
    rcases Nat.eq_or_lt_of_le hx with rfl | hl
    · simp at ho
    · obtain ⟨p, hp, pre, hpre, _⟩ := (enter_new_iff hf hl).mp hw
      obtain rfl := List.mem_singleton.mp hp
      exact hA.sound ((output_push_old hl).mp ho) hpre
  · intro x hx
    have ho := hA.outputs_valid x hx
    obtain ⟨pre, hpre, hu⟩ := hA.unique x hx
    refine ⟨pre ++ [g.size], (enter_new_iff hf ho.1).mpr ⟨a, by simp, pre, hpre, rfl⟩, ?_⟩
    intro ys hy
    obtain ⟨p, hp, pre', hpre', rfl⟩ := (enter_new_iff hf ho.1).mp hy
    obtain rfl := List.mem_singleton.mp hp
    rw [hu pre' hpre']

structure Extends (g g' : Store) : Prop where
  size_le : g.size ≤ g'.size
  same : ∀ i (hi : i < g.size), g'[i]'(hi.trans_le size_le) = g[i]'hi

namespace Extends

theorem refl (g : Store) : Extends g g := ⟨le_rfl, fun _ _ => rfl⟩

theorem push (g : Store) (e : Entry) : Extends g (g.push e) :=
  ⟨by simp, fun _ hi => Array.getElem_push_lt hi⟩

theorem trans {a b c : Store} (hab : Extends a b) (hbc : Extends b c) : Extends a c :=
  ⟨hab.size_le.trans hbc.size_le, fun i hi => (hbc.same i (hi.trans_le hab.size_le)).trans (hab.same i hi)⟩

theorem arc_old {g g' : Store} (h : Extends g g') {a b : ℕ} (hb : b < g.size) :
    Arc g' a b ↔ Arc g a b := by
  constructor
  · rintro ⟨_, he⟩
    exact ⟨hb, by simpa only [h.same b hb] using he⟩
  · rintro ⟨_, he⟩
    exact ⟨hb.trans_le h.size_le, by simpa only [h.same b hb] using he⟩

theorem output_old {g g' : Store} (h : Extends g g') {a : ℕ} (ha : a < g.size) :
    Output g' a ↔ Output g a := by
  constructor
  · rintro ⟨_, he⟩
    exact ⟨ha, by simpa only [h.same a ha] using he⟩
  · rintro ⟨_, he⟩
    exact ⟨ha.trans_le h.size_le, by simpa only [h.same a ha] using he⟩

theorem walk {g g' : Store} (h : Extends g g') {a b : ℕ} {xs : List ℕ}
    (hw : Walk (Arc g) a b xs) : Walk (Arc g') a b xs := by
  induction hw with
  | nil => exact .nil _
  | cons he _ ih => exact .cons ((h.arc_old he.1).mpr he) ih

theorem walk_old {g g' : Store} (h : Extends g g') (hg' : Forward g')
    {a b : ℕ} {xs : List ℕ} (hb : b < g.size) (hw : Walk (Arc g') a b xs) : Walk (Arc g) a b xs := by
  induction hw with
  | nil => exact .nil _
  | cons he ht ih =>
    exact .cons ((h.arc_old ((walk_le hg' ht).trans_lt hb)).mp he) (ih hb)

end Extends

theorem Matches.extend {g g' : Store} {A : Finset ℕ} {a : ℕ}
    (h : Matches g A a) (hExt : Extends g g') (hg' : Forward g') : Matches g' A a := by
  refine ⟨h.valid.trans_le hExt.size_le, ?_, ?_, ?_⟩
  · intro x hx
    have ho := h.outputs_valid x hx
    exact (hExt.output_old ho.1).mpr ho
  · intro x xs hx hWalk
    have hx' := (walk_le hg' hWalk).trans_lt h.valid
    exact h.sound ((hExt.output_old hx').mp hx) (hExt.walk_old hg' h.valid hWalk)
  · intro x hx
    obtain ⟨xs, hs, hu⟩ := h.unique x hx
    exact ⟨xs, hExt.walk hs, fun ys hy => hu ys (hExt.walk_old hg' h.valid hy)⟩

/-- A null pointer denotes the empty aggregate. -/
def OptionalMatches (g : Store) (A : Finset ℕ) : Option ℕ → Prop
  | none => A = ∅
  | some i => Matches g A i

theorem OptionalMatches.extend {g g' : Store} {A : Finset ℕ} {a : Option ℕ}
    (h : OptionalMatches g A a) (hExt : Extends g g') (hg' : Forward g') : OptionalMatches g' A a := by
  cases a with
  | none => exact h
  | some a => exact Matches.extend h hExt hg'

def join (g : Store) (a b : Option ℕ) : Store × Option ℕ :=
  match a, b with
  | none, _ => (g, b)
  | _, none => (g, a)
  | some i, some j => (g.push ⟨false, [i, j]⟩, some g.size)

theorem join_extends (g : Store) (a b : Option ℕ) : Extends g (join g a b).1 := by
  cases a <;> cases b
  · exact Extends.refl g
  · exact Extends.refl g
  · exact Extends.refl g
  · exact Extends.push g _

theorem join_spec {g : Store} {A B : Finset ℕ} {a b : Option ℕ} (hg : Forward g)
    (hA : OptionalMatches g A a) (hB : OptionalMatches g B b) (hd : Disjoint A B) :
    Forward (join g a b).1 ∧ OptionalMatches (join g a b).1 (A ∪ B) (join g a b).2 := by
  cases a with
  | none =>
    change A = ∅ at hA
    subst A
    exact ⟨hg, by simpa [join] using hB⟩
  | some a =>
    cases b with
    | none =>
      change B = ∅ at hB
      subst B
      exact ⟨hg, by simpa [join] using hA⟩
    | some b =>
      change Matches g A a at hA
      change Matches g B b at hB
      refine ⟨forward_push (entry := ⟨false, [a, b]⟩) hg ?_, matches_join hg hA hB hd⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hA.valid
      obtain rfl := List.mem_singleton.mp hu
      exact hB.valid

end ConvexLean.QueryAggregates
