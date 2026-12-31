import ConvexLean.QueryAggregates
import ConvexLean.Cost
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Numeric evaluation of the append-only aggregate DAG. Each output
    contributes one. A query with unique paths counts its distinct outputs. -/

namespace ConvexLean.QueryAggregates.VisibleTotals

open Cost (Counted)
open PathRepresentation
open scoped BigOperators

/-- The aggregate DAG uses at most two parents per node. -/
def parentKeys : List ℕ → List ℕ
  | [] => []
  | [a] => [a]
  | [a, b] => if a = b then [a] else [a, b]
  | _ => []

theorem parentKeys_nodup (xs : List ℕ) : (parentKeys xs).Nodup := by
  cases xs with
  | nil => simp [parentKeys]
  | cons a xs =>
    cases xs with
    | nil => simp [parentKeys]
    | cons b xs =>
      cases xs with
      | nil => by_cases h : a = b <;> simp [parentKeys, h]
      | cons c xs => simp [parentKeys]

theorem parentKeys_mem {xs : List ℕ} (hSize : xs.length ≤ 2) (a : ℕ) :
    a ∈ parentKeys xs ↔ a ∈ xs := by
  cases xs with
  | nil => simp [parentKeys]
  | cons b xs =>
    cases xs with
    | nil => simp [parentKeys]
    | cons c xs =>
      cases xs with
      | nil => by_cases h : b = c <;> simp [parentKeys, h]
      | cons d xs => simp at hSize

def Binary (g : Store) : Prop := ∀ (v : ℕ) (hv : v < g.size), (g[v]'hv).parents.length ≤ 2

theorem Binary.push {g : Store} {e : Entry} (hg : Binary g) (he : e.parents.length ≤ 2) :
    Binary (g.push e) := by
  intro v hv
  have hv' : v ≤ g.size := by rw [Array.size_push] at hv; omega
  rcases hv'.eq_or_lt with rfl | hlt
  · simpa [Array.getElem_push_eq] using he
  · simpa [Array.getElem_push_lt hlt] using hg v hlt

def entryTotal (entry : Entry) (values : Array ℕ) : ℕ :=
  (if entry.output then 1 else 0) + ((parentKeys entry.parents).map fun p => values.getD p 0).sum

def compute (g : Store) : ℕ → Counted (Array ℕ)
  | 0 => ⟨#[], 4⟩
  | i + 1 =>
    let previous := compute g i
    let entry := g.getD i ⟨false, []⟩
    ⟨previous.out.push (entryTotal entry previous.out), previous.steps + 48⟩

def totals (g : Store) : Counted (Array ℕ) := compute g g.size

theorem compute_size (g : Store) (n : ℕ) : (compute g n).out.size = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [compute, ih]

theorem compute_steps (g : Store) (n : ℕ) : (compute g n).steps = 48 * n + 4 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [compute, ih, Nat.mul_succ]

private theorem getD_push_lt (xs : Array ℕ) (x : ℕ) {i : ℕ} (hi : i < xs.size) :
    (xs.push x).getD i 0 = xs.getD i 0 := by
  have hi' : i < (xs.push x).size := by simp only [Array.size_push]; omega
  rw [← Array.getElem_eq_getD (h := hi'), ← Array.getElem_eq_getD (h := hi), Array.getElem_push_lt hi]

private theorem getD_push_size (xs : Array ℕ) (x : ℕ) :
    (xs.push x).getD xs.size 0 = x := by
  have hi : xs.size < (xs.push x).size := by simp
  rw [← Array.getElem_eq_getD (h := hi), Array.getElem_push_eq]

theorem totals_steps (g : Store) : (totals g).steps = 48 * g.size + 4 := compute_steps _ _

theorem compute_getD_congr (g : Store) {i m n : ℕ} (hi : i < m) (hm : m ≤ n) :
    (compute g n).out.getD i 0 = (compute g m).out.getD i 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : m = n + 1
    · subst m; rfl
    · have hm' : m ≤ n := by omega
      have hSize : i < (compute g n).out.size := by rw [compute_size]; omega
      simp only [compute]
      rw [getD_push_lt _ _ hSize]
      exact ih hm'

theorem totals_entry (g : Store) (hF : Forward g) (hB : Binary g) {i : ℕ} (hi : i < g.size) :
    (totals g).out.getD i 0 = entryTotal (g[i]'hi) (totals g).out := by
  change (compute g g.size).out.getD i 0 = _
  rw [compute_getD_congr g (Nat.lt_succ_self i) (by omega : i + 1 ≤ g.size)]
  let e : Entry := g[i]'hi
  let values := (compute g i).out
  have hVal := getD_push_size values (entryTotal e values)
  rw [compute_size] at hVal
  have hE : g.getD i ⟨false, []⟩ = e := (Array.getElem_eq_getD (h := hi) ⟨false, []⟩).symm
  change (compute g (i + 1)).out.getD i 0 = entryTotal e (totals g).out
  simp only [compute, hE]
  rw [hVal]
  have hMap : (parentKeys e.parents).map (fun p => values.getD p 0) =
      (parentKeys e.parents).map (fun p => (totals g).out.getD p 0) := by
    apply List.map_congr_left
    intro p hp
    have hParent : p ∈ e.parents := (parentKeys_mem (hB i hi) p).mp hp
    exact (compute_getD_congr g (hF ⟨hi, hParent⟩) hi.le).symm
  simp only [entryTotal, hMap]

noncomputable def reachable (g : Store) (v : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range g.size).filter fun a => Output g a ∧ ∃ xs, Walk (Arc g) a v xs

theorem mem_reachable {g : Store} {v a : ℕ} : a ∈ reachable g v ↔
    Output g a ∧ ∃ xs, Walk (Arc g) a v xs := by
  classical
  simp only [reachable, Finset.mem_filter, Finset.mem_range]
  exact ⟨And.right, fun h => ⟨h.1.1, h⟩⟩

theorem reachable_matches {g : Store} {A : Finset ℕ} {v : ℕ} (h : Matches g A v) : reachable g v = A := by
  ext a
  rw [mem_reachable]
  exact ⟨fun hA => h.sound hA.1 hA.2.choose_spec,
    fun ha => ⟨h.outputs_valid a ha, (h.unique a ha).exists⟩⟩

private theorem Walk.finish_eq {g : Store} {a b c : ℕ} {xs : List ℕ}
    (hb : Walk (Arc g) a b xs) (hc : Walk (Arc g) a c xs) : b = c := by
  induction hb generalizing c with
  | nil => cases hc; rfl
  | cons _ _ ih => cases hc with | cons _ hc => exact ih hc

theorem reachable_matches_parent {g : Store} {A : Finset ℕ} {p v : ℕ} (hF : Forward g)
    (h : Matches g A v) (hArc : Arc g p v) : Matches g (reachable g p) p := by
  refine ⟨(hF hArc).trans h.valid, fun a ha => (mem_reachable.mp ha).1,
    fun ha hw => mem_reachable.mpr ⟨ha, ⟨_, hw⟩⟩, ?_⟩
  intro a ha
  obtain ⟨ho, w, hw⟩ := mem_reachable.mp ha
  let step : Walk (Arc g) p v [v] := .cons hArc (.nil _)
  have hMem := h.sound ho (hw.append step)
  obtain ⟨z, _, hu⟩ := h.unique a hMem
  refine ⟨w, hw, fun xs hxs => ?_⟩
  exact List.append_cancel_right ((hu _ (hxs.append step)).trans (hu _ (hw.append step)).symm)

private theorem reachable_disjoint {g : Store} {A : Finset ℕ} {p q v : ℕ} (h : Matches g A v)
    (hp : Arc g p v) (hq : Arc g q v) (hne : p ≠ q) : Disjoint (reachable g p) (reachable g q) := by
  apply Finset.disjoint_left.mpr
  intro a hA hB
  obtain ⟨ho, xs, hxs⟩ := mem_reachable.mp hA
  obtain ⟨_, ys, hys⟩ := mem_reachable.mp hB
  have hP := hxs.append (.cons hp (.nil _))
  have hQ := hys.append (.cons hq (.nil _))
  obtain ⟨_, _, ht⟩ := h.unique a (h.sound ho hP)
  have he : xs = ys := List.append_cancel_right ((ht _ hP).trans (ht _ hQ).symm)
  exact hne (Walk.finish_eq hxs (he.symm ▸ hys))

private theorem reachable_step {g : Store} (hB : Binary g) {v : ℕ} (hv : v < g.size) :
    reachable g v = (if (g[v]'hv).output then {v} else ∅) ∪
      (parentKeys (g[v]'hv).parents).toFinset.biUnion (reachable g) := by
  classical
  ext a
  rw [mem_reachable, Finset.mem_union, Finset.mem_biUnion]
  constructor
  · rintro ⟨ho, w, hw⟩
    cases w using List.reverseRecOn with
    | nil =>
      cases hw
      obtain ⟨_, he⟩ := ho
      exact Or.inl (by simp [he])
    | append_singleton w last =>
      obtain ⟨p, hpre, hLast⟩ := Walk.append_iff.mp hw
      cases hLast with
      | cons hp hNil =>
        cases hNil
        exact Or.inr ⟨p, List.mem_toFinset.mpr ((parentKeys_mem (hB v hv) p).mpr hp.2),
          mem_reachable.mpr ⟨ho, w, hpre⟩⟩
  · rintro (he | ⟨p, hp, hActive⟩)
    · split at he
      · obtain rfl := Finset.mem_singleton.mp he
        exact ⟨⟨hv, by assumption⟩, [], .nil _⟩
      · exact (Finset.notMem_empty _ he).elim
    · obtain ⟨ho, w, hw⟩ := mem_reachable.mp hActive
      have hArc : Arc g p v := ⟨hv, (parentKeys_mem (hB v hv) p).mp (List.mem_toFinset.mp hp)⟩
      exact ⟨ho, w ++ [v], hw.append (.cons hArc (.nil _))⟩

theorem totals_matches {g : Store} (hF : Forward g) (hB : Binary g) {v : ℕ} {A : Finset ℕ}
    (h : Matches g A v) : (totals g).out.getD v 0 = A.card := by
  classical
  induction v using Nat.strong_induction_on generalizing A with
  | ind v ih =>
    let entry := g[v]'h.valid
    let ps := parentKeys entry.parents
    have hArc {p : ℕ} (hp : p ∈ ps) : Arc g p v :=
      ⟨h.valid, (parentKeys_mem (hB v h.valid) p).mp hp⟩
    have hLocal (p : ℕ) (hp : p ∈ ps) : (totals g).out.getD p 0 = (reachable g p).card :=
      ih p (hF (hArc hp)) (reachable_matches_parent hF h (hArc hp))
    have hDisj : (↑ps.toFinset : Set ℕ).PairwiseDisjoint (reachable g) := by
      intro p hp q hq hne
      exact reachable_disjoint h (hArc (List.mem_toFinset.mp hp)) (hArc (List.mem_toFinset.mp hq)) hne
    have hSelf : Disjoint (if entry.output then {v} else ∅) (ps.toFinset.biUnion (reachable g)) := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      have he : a = v := by split at ha <;> simp_all
      subst a
      obtain ⟨p, hp, hv⟩ := Finset.mem_biUnion.mp hb
      obtain ⟨_, w, hw⟩ := mem_reachable.mp hv
      exact (Nat.not_lt_of_ge (walk_le hF hw)) (hF (hArc (List.mem_toFinset.mp hp)))
    have hCard : ((if entry.output then {v} else ∅) ∪ ps.toFinset.biUnion (reachable g)).card = A.card :=
      congrArg Finset.card ((reachable_step hB h.valid).symm.trans (reachable_matches h))
    refine (totals_entry g hF hB h.valid).trans (Eq.trans ?_ hCard)
    change (if entry.output then 1 else 0) + (ps.map fun p => (totals g).out.getD p 0).sum = _
    rw [Finset.card_union_of_disjoint hSelf, Finset.card_biUnion hDisj]
    have hSum : (ps.map fun p => (totals g).out.getD p 0) = ps.map fun p => (reachable g p).card :=
      List.map_congr_left hLocal
    rw [hSum, ← List.sum_toFinset _ (parentKeys_nodup entry.parents)]
    cases entry.output <;> simp [ps]

def read (values : Array ℕ) : Option ℕ → ℕ
  | none => 0
  | some address => values.getD address 0

theorem read_matches {g : Store} {a : Option ℕ} {A : Finset ℕ} (hF : Forward g) (hB : Binary g)
    (h : OptionalMatches g A a) : read (totals g).out a = A.card := by
  cases a with
  | none => simp_all [read, OptionalMatches]
  | some a => exact totals_matches hF hB h

end ConvexLean.QueryAggregates.VisibleTotals
