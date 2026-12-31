import ConvexLean.SweepCost
import Mathlib.Data.Nat.Basic

/-! A batched score sweep initialized at every vertex. Its scores count
    vertices, and equal-direction blocks all read the previous scores. -/
namespace ConvexLean.Estimate

open Cost (Counted)
open Scan (Edge Safe Table Walk Selected Path)

variable {n : Nat}

private def read (scores : Vector Nat n) (v : Fin n) : Nat := scores[v.val]

private def abstract (scores : Vector Nat n) : Table (Fin n) := fun v => some (read scores v)

private def relax (scores : Vector Nat n) (e : Edge (Fin n)) : Vector Nat n :=
  scores.set e.2.val (max (read scores e.2) (read scores e.1 + 1)) e.2.isLt

private theorem abstract_relax (scores : Vector Nat n) (e : Edge (Fin n)) :
    abstract (relax scores e) = Scan.relax (abstract scores) (abstract scores) e := by
  funext v
  by_cases hv : v = e.2
  · subst v
    simp [abstract, relax, Scan.relax, read, Scan.better]
  · have hne : e.2.val ≠ v.val := fun h => hv (Fin.ext h.symm)
    simp [abstract, relax, Scan.relax, read, hv, Vector.getElem_set_ne _ _ hne]

private def block (start : Vector Nat n) : List (Edge (Fin n)) → Counted (Vector Nat n)
  | [] => ⟨start, 4⟩
  | e :: es =>
    let suffix := block start es
    ⟨relax suffix.out e, suffix.steps + 24⟩

private theorem block_out (start : Vector Nat n) (es : List (Edge (Fin n))) :
    abstract (block start es).out = Scan.inPlace (abstract start) es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [block, Scan.inPlace, abstract_relax, ih]

private theorem block_steps (start : Vector Nat n) (es : List (Edge (Fin n))) :
    (block start es).steps = 24 * es.length + 4 := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [block, ih, List.length_cons, Nat.mul_succ]

private def sweep (start : Vector Nat n) : List (List (Edge (Fin n))) → Counted (Vector Nat n)
  | [] => ⟨start, 4⟩
  | b :: bs =>
    let before := block start b
    let rest := sweep before.out bs
    ⟨rest.out, before.steps + rest.steps + 8⟩

private theorem sweep_out (start : Vector Nat n) (bs : List (List (Edge (Fin n)))) :
    abstract (sweep start bs).out = bs.foldl Scan.inPlace (abstract start) := by
  induction bs generalizing start with
  | nil => rfl
  | cons b bs ih => simp only [sweep, List.foldl_cons, ih, block_out]

private theorem sweep_steps (start : Vector Nat n) (bs : List (List (Edge (Fin n)))) :
    (sweep start bs).steps = 24 * bs.flatten.length + 12 * bs.length + 4 := by
  induction bs generalizing start with
  | nil => rfl
  | cons b bs ih =>
    simp only [sweep, block_steps, ih, List.flatten_cons, List.length_append, List.length_cons, Nat.mul_add, Nat.mul_succ]
    omega

private def allReachable (bs : List (List (Edge (Fin n)))) : Fin n → Nat → Prop :=
  bs.foldl Scan.extend (fun _ k => k ≤ 1)

private theorem allReachable_iff (bs : List (List (Edge (Fin n)))) (v : Fin n) (k : Nat) :
    allReachable bs v k ↔ ∃ p es, Walk p bs v es ∧ k ≤ es.length + 1 := by
  induction bs using Scan.reverseInduction generalizing v k with
  | nil =>
    constructor
    · intro h
      exact ⟨v, [], ⟨Selected.nil, Path.nil _⟩, h⟩
    · rintro ⟨_, es, ⟨hs, _⟩, hk⟩
      simpa [allReachable, Selected.nil_iff.mp hs] using hk
  | append_singleton bs b ih =>
    change (bs ++ [b]).foldl Scan.extend (fun _ k => k ≤ 1) v k ↔ _
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    change Scan.extend (allReachable bs) b v k ↔ _
    constructor
    · rintro (h | ⟨e, he, rfl, j, hj, hBound⟩)
      · obtain ⟨p, es, ⟨hSel, hPath⟩, hLen⟩ := (ih v k).mp h
        exact ⟨p, es, ⟨hSel.skip, hPath⟩, hLen⟩
      · obtain ⟨p, es, ⟨hSel, hPath⟩, hLen⟩ := (ih e.1 j).mp hj
        exact ⟨p, es ++ [e], ⟨hSel.take he, hPath.take⟩, by simp; omega⟩
    · rintro ⟨p, es, ⟨hSel, hPath⟩, hLen⟩
      rcases Selected.snoc_iff.mp hSel with hs | ⟨e, he, old, rfl, hs⟩
      · exact Or.inl ((ih v k).mpr ⟨p, es, ⟨hs, hPath⟩, hLen⟩)
      · obtain ⟨hEnd, hOld⟩ := Path.snoc_iff.mp hPath
        subst v
        refine Or.inr ⟨e, he, rfl, old.length + 1, ?_, ?_⟩
        · exact (ih e.1 (old.length + 1)).mpr ⟨p, old, ⟨hs, hOld⟩, le_rfl⟩
        · simpa using hLen

private theorem scores_spec (bs : List (List (Edge (Fin n)))) (hSafe : ∀ b ∈ bs, Safe b)
    (v : Fin n) (k : Nat) : k ≤ read (sweep (Vector.replicate n 1) bs).out v ↔
      ∃ p es, Walk p bs v es ∧ k ≤ es.length + 1 := by
  have hBase (u : Fin n) (j : Nat) : Scan.Meets (abstract (Vector.replicate n 1) u) j ↔ j ≤ 1 := by
    simp [Scan.Meets, abstract, read]
  have hEq := Scan.fold_spec bs hSafe _ _ hBase v k
  rw [← sweep_out] at hEq
  exact (by simpa [abstract, Scan.Meets, allReachable] using hEq :
    k ≤ read (sweep (Vector.replicate n 1) bs).out v ↔ allReachable bs v k).trans (allReachable_iff bs v k)

private def maximum (scores : Vector Nat n) : List (Fin n) → Counted Nat
  | [] => ⟨0, 4⟩
  | v :: vs =>
    let tail := maximum scores vs
    ⟨max (read scores v) tail.out, tail.steps + 12⟩

private theorem maximum_steps (scores : Vector Nat n) (vs : List (Fin n)) :
    (maximum scores vs).steps = 12 * vs.length + 4 := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [maximum, ih, List.length_cons, Nat.mul_succ]

private theorem le_maximum {scores : Vector Nat n} {vs : List (Fin n)} {v : Fin n} (hv : v ∈ vs) :
    read scores v ≤ (maximum scores vs).out := by
  induction vs with
  | nil => simp at hv
  | cons u us ih =>
    rcases List.mem_cons.mp hv with rfl | hv
    · exact le_max_left ..
    · exact Nat.le_trans (ih hv) (le_max_right ..)

private theorem maximum_attained (scores : Vector Nat n) (vs : List (Fin n)) (hne : vs ≠ []) :
    ∃ v ∈ vs, (maximum scores vs).out = read scores v := by
  induction vs with
  | nil => exact (hne rfl).elim
  | cons v vs ih =>
    cases vs with
    | nil => exact ⟨v, List.mem_cons_self, by simp [maximum]⟩
    | cons u us =>
      by_cases h : (maximum scores (u :: us)).out ≤ read scores v
      · exact ⟨v, List.mem_cons_self, max_eq_left h⟩
      · obtain ⟨w, hw, hEq⟩ := ih (by simp)
        exact ⟨w, List.mem_cons_of_mem _ hw, (max_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge h))).trans hEq⟩

def sweepSize (bs : List (List (Edge (Fin n)))) : Counted Nat :=
  let run := sweep (Vector.replicate n 1) bs
  let best := maximum run.out (List.finRange n)
  ⟨best.out, run.steps + best.steps + 20 * n + 12⟩

theorem sweepSize_steps (bs : List (List (Edge (Fin n)))) :
    (sweepSize bs).steps = 24 * bs.flatten.length + 12 * bs.length + 32 * n + 20 := by
  simp only [sweepSize, sweep_steps, maximum_steps, List.length_finRange]
  omega

theorem sweepSize_most (bs : List (List (Edge (Fin n)))) (hSafe : ∀ b ∈ bs, Safe b)
    {p q : Fin n} {es : List (Edge (Fin n))} (h : Walk p bs q es) :
    es.length + 1 ≤ (sweepSize bs).out :=
  Nat.le_trans ((scores_spec bs hSafe q (es.length + 1)).mpr ⟨p, es, h, le_rfl⟩)
    (le_maximum (List.mem_finRange q))

theorem sweepSize_attained (bs : List (List (Edge (Fin n)))) (hSafe : ∀ b ∈ bs, Safe b) (hn : 0 < n) :
    ∃ p q es, Walk p bs q es ∧ (sweepSize bs).out = es.length + 1 := by
  let scores := (sweep (Vector.replicate n 1) bs).out
  obtain ⟨q, _, hq⟩ := maximum_attained scores (List.finRange n) (by rw [← List.length_pos_iff]; simpa)
  obtain ⟨p, es, h, hLen⟩ := (scores_spec bs hSafe q (read scores q)).mp le_rfl
  have hBest := sweepSize_most bs hSafe h
  exact ⟨p, q, es, h, Nat.le_antisymm (hq ▸ hLen) hBest⟩

end ConvexLean.Estimate
