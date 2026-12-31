import ConvexLean.EmptyDagCount
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Order.Interval.Finset.Nat

/-! The exact arithmetic bound in §9.1: a live length state can append one
fixed accepting suffix to every prefix contributing to its count. -/

namespace ConvexLean

open scoped BigOperators
open PathRepresentation (Walk)
open DagDP.Indexed (getLength labelCount)

namespace PrunedCounts

def countCap (n k : Nat) : Nat := ∑ j ∈ Finset.Icc 3 k, n.choose j

private def smallSets (n k : Nat) : Finset (Finset (Fin n)) :=
  (Finset.Icc 3 k).biUnion (fun j => (Finset.univ : Finset (Fin n)).powersetCard j)

private theorem mem_smallSets {n k : Nat} {s : Finset (Fin n)} :
    s ∈ smallSets n k ↔ 3 ≤ s.card ∧ s.card ≤ k := by
  rw [smallSets, Finset.mem_biUnion]
  constructor
  · rintro ⟨j, hj, hs⟩
    rw [(Finset.mem_powersetCard.mp hs).2]
    exact Finset.mem_Icc.mp hj
  · intro h
    exact ⟨s.card, Finset.mem_Icc.mpr h, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩

private theorem smallSets_card_le (n k : Nat) : (smallSets n k).card ≤ countCap n k := by
  unfold smallSets countCap
  have h : ((Finset.Icc 3 k).biUnion fun j => (Finset.univ : Finset (Fin n)).powersetCard j).card ≤
      ∑ j ∈ Finset.Icc 3 k, ((Finset.univ : Finset (Fin n)).powersetCard j).card :=
    Finset.card_biUnion_le
  simpa [Finset.card_powersetCard] using h

/-- A concrete count cell of the length-table program is bounded by the
number of short accepting sets when its state has a compatible suffix. -/
theorem counted_prefix_bound {n states limit k : Nat}
    (D : DagDP.Indexed states) (source pivot sink : Fin states)
    (label : Fin states → Bool) (decode : List (Fin states) → List (Fin n))
    (len : Fin (limit + 1)) (suffix : List (Fin states)) (hSuffix : Walk D.Arc pivot sink suffix)
    (hUnique : ∀ xs ys, Walk D.Arc source sink xs → Walk D.Arc source sink ys →
      (decode xs).toFinset = (decode ys).toFinset → xs = ys)
    (hSize : ∀ before, Walk D.Arc source pivot before → labelCount label (source :: before) = len.val →
      3 ≤ (decode (before ++ suffix)).toFinset.card ∧ (decode (before ++ suffix)).toFinset.card ≤ k) :
    getLength (D.runLengthsCounted label pivot limit).out source len ≤ countCap n k := by
  classical
  let prefixes := (D.paths pivot source).filter fun xs => decide (labelCount label (source :: xs) = len.val)
  let map (xs : List (Fin states)) := (decode (xs ++ suffix)).toFinset
  have hp (xs : List (Fin states)) (hx : xs ∈ prefixes.toFinset) :
      Walk D.Arc source pivot xs ∧ labelCount label (source :: xs) = len.val := by
    obtain ⟨hpath, hlen⟩ := List.mem_filter.mp (List.mem_toFinset.mp hx)
    exact ⟨(D.mem_paths _ _ _).mp hpath, of_decide_eq_true hlen⟩
  have hInto (xs : List (Fin states)) (hx : xs ∈ prefixes.toFinset) : map xs ∈ smallSets n k :=
    mem_smallSets.mpr (hSize xs (hp xs hx).1 (hp xs hx).2)
  have hInj : Set.InjOn map (prefixes.toFinset : Set (List (Fin states))) := by
    intro xs hx ys hy he
    exact List.append_cancel_right (hUnique (xs ++ suffix) (ys ++ suffix)
      ((hp xs hx).1.append hSuffix) ((hp ys hy).1.append hSuffix) he)
  have hcard := Finset.card_le_card_of_injOn map hInto hInj
  have hNo := (D.paths_nodup pivot source).filter
    (fun xs => decide (labelCount label (source :: xs) = len.val))
  change prefixes.Nodup at hNo
  rw [List.toFinset_card_of_nodup hNo] at hcard
  rw [(D.runLengthsCounted_verified label pivot limit).1 source len, List.countP_eq_length_filter]
  exact hcard.trans (smallSets_card_le n k)

private theorem countCap_poly {n : Nat} (hn : 0 < n) (k : Nat) :
    countCap n k ≤ (k + 1) * n ^ k := by
  have hRange : Finset.Icc 3 k ⊆ Finset.range (k + 1) := by
    intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
  calc
    _ ≤ ∑ j ∈ Finset.Icc 3 k, n ^ k := by
      apply Finset.sum_le_sum
      intro j hj
      exact (Nat.choose_le_pow n j).trans (Nat.pow_le_pow_right hn (Finset.mem_Icc.mp hj).2)
    _ = (Finset.Icc 3 k).card * n ^ k := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by simpa using Finset.card_le_card hRange)

theorem countCap_bits {n b : Nat} (hn : 0 < n) (hlog : n ≤ 2 ^ b) (k : Nat) :
    countCap n k ≤ 2 ^ ((k + 1) + b * k) := by
  have hSize : k + 1 ≤ 2 ^ (k + 1) := Nat.le_of_lt Nat.lt_two_pow_self
  have hN : n ^ k ≤ 2 ^ (b * k) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left hlog _
  exact (countCap_poly hn k).trans (by rw [Nat.pow_add]; exact Nat.mul_le_mul hSize hN)

end PrunedCounts

namespace EmptyDagSolve

open Projection

variable {n : Nat} {P : Input n} {p : Fin n}

private theorem angular_list_nodup {qs : List (RightVertex P p)} (h : Angular qs) : qs.Nodup :=
  h.imp fun hlt he => hlt.ne (congrArg (fun u : RightVertex P p => (terrainPoint P p u).1) he)

theorem right_mem_vertices (qs : List (RightVertex P p)) (z : RightVertex P p) :
    z ∈ qs ↔ z.val ∈ p :: indices qs := by
  constructor
  · intro hz
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨z, hz, rfl⟩)
  · intro hz
    rcases List.mem_cons.mp hz with he | hz
    · exact (z.property.ne' (congrArg (fun i => (P.pt i).1) he)).elim
    · obtain ⟨v, hv, he⟩ := List.mem_map.mp hz
      exact Subtype.ext he ▸ hv

theorem anchor_strict_left {qs : List (RightVertex P p)} {z : Fin n}
    (hz : z ∈ (p :: indices qs).toFinset) (hne : z ≠ p) : (P.pt p).1 < (P.pt z).1 := by
  obtain ⟨c, _, he⟩ := List.mem_map.mp ((List.mem_cons.mp (List.mem_toFinset.mp hz)).resolve_left hne)
  exact he ▸ c.property

theorem anchor_eq_of_vertices_set_eq {q : Fin n} (xs : List (RightVertex P p))
    (ys : List (RightVertex P q))
    (he : (p :: indices xs).toFinset = (q :: indices ys).toFinset) : p = q := by
  by_contra hn
  have hp : p ∈ (q :: indices ys).toFinset := he ▸ (by simp : p ∈ (p :: indices xs).toFinset)
  have hq : q ∈ (p :: indices xs).toFinset := he.symm ▸ (by simp : q ∈ (q :: indices ys).toFinset)
  exact (anchor_strict_left hp hn).not_gt (anchor_strict_left hq (Ne.symm hn))

theorem angular_word_set_eq (hGP : GeneralPosition P) {xs ys : List (RightVertex P p)}
    (hX : Angular xs) (hY : Angular ys)
    (he : (p :: indices xs).toFinset = (p :: indices ys).toFinset) : xs = ys := by
  apply List.Perm.eq_of_pairwise (le := fun u v : RightVertex P p =>
    (terrainPoint P p u).1 ≤ (terrainPoint P p v).1)
  · intro u v _ _ huv hvu
    exact terrainSlope_injective hGP (le_antisymm huv hvu)
  · exact hX.imp fun h => h.le
  · exact hY.imp fun h => h.le
  · apply (List.perm_ext_iff_of_nodup (angular_list_nodup hX) (angular_list_nodup hY)).mpr
    intro z
    rw [right_mem_vertices, right_mem_vertices, ← List.mem_toFinset, he, List.mem_toFinset]

abbrev AnchoredAngularWord (P : Input n) :=
  Σ p : Fin n, {qs : List (RightVertex P p) // Angular qs}

def polygonSet (word : AnchoredAngularWord P) : Finset (Fin n) :=
  (word.1 :: indices word.2.val).toFinset

theorem polygonSet_injective (hGP : GeneralPosition P) : Function.Injective (polygonSet (P := P)) := by
  intro a b he
  obtain ⟨p, xs, hx⟩ := a
  obtain ⟨q, ys, hy⟩ := b
  change (p :: indices xs).toFinset = (q :: indices ys).toFinset at he
  obtain rfl := anchor_eq_of_vertices_set_eq xs ys he
  exact congrArg (Sigma.mk p) (Subtype.ext (angular_word_set_eq hGP hx hy he))

theorem AnchorDAG.set_unambiguous (A : AnchorDAG P p) (hGP : GeneralPosition P) (h : A.Unambiguous)
    {xs ys : List (Fin A.size)} (hx : Walk A.dag.Arc A.source A.target xs)
    (hy : Walk A.dag.Arc A.source A.target ys)
    (he : (p :: indices (A.read xs)).toFinset = (p :: indices (A.read ys)).toFinset) : xs = ys := by
  have hX := clique_angular ((A.language (A.read xs)).mp ⟨xs, hx, rfl⟩).2
  have hY := clique_angular ((A.language (A.read ys)).mp ⟨ys, hy, rfl⟩).2
  exact h xs ys hx hy (angular_word_set_eq hGP hX hY he)

private theorem labels_eq_emission_length (A : AnchorDAG P p) (xs : List (Fin A.size)) :
    labelCount (fun v => (A.emit v).isSome) xs = (xs.filterMap A.emit).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (xs.filter (fun v => (A.emit v).isSome)).length = _ at ih
    cases he : A.emit x <;> simp [labelCount, he, ih]

theorem AnchorDAG.live_prefix_count (A : AnchorDAG P p) (hGP : GeneralPosition P) (h : A.Unambiguous)
    {limit k : Nat} (pivot : Fin A.size) (len : Fin (limit + 1))
    (suffix : List (Fin A.size)) (hSuffix : Walk A.dag.Arc pivot A.target suffix)
    (hMin : 3 ≤ 1 + len.val + labelCount (fun v => (A.emit v).isSome) suffix)
    (hMax : 1 + len.val + labelCount (fun v => (A.emit v).isSome) suffix ≤ k) :
    getLength (A.dag.runLengthsCounted (fun v => (A.emit v).isSome) pivot limit).out A.source len
      ≤ PrunedCounts.countCap n k := by
  apply PrunedCounts.counted_prefix_bound A.dag A.source pivot A.target _ (fun xs => p :: indices (A.read xs))
    len suffix hSuffix (fun _ _ hx hy => A.set_unambiguous hGP h hx hy)
  intro pre hp hl
  let full := A.read (pre ++ suffix)
  have hAng := clique_angular ((A.language full).mp ⟨pre ++ suffix, hp.append hSuffix, rfl⟩).2
  have hc : (p :: indices full).toFinset.card = (p :: indices full).length :=
    List.toFinset_card_of_nodup (anchored_nodup_of_angular hAng)
  have hv : full.length = len.val + labelCount (fun v => (A.emit v).isSome) suffix := by
    dsimp only [full, AnchorDAG.read]
    rw [← List.cons_append, List.filterMap_append, List.length_append,
      ← labels_eq_emission_length, ← labels_eq_emission_length, hl]
  change 3 ≤ (p :: indices full).toFinset.card ∧ (p :: indices full).toFinset.card ≤ k
  simp only [hc, List.length_cons, List.length_map, hv]
  omega

theorem AnchorDAG.live_prefix_bits (A : AnchorDAG P p) (hGP : GeneralPosition P) (h : A.Unambiguous)
    {limit k b : Nat} (hLog : n ≤ 2 ^ b) (pivot : Fin A.size) (len : Fin (limit + 1))
    (suffix : List (Fin A.size)) (hSuffix : Walk A.dag.Arc pivot A.target suffix)
    (hMin : 3 ≤ 1 + len.val + labelCount (fun v => (A.emit v).isSome) suffix)
    (hMax : 1 + len.val + labelCount (fun v => (A.emit v).isSome) suffix ≤ k) :
    getLength (A.dag.runLengthsCounted (fun v => (A.emit v).isSome) pivot limit).out A.source len
      < 2 ^ ((k + 1) + b * k + 1) := by
  have hn : 0 < n := (Nat.zero_le p.val).trans_lt p.isLt
  have cap := PrunedCounts.countCap_bits hn hLog k
  exact ((A.live_prefix_count hGP h pivot len suffix hSuffix hMin hMax).trans cap).trans_lt
    (Nat.pow_lt_pow_right (by decide) (by omega))

end EmptyDagSolve
end ConvexLean
