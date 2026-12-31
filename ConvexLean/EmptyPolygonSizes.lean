import ConvexLean.EmptyPolygonCount

/-! Size distributions through any prescribed length, across all anchors. -/

namespace ConvexLean.EmptyDagSolve

open Cost (Counted)
open Projection

variable {n : ℕ} {P : Input n} {p : Fin n}

def countSizesFrom (prepare : (p : Fin n) → Counted (AnchorDAG P p)) (cap : ℕ) :
    List (Fin n) → Counted (Vector ℕ (cap + 1))
  | [] => ⟨Vector.replicate (cap + 1) 0, 2 * (cap + 1) + 2⟩
  | p :: ps =>
    let here := prepare p
    let row := sizeCountsAt here.out cap
    let rest := countSizesFrom prepare cap ps
    let out := Vector.ofFn fun k : Fin (cap + 1) => row.out[k.val]'k.isLt + rest.out[k.val]'k.isLt
    ⟨out, here.steps + row.steps + rest.steps + 4 * (cap + 1) + 3⟩

theorem countSizesFrom_spec (prepare : (p : Fin n) → Counted (AnchorDAG P p)) (cap : ℕ) (ps : List (Fin n)) :
    (∀ k : Fin (cap + 1), (countSizesFrom prepare cap ps).out[k.val]'k.isLt =
      (ps.map fun p => (prepare p).out.words.countP (fun qs => decide (qs.length = k.val))).sum) ∧
    (countSizesFrom prepare cap ps).steps =
      (ps.map fun p => (prepare p).steps + (cap + 1) * (16 * (prepare p).out.size +
        8 * (prepare p).out.dag.arcCount + 9) + 6).sum + 2 * (cap + 1) + 2 := by
  induction ps with
  | nil => simp [countSizesFrom]
  | cons p ps ih =>
    have h := sizeCountsAt_spec (prepare p).out cap
    constructor
    · intro k
      simp only [countSizesFrom, Vector.getElem_ofFn, h.1, ih.1, List.map_cons, List.sum_cons]
    · simp only [countSizesFrom, h.2, ih.2, List.map_cons, List.sum_cons, Nat.mul_add]
      omega

private theorem countP_same_on_list {A : Type*} (xs : List A) {f g : A → Bool}
    (h : ∀ x ∈ xs, f x = g x) : xs.countP f = xs.countP g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp [List.countP_cons, h x List.mem_cons_self, ht]

private theorem AnchorDAG.countP_sets_at (A : AnchorDAG P p) (k : ℕ) :
    A.vertexSets.countP (fun s => decide (s.card = k + 1)) =
      A.words.countP (fun qs => decide (qs.length = k)) := by
  rw [AnchorDAG.vertexSets, List.countP_map]
  apply countP_same_on_list
  intro qs hMem
  have hC := ((A.mem_words qs).mp hMem).2
  have hNo := anchored_nodup_of_angular (clique_angular hC)
  simp only [Function.comp_apply, List.toFinset_card_of_nodup hNo, List.length_cons,
    List.length_map, Nat.add_right_cancel_iff]

private theorem countP_flatten {A B : Type*} (xs : List A) (f : A → List B) (predicate : B → Bool) :
    (xs.flatMap f).countP predicate = (xs.map fun a => (f a).countP predicate).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.countP_append, ih]

noncomputable def countPolygonSizes (P : Input n)
    (prepare : (p : Fin n) → Counted (AnchorDAG (sheared P) p)) (cap : ℕ) :
    Counted (Vector ℕ (cap + 1)) := countSizesFrom prepare cap (List.finRange n)

theorem countPolygonSizes_correct (P : Input n) (hGP : GeneralPosition P)
    (prepare : (p : Fin n) → Counted (AnchorDAG (sheared P) p)) (hU : ∀ p, (prepare p).out.Unambiguous)
    (cap : ℕ) (k : Fin (cap + 1)) :
    (countPolygonSizes P prepare cap).out[k.val]'k.isLt =
      ((actualPolygons P).filter fun s => s.card = k.val + 1).card := by
  classical
  let make := fun p => (prepare p).out
  have hGQ : GeneralPosition (sheared P) := (generalPosition_sheared_iff P).mpr hGP
  have hNo := polygonSets_nodup make hGQ hU
  have hEq := polygonSets_toFinset make (sheared_x_injective P) hGQ
  rw [actualPolygons_sheared] at hEq
  have hPerAnchor : ((List.finRange n).map fun p => (make p).vertexSets.countP
      (fun s => decide (s.card = k.val + 1))).sum =
      ((List.finRange n).map fun p => (make p).words.countP (fun qs => decide (qs.length = k.val))).sum := by
    apply congrArg List.sum
    exact List.map_congr_left (fun p _ => (make p).countP_sets_at k.val)
  let selected := (polygonSets make).filter (fun s => decide (s.card = k.val + 1))
  have hSelected : selected.toFinset = (actualPolygons P).filter fun s => s.card = k.val + 1 := by
    unfold selected
    rw [← List.filter_toFinset, hEq]
  have hCard := congrArg Finset.card hSelected
  have hSelectedNo : selected.Nodup := hNo.filter _
  rw [List.toFinset_card_of_nodup hSelectedNo] at hCard
  have hLength : selected.length =
      ((List.finRange n).map fun p => (make p).vertexSets.countP (fun s => decide (s.card = k.val + 1))).sum := by
    simp only [selected, ← List.countP_eq_length_filter, polygonSets, countP_flatten]
  exact ((countSizesFrom_spec prepare cap (List.finRange n)).1 k).trans
    (hPerAnchor.symm.trans (hLength.symm.trans hCard))

end ConvexLean.EmptyDagSolve
