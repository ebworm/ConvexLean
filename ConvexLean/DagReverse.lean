import ConvexLean.DagLengths
import ConvexLean.DagLongest
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card

/-! Reverse a numbered DAG by transposing its adjacency lists, and
identify the counted reverse paths with forward paths. -/

namespace ConvexLean.DagDP.Indexed

open Cost (Counted)
open PathRepresentation (Walk)
open scoped BigOperators

variable {n : Nat}

private abbrev Buckets (n : Nat) := Vector (List (Fin n)) n

private def pushIncoming (u : Fin n) (bucket : Buckets n) : List (Fin n) → Counted (Buckets n)
  | [] => ⟨bucket, 4⟩
  | v :: vs =>
    let rest := pushIncoming u bucket vs
    ⟨rest.out.set v.rev.val (u.rev :: rest.out.get v.rev) v.rev.isLt, rest.steps + 16⟩

private theorem pushIncoming_get (u v : Fin n) (bucket : Buckets n)
    (outs : List (Fin n)) (hn : outs.Nodup) :
    (pushIncoming u bucket outs).out.get v.rev =
      if v ∈ outs then u.rev :: bucket.get v.rev else bucket.get v.rev := by
  induction outs with
  | nil => simp [pushIncoming]
  | cons a as ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hn
    have hh := ih ht
    by_cases he : v = a
    · subst v
      change ((pushIncoming u bucket as).out.set a.rev.val
        (u.rev :: (pushIncoming u bucket as).out.get a.rev) a.rev.isLt)[a.rev.val]'a.rev.isLt = _
      rw [Vector.getElem_set_self]
      simp [hh, ha]
    · have hneq : a.rev.val ≠ v.rev.val := fun h =>
        he ((Fin.rev_inj.mp (Fin.ext h)).symm)
      change ((pushIncoming u bucket as).out.set a.rev.val
        (u.rev :: (pushIncoming u bucket as).out.get a.rev) a.rev.isLt)[v.rev.val]'v.rev.isLt = _
      rw [Vector.getElem_set_ne a.rev.isLt v.rev.isLt hneq]
      simpa [List.mem_cons, he, Vector.get] using hh

private theorem pushIncoming_steps (u : Fin n) (bucket : Buckets n) (outs : List (Fin n)) :
    (pushIncoming u bucket outs).steps = 16 * outs.length + 4 := by
  induction outs with
  | nil => rfl
  | cons a as ih => simp only [pushIncoming, ih, List.length_cons, Nat.mul_succ]

private def transposeFrom (D : Indexed n) : List (Fin n) → Counted (Buckets n)
  | [] => ⟨Vector.replicate n [], 4⟩
  | u :: us =>
    let tail := transposeFrom D us
    let row := pushIncoming u tail.out (D.successors u)
    ⟨row.out, tail.steps + row.steps + 8⟩

private theorem transposeFrom_get (D : Indexed n) (us : List (Fin n)) (v : Fin n) :
    (transposeFrom D us).out.get v.rev =
      (us.filter fun u => decide (v ∈ D.successors u)).map Fin.rev := by
  induction us with
  | nil => simp [transposeFrom, Vector.get]
  | cons u us ih =>
    simp only [transposeFrom, pushIncoming_get u v _ _ (D.successors_nodup u), ih, List.filter_cons]
    by_cases h : v ∈ D.successors u <;> simp [h]

private theorem transposeFrom_steps (D : Indexed n) (us : List (Fin n)) :
    (transposeFrom D us).steps =
      16 * (us.map fun u => (D.successors u).length).sum + 12 * us.length + 4 := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simp only [transposeFrom, ih, pushIncoming_steps, List.map_cons, List.sum_cons, List.length_cons,
      Nat.mul_add, Nat.mul_succ]
    omega

private theorem rev_injective : Function.Injective (Fin.rev : Fin n → Fin n) :=
  fun _ _ h => Fin.rev_inj.mp h

private def transposeGraph (D : Indexed n) : Indexed n :=
  let incoming := (transposeFrom D (List.finRange n)).out
  { successors := incoming.get
    advances := by
      intro u v hv
      have hu : (u.rev.rev) = u := Fin.rev_rev _
      change v ∈ (transposeFrom D (List.finRange n)).out.get u at hv
      rw [← hu, transposeFrom_get] at hv
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      have hw' : u.rev ∈ D.successors w := of_decide_eq_true (List.mem_filter.mp hw).2
      rw [← hu]
      exact Fin.rev_lt_rev.mpr (D.advances hw')
    successors_nodup := by
      intro u
      change ((transposeFrom D (List.finRange n)).out.get u).Nodup
      rw [← Fin.rev_rev u, transposeFrom_get]
      exact ((List.nodup_finRange n).filter _).map rev_injective }

/-- Every original arc causes one push in the reverse adjacency vector. -/
def transpose (D : Indexed n) : Counted (Indexed n) :=
  ⟨transposeGraph D, (transposeFrom D (List.finRange n)).steps + 8 * n + 8⟩

theorem transpose_steps (D : Indexed n) :
    (D.transpose).steps = 16 * D.arcCount + 20 * n + 12 := by
  simp only [transpose, transposeFrom_steps, List.length_finRange, arcCount]
  omega

theorem transpose_arc (D : Indexed n) (u v : Fin n) :
    D.transpose.out.Arc v.rev u.rev ↔ D.Arc u v := by
  change u.rev ∈ (transposeFrom D (List.finRange n)).out.get v.rev ↔ v ∈ D.successors u
  rw [transposeFrom_get]
  simp [List.mem_map, List.mem_filter]

private def volume (table : Buckets n) : Nat := ∑ u : Fin n, (table.get u).length

private theorem volume_push (table : Buckets n) (v u : Fin n) :
    volume (table.set v.val (u :: table.get v) v.isLt) = volume table + 1 := by
  classical
  let updated := table.set v.val (u :: table.get v) v.isLt
  have hSum :
      (∑ w ∈ (Finset.univ : Finset (Fin n)).erase v, (updated.get w).length) =
        ∑ w ∈ (Finset.univ : Finset (Fin n)).erase v, (table.get w).length := by
    apply Finset.sum_congr rfl
    intro w hw
    have hn : v.val ≠ w.val := fun h => (Finset.mem_erase.mp hw).1 (Fin.ext h.symm)
    change ((table.set v.val (u :: table.get v) v.isLt)[w.val]'w.isLt).length =
      (table.get w).length
    rw [Vector.getElem_set_ne v.isLt w.isLt hn]
    rfl
  have hv : (updated.get v).length = (table.get v).length + 1 := by
    change ((table.set v.val (u :: table.get v) v.isLt)[v.val]'v.isLt).length = _
    rw [Vector.getElem_set_self, List.length_cons]
  have hsplit (f : Fin n → Nat) :
      (∑ w ∈ (Finset.univ : Finset (Fin n)).erase v, f w) + f v = ∑ w : Fin n, f w :=
    Finset.sum_erase_add _ _ (Finset.mem_univ _)
  change volume updated = volume table + 1
  unfold volume
  rw [← hsplit (fun w => (updated.get w).length), hSum, hv,
    ← hsplit (fun w => (table.get w).length)]
  omega

private theorem pushIncoming_volume (u : Fin n) (table : Buckets n) (xs : List (Fin n)) :
    volume (pushIncoming u table xs).out = volume table + xs.length := by
  induction xs with
  | nil => simp [pushIncoming]
  | cons a as ih =>
    simp only [pushIncoming, volume_push, ih, List.length_cons]
    omega

private theorem transposeFrom_volume (D : Indexed n) (us : List (Fin n)) :
    volume (transposeFrom D us).out = (us.map fun u => (D.successors u).length).sum := by
  induction us with
  | nil => simp [transposeFrom, volume, Vector.get]
  | cons u us ih =>
    simp only [transposeFrom, pushIncoming_volume, ih, List.map_cons, List.sum_cons]
    omega

theorem transpose_arcCount (D : Indexed n) : D.transpose.out.arcCount = D.arcCount := by
  unfold arcCount
  change ((List.finRange n).map (fun u => ((transposeFrom D (List.finRange n)).out.get u).length)).sum = _
  rw [← List.sum_toFinset _ (List.nodup_finRange n)]
  have hFin : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by ext x; simp
  rw [hFin]
  exact transposeFrom_volume D (List.finRange n)

private def reverseRoute (u : Fin n) : List (Fin n) → List (Fin n)
  | [] => []
  | v :: vs => reverseRoute v vs ++ [u.rev]

private theorem reverse_walk {D E : Indexed n} (hRel : ∀ u v, D.Arc u v → E.Arc v.rev u.rev)
    {u v : Fin n} {xs : List (Fin n)} (h : Walk D.Arc u v xs) :
    Walk E.Arc v.rev u.rev (reverseRoute u xs) := by
  induction h with
  | nil => exact .nil _
  | cons he _ ih => exact ih.append (.cons (hRel _ _ he) (.nil _))

private theorem reverse_vertices {D : Indexed n} {u v : Fin n} {xs : List (Fin n)}
    (h : Walk D.Arc u v xs) :
    v.rev :: reverseRoute u xs = ((u :: xs).map Fin.rev).reverse := by
  induction h with
  | nil => rfl
  | @cons u v w vs he ht ih =>
    have hh := congrArg (fun l => l ++ [u.rev]) ih
    simpa only [reverseRoute, List.map_cons, List.reverse_cons, List.cons_append] using hh

private theorem reverse_route_inverse {D E : Indexed n} (hRel : ∀ u v, D.Arc u v → E.Arc v.rev u.rev)
    {u v : Fin n} {xs : List (Fin n)} (h : Walk D.Arc u v xs) :
    reverseRoute v.rev (reverseRoute u xs) = xs := by
  have hr := reverse_vertices (reverse_walk hRel h)
  rw [reverse_vertices h] at hr
  have he : (u :: xs) = u.rev.rev :: reverseRoute v.rev (reverseRoute u xs) := by
    simpa [List.map_reverse, List.map_map, Function.comp_def] using hr.symm
  exact (List.cons.inj he).2.symm

/-- Reversing a path and its ranks gives a bijection, including the empty
path when the two endpoints coincide. -/
theorem transpose_paths_length (D : Indexed n) (u v : Fin n) :
    (D.transpose.out.paths u.rev v.rev).length = (D.paths v u).length := by
  classical
  let E := D.transpose.out
  let before := (D.paths v u).toFinset
  let after := (E.paths u.rev v.rev).toFinset
  have hRel (a b : Fin n) (h : D.Arc a b) : E.Arc b.rev a.rev := (D.transpose_arc a b).mpr h
  have hBack (a b : Fin n) (h : E.Arc a b) : D.Arc b.rev a.rev := by
    apply (D.transpose_arc b.rev a.rev).mp
    simpa using h
  let routes : before ≃ after :=
    { toFun := fun xs =>
        ⟨reverseRoute u xs.val, List.mem_toFinset.mpr ((E.mem_paths _ _ _).mpr
          (reverse_walk hRel ((D.mem_paths _ _ _).mp (List.mem_toFinset.mp xs.property))))⟩
      invFun := fun xs =>
        ⟨reverseRoute v.rev xs.val, List.mem_toFinset.mpr ((D.mem_paths _ _ _).mpr (by
          simpa using reverse_walk hBack ((E.mem_paths _ _ _).mp (List.mem_toFinset.mp xs.property))))⟩
      left_inv := fun xs =>
        Subtype.ext (reverse_route_inverse hRel ((D.mem_paths _ _ _).mp (List.mem_toFinset.mp xs.property)))
      right_inv := fun xs => Subtype.ext (by
        have h := reverse_route_inverse hBack ((E.mem_paths _ _ _).mp (List.mem_toFinset.mp xs.property))
        simpa using h) }
  have hcard := Fintype.card_congr routes
  rw [Fintype.card_coe, Fintype.card_coe] at hcard
  change (D.paths v u).toFinset.card = (E.paths u.rev v.rev).toFinset.card at hcard
  rw [List.toFinset_card_of_nodup (D.paths_nodup v u),
    List.toFinset_card_of_nodup (E.paths_nodup u.rev v.rev)] at hcard
  exact hcard.symm

private theorem reverse_labelCount {D : Indexed n} {u v : Fin n} {xs : List (Fin n)}
    (label : Fin n → Bool) (h : Walk D.Arc u v xs) :
    labelCount (label ∘ Fin.rev) (v.rev :: reverseRoute u xs) =
      labelCount label (u :: xs) := by
  rw [reverse_vertices h]
  cases he : label u <;> simp [labelCount,List.filter_map,Function.comp_def,List.filter_cons,he]

/-- Reversing the path preserves the number of labels, including both endpoints. -/
theorem transpose_lengthValue (D : Indexed n) (label : Fin n → Bool) (u v : Fin n) (length : ℕ) :
    D.transpose.out.lengthValue (label ∘ Fin.rev) u.rev v.rev length =
      D.lengthValue label v u length := by
  classical
  let E := D.transpose.out
  let front := (D.paths v u).filter (fun xs => decide (labelCount label (u :: xs) = length))
  let back := (E.paths u.rev v.rev).filter
    (fun xs => decide (labelCount (label ∘ Fin.rev) (v.rev :: xs) = length))
  have hRel (a b : Fin n) (h : D.Arc a b) : E.Arc b.rev a.rev := (D.transpose_arc a b).mpr h
  have hBack (a b : Fin n) (h : E.Arc a b) : D.Arc b.rev a.rev := by
    apply (D.transpose_arc b.rev a.rev).mp
    simpa using h
  have hFront {xs : List (Fin n)} (hx : xs ∈ front.toFinset) :
      Walk D.Arc u v xs ∧ labelCount label (u :: xs) = length := by
    obtain ⟨hP,hL⟩ := List.mem_filter.mp (List.mem_toFinset.mp hx)
    exact ⟨(D.mem_paths ..).mp hP,of_decide_eq_true hL⟩
  have hRear {xs : List (Fin n)} (hx : xs ∈ back.toFinset) :
      Walk E.Arc v.rev u.rev xs ∧ labelCount (label ∘ Fin.rev) (v.rev :: xs) = length := by
    obtain ⟨hP,hL⟩ := List.mem_filter.mp (List.mem_toFinset.mp hx)
    exact ⟨(E.mem_paths ..).mp hP,of_decide_eq_true hL⟩
  let routes : front.toFinset ≃ back.toFinset :=
    { toFun := fun xs =>
        ⟨reverseRoute u xs.val,List.mem_toFinset.mpr (List.mem_filter.mpr
          ⟨(E.mem_paths ..).mpr (reverse_walk hRel (hFront xs.property).1),
            decide_eq_true ((reverse_labelCount label (hFront xs.property).1).trans (hFront xs.property).2)⟩)⟩
      invFun := fun xs => by
        refine ⟨reverseRoute v.rev xs.val,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨?_,?_⟩)⟩
        · apply (D.mem_paths ..).mpr
          simpa using reverse_walk hBack (hRear xs.property).1
        · have hl := reverse_labelCount (label ∘ Fin.rev) (hRear xs.property).1
          apply decide_eq_true
          simpa [Function.comp_def] using hl.trans (hRear xs.property).2
      left_inv := fun xs => Subtype.ext (reverse_route_inverse hRel (hFront xs.property).1)
      right_inv := fun xs => Subtype.ext (by simpa using reverse_route_inverse hBack (hRear xs.property).1) }
  have hCard := Fintype.card_congr routes
  rw [Fintype.card_coe,Fintype.card_coe,List.toFinset_card_of_nodup
    ((D.paths_nodup v u).filter _),List.toFinset_card_of_nodup ((E.paths_nodup u.rev v.rev).filter _)] at hCard
  rw [lengthValue_spec,lengthValue_spec,List.countP_eq_length_filter,List.countP_eq_length_filter]
  exact hCard.symm

end ConvexLean.DagDP.Indexed
