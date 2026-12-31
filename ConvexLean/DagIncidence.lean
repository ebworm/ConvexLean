import ConvexLean.DagReverse
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod

/-! Count paths through vertices using one forward and one backward table.
Each occurrence is accumulated through an indexed label slot. -/

namespace ConvexLean.DagDP.Indexed

open Cost (Counted)
open PathRepresentation (Walk)
open scoped BigOperators

variable {n m : Nat}

private theorem end_le (D : Indexed n) {s t : Fin n} {route : List (Fin n)}
    (h : Walk D.Arc s t route) : s ≤ t := by
  induction h with
  | nil => exact le_rfl
  | cons e _ ih => exact (D.advances e).le.trans ih

private theorem end_of_snoc (D : Indexed n) {s t u : Fin n} {xs : List (Fin n)}
    (h : Walk D.Arc s t (xs ++ [u])) : t = u := by
  obtain ⟨_, _, hs⟩ := Walk.append_iff.mp h
  cases hs with
  | cons _ ht => cases ht; rfl

private theorem end_mem (D : Indexed n) {s t : Fin n} {xs : List (Fin n)}
    (h : Walk D.Arc s t xs) : t ∈ s :: xs := by
  induction h with
  | nil => exact List.mem_cons_self
  | cons _ _ ih => exact List.mem_cons_of_mem _ ih

theorem split_at (D : Indexed n) {s t u : Fin n} {xs : List (Fin n)} :
    Walk D.Arc s t xs ∧ u ∈ s :: xs ↔
      ∃ pre post, xs = pre ++ post ∧ Walk D.Arc s u pre ∧ Walk D.Arc u t post := by
  constructor
  · rintro ⟨hx, hm⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨[], xs, rfl, .nil _, hx⟩
    · obtain ⟨before, after, rfl⟩ := List.mem_iff_append.mp hm
      have hWalk : Walk D.Arc s t ((before ++ [u]) ++ after) := by
        simpa [List.append_assoc] using hx
      obtain ⟨v, hPre, hPost⟩ := Walk.append_iff.mp hWalk
      cases end_of_snoc D hPre
      exact ⟨before ++ [u], after, by simp [List.append_assoc], hPre, hPost⟩
  · rintro ⟨pre, post, rfl, hPre, hPost⟩
    exact ⟨hPre.append hPost, by
      rw [← List.cons_append]
      exact List.mem_append_left _ (end_mem D hPre)⟩

theorem split_unique (D : Indexed n) {s u : Fin n} {pre₁ pre₂ post₁ post₂ : List (Fin n)}
    (hx : Walk D.Arc s u pre₁) (hy : Walk D.Arc s u pre₂)
    (he : pre₁ ++ post₁ = pre₂ ++ post₂) : pre₁ = pre₂ ∧ post₁ = post₂ := by
  induction pre₁ generalizing s pre₂ post₁ post₂ with
  | nil =>
    cases hx
    cases hy with
    | nil => exact ⟨rfl, he⟩
    | cons hArc hTail => exact ((D.end_le hTail).not_gt (D.advances hArc)).elim
  | cons a as ih =>
    cases hx with
    | cons hArc hTail =>
      cases pre₂ with
      | nil =>
        cases hy
        exact ((D.end_le hTail).not_gt (D.advances hArc)).elim
      | cons b bs =>
        cases hy with
        | cons hArc' hTail' =>
          obtain ⟨rfl, hEq⟩ := List.cons.inj he
          obtain ⟨rfl, hPost⟩ := ih hTail hTail' hEq
          exact ⟨rfl, hPost⟩

def throughPaths (D : Indexed n) (s t u : Fin n) : Finset (List (Fin n)) :=
  (D.paths t s).toFinset.filter fun route => u ∈ s :: route

theorem card_through (D : Indexed n) (s t u : Fin n) :
    (D.throughPaths s t u).card = (D.paths u s).length * (D.paths t u).length := by
  classical
  let prefixes := (D.paths u s).toFinset
  let suffixes := (D.paths t u).toFinset
  let pairs := prefixes ×ˢ suffixes
  let join (parts : List (Fin n) × List (Fin n)) := parts.1 ++ parts.2
  have hEq : D.throughPaths s t u = pairs.image join := by
    ext route
    constructor
    · intro h
      obtain ⟨hx, hm⟩ := Finset.mem_filter.mp h
      obtain ⟨pre, post, rfl, hPre, hPost⟩ :=
        (D.split_at).mp ⟨(D.mem_paths _ _ _).mp (List.mem_toFinset.mp hx), hm⟩
      exact Finset.mem_image.mpr ⟨(pre, post), Finset.mem_product.mpr
        ⟨List.mem_toFinset.mpr ((D.mem_paths _ _ _).mpr hPre),
          List.mem_toFinset.mpr ((D.mem_paths _ _ _).mpr hPost)⟩, rfl⟩
    · intro h
      obtain ⟨⟨pre, post⟩, hp, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hPre, hPost⟩ := Finset.mem_product.mp hp
      obtain ⟨hx, hm⟩ := D.split_at.mpr ⟨pre, post, rfl,
        (D.mem_paths _ _ _).mp (List.mem_toFinset.mp hPre),
        (D.mem_paths _ _ _).mp (List.mem_toFinset.mp hPost)⟩
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ((D.mem_paths _ _ _).mpr hx), hm⟩
  have hInj : Set.InjOn join (pairs : Set (List (Fin n) × List (Fin n))) := by
    intro a ha b hb he
    obtain ⟨ha, _⟩ := Finset.mem_product.mp ha
    obtain ⟨hb, _⟩ := Finset.mem_product.mp hb
    obtain ⟨h₁, h₂⟩ := D.split_unique
      ((D.mem_paths _ _ _).mp (List.mem_toFinset.mp ha))
      ((D.mem_paths _ _ _).mp (List.mem_toFinset.mp hb)) he
    exact Prod.ext h₁ h₂
  rw [hEq, Finset.card_image_of_injOn hInj]
  simp [pairs, prefixes, suffixes, List.toFinset_card_of_nodup, D.paths_nodup]

private def accumulate (label : Fin n → Option (Fin m)) (through : Fin n → Nat)
    (initial : Vector Nat m) : List (Fin n) → Counted (Vector Nat m)
  | [] => ⟨initial, 4⟩
  | u :: us =>
    let rest := accumulate label through initial us
    match label u with
    | none => ⟨rest.out, rest.steps + 8⟩
    | some a => ⟨rest.out.set a.val (rest.out.get a + through u) a.isLt, rest.steps + 16⟩

private theorem accumulate_get (label : Fin n → Option (Fin m)) (through : Fin n → Nat)
    (initial : Vector Nat m) (us : List (Fin n)) (a : Fin m) :
    (accumulate label through initial us).out.get a =
      initial.get a + (us.map fun u => if label u = some a then through u else 0).sum := by
  induction us with
  | nil => simp [accumulate]
  | cons u us ih =>
    cases h : label u with
    | none => simp [accumulate, h, ih]
    | some b =>
      simp only [accumulate, h]
      by_cases he : b = a
      · subst b
        change ((accumulate label through initial us).out.set a.val
          ((accumulate label through initial us).out.get a + through u) a.isLt)[a.val]'a.isLt = _
        rw [Vector.getElem_set_self]
        simp [ih, h]
        omega
      · change ((accumulate label through initial us).out.set b.val
          ((accumulate label through initial us).out.get b + through u) b.isLt)[a.val]'a.isLt = _
        rw [Vector.getElem_set_ne b.isLt a.isLt (fun h => he (Fin.ext h))]
        simpa [h, he, Vector.get] using ih

private theorem accumulate_steps (label : Fin n → Option (Fin m)) (through : Fin n → Nat)
    (initial : Vector Nat m) (us : List (Fin n)) :
    (accumulate label through initial us).steps ≤ 16 * us.length + 4 := by
  induction us with
  | nil => rfl
  | cons u us ih => cases h : label u <;> simp only [accumulate, h, List.length_cons] <;> omega

private theorem zero_length_count (D : Indexed n) (s t : Fin n) :
    getLength (D.runLengthsCounted (fun _ => false) t 0).out s 0 = (D.paths t s).length := by
  rw [(D.runLengthsCounted_verified (fun _ => false) t 0).1]
  simp [labelCount]

def runIncidences (D : Indexed n) (label : Fin n → Option (Fin m)) (s t : Fin n) :
    Counted (Vector Nat m × Nat) :=
  let reverse := D.transpose
  let prefixes := reverse.out.runLengthsCounted (fun _ => false) s.rev 0
  let suffixes := D.runLengthsCounted (fun _ => false) t 0
  let through := fun u => getLength prefixes.out u.rev 0 * getLength suffixes.out u 0
  let totals := accumulate label through (Vector.replicate m 0) (List.finRange n)
  ⟨(totals.out, getLength suffixes.out s 0),
    reverse.steps + prefixes.steps + suffixes.steps + totals.steps + 4 * m + 12⟩

theorem runIncidences_total (D : Indexed n) (label : Fin n → Option (Fin m)) (s t : Fin n) :
    (D.runIncidences label s t).out.2 = (D.paths t s).length :=
  zero_length_count D s t

theorem runIncidences_sum (D : Indexed n) (label : Fin n → Option (Fin m)) (s t : Fin n) (a : Fin m) :
    (D.runIncidences label s t).out.1.get a =
      ∑ u : Fin n, if label u = some a then (D.throughPaths s t u).card else 0 := by
  classical
  let through (u : Fin n) :=
    getLength (D.transpose.out.runLengthsCounted (fun _ => false) s.rev 0).out u.rev 0 *
      getLength (D.runLengthsCounted (fun _ => false) t 0).out u 0
  change (accumulate label through (Vector.replicate m 0) (List.finRange n)).out.get a = _
  rw [accumulate_get]
  have h (u : Fin n) : through u = (D.throughPaths s t u).card := by
    unfold through
    rw [zero_length_count, D.transpose_paths_length, zero_length_count, D.card_through]
  have hz : (Vector.replicate m (0 : Nat)).get a = 0 := by simp [Vector.get]
  simp only [h, hz, Nat.zero_add]
  rw [← List.sum_toFinset _ (List.nodup_finRange n)]
  have hr : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by ext u; simp
  rw [hr]

theorem runIncidences_steps (D : Indexed n) (label : Fin n → Option (Fin m)) (s t : Fin n) :
    (D.runIncidences label s t).steps ≤ 32 * D.arcCount + 68 * n + 4 * m + 28 := by
  let reverse := D.transpose
  let prefixes := reverse.out.runLengthsCounted (fun _ => false) s.rev 0
  let suffixes := D.runLengthsCounted (fun _ => false) t 0
  let through := fun u => getLength prefixes.out u.rev 0 * getLength suffixes.out u 0
  let totals := accumulate label through (Vector.replicate m 0) (List.finRange n)
  have hPrefix : prefixes.steps = 16 * n + 8 * reverse.out.arcCount := by
    simpa [prefixes, arcCount] using (reverse.out.runLengthsCounted_verified (fun _ => false) s.rev 0).2
  have hSuffix : suffixes.steps = 16 * n + 8 * D.arcCount := by
    simpa [suffixes, arcCount] using (D.runLengthsCounted_verified (fun _ => false) t 0).2
  have hTotal : totals.steps ≤ 16 * n + 4 := by
    simpa only [totals, List.length_finRange] using accumulate_steps label through
      (Vector.replicate m 0) (List.finRange n)
  change reverse.steps + prefixes.steps + suffixes.steps + totals.steps + 4 * m + 12 ≤
    32 * D.arcCount + 68 * n + 4 * m + 28
  rw [show reverse.steps = _ from D.transpose_steps, hPrefix, hSuffix,
    show reverse.out.arcCount = D.arcCount from D.transpose_arcCount]
  omega

private theorem unique_emitted_node (label : Fin n → Option (Fin m)) {xs : List (Fin n)}
    (hn : (xs.filterMap label).Nodup) {u v : Fin n} {a : Fin m}
    (hu : u ∈ xs) (hv : v ∈ xs) (hlu : label u = some a) (hlv : label v = some a) : u = v := by
  induction xs with
  | nil => simp at hu
  | cons x xs ih =>
    rcases List.mem_cons.mp hu with huHead | huTail
    · rcases List.mem_cons.mp hv with hvHead | hvTail
      · exact huHead.trans hvHead.symm
      · have ht : a ∈ xs.filterMap label := List.mem_filterMap.mpr ⟨v, hvTail, hlv⟩
        have he : label x = some a := huHead ▸ hlu
        simp [he, ht] at hn
    · rcases List.mem_cons.mp hv with hvHead | hvTail
      · have ht : a ∈ xs.filterMap label := List.mem_filterMap.mpr ⟨u, huTail, hlu⟩
        have he : label x = some a := hvHead ▸ hlv
        simp [he, ht] at hn
      · apply ih _ huTail hvTail
        cases h : label x <;> simp [h] at hn
        · exact hn
        · exact hn.2

private theorem filtered_card_sum {α : Type*} (xs : Finset α) (predicate : α → Prop)
    [DecidablePred predicate] :
    (xs.filter predicate).card = ∑ x ∈ xs, if predicate x then 1 else 0 := by
  classical
  induction xs using Finset.induction_on with
  | empty => simp
  | @insert a xs ha ih =>
    have hf : a ∉ xs.filter predicate := fun h => ha (Finset.mem_filter.mp h).1
    by_cases h : predicate a <;> simp [Finset.filter_insert, h, ha, hf, ih, Nat.add_comm]

private theorem emission_sum (label : Fin n → Option (Fin m)) (xs : List (Fin n)) (a : Fin m)
    (hn : (xs.filterMap label).Nodup) :
    (∑ u : Fin n, if label u = some a ∧ u ∈ xs then 1 else 0) =
      if a ∈ xs.filterMap label then 1 else 0 := by
  classical
  let hits := (Finset.univ : Finset (Fin n)).filter fun u => label u = some a ∧ u ∈ xs
  have he : hits.card = (∑ u : Fin n, if label u = some a ∧ u ∈ xs then 1 else 0) :=
    filtered_card_sum _ _
  rw [← he]
  by_cases hm : a ∈ xs.filterMap label
  · obtain ⟨v, hv, hl⟩ := List.mem_filterMap.mp hm
    have hOne : hits = {v} := by
      ext u
      simp only [hits, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hu => unique_emitted_node label hn hu.2 hv hu.1 hl, fun hh => hh.symm ▸ ⟨hl, hv⟩⟩
    simp [hm, hOne]
  · have hEmpty : hits = ∅ := by
      ext u
      simp only [hits, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun h => hm (List.mem_filterMap.mpr ⟨u, h.2, h.1⟩)
    simp [hm, hEmpty]

/-- A path contributes once to each emitted label provided no accepting
path emits that label twice. This includes source and sink labels. -/
theorem runIncidences_correct (D : Indexed n) (label : Fin n → Option (Fin m)) (s t : Fin n)
    (hNo : ∀ xs, Walk D.Arc s t xs → ((s :: xs).filterMap label).Nodup) (a : Fin m) :
    (D.runIncidences label s t).out.1.get a =
      (D.paths t s).countP (fun xs => decide (a ∈ (s :: xs).filterMap label)) := by
  classical
  let routes := (D.paths t s).toFinset
  have hRow (u : Fin n) :
      (if label u = some a then (D.throughPaths s t u).card else 0) =
        ∑ xs ∈ routes, if label u = some a ∧ u ∈ s :: xs then 1 else 0 := by
    by_cases he : label u = some a
    · simp [throughPaths, routes, he, filtered_card_sum]
    · simp [he]
  have hFilter : (routes.filter fun xs => a ∈ (s :: xs).filterMap label) =
      ((D.paths t s).filter fun xs => decide (a ∈ (s :: xs).filterMap label)).toFinset := by
    ext xs
    simp [routes]
  calc
    _ = ∑ u : Fin n, if label u = some a then (D.throughPaths s t u).card else 0 :=
      D.runIncidences_sum label s t a
    _ = ∑ u : Fin n, ∑ xs ∈ routes, if label u = some a ∧ u ∈ s :: xs then 1 else 0 :=
      Finset.sum_congr rfl fun u _ => hRow u
    _ = ∑ xs ∈ routes, ∑ u : Fin n, if label u = some a ∧ u ∈ s :: xs then 1 else 0 :=
      Finset.sum_comm
    _ = ∑ xs ∈ routes, if a ∈ (s :: xs).filterMap label then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro xs hx
      exact emission_sum label (s :: xs) a (hNo xs ((D.mem_paths _ _ _).mp (List.mem_toFinset.mp hx)))
    _ = (routes.filter fun xs => a ∈ (s :: xs).filterMap label).card := (filtered_card_sum _ _).symm
    _ = _ := by
      rw [hFilter, List.countP_eq_length_filter]
      exact List.toFinset_card_of_nodup ((D.paths_nodup t s).filter _)

end ConvexLean.DagDP.Indexed
