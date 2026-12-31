import ConvexLean.OrdinarySparse
import ConvexLean.AnchorDAGUnion
import ConvexLean.PathLengthFilter
import ConvexLean.RayTerrainSized

/-! A single ordinary-polygon DAG with the required first vertex in its labels. -/

namespace ConvexLean.OrdinaryDAG

open Projection PathRepresentation AnchorUnion
open scoped Classical BigOperators

variable {n : ℕ}

def relabel {N A B : Type*} (D : LabeledDAG N A) (f : A → B) : LabeledDAG N B where
  arc := D.arc
  rank := D.rank
  advances := D.advances
  label u := (D.label u).map f
  source := D.source
  sink := D.sink
  source_ne_sink := D.source_ne_sink
  source_empty := by simp [D.source_empty]
  sink_empty := by simp [D.sink_empty]

theorem relabel_read {N A B : Type*} (D : LabeledDAG N A) (f : A → B) (xs : List N) :
    (relabel D f).read xs = (D.read xs).map f := by
  simp only [LabeledDAG.read, List.map_filterMap, relabel, Function.comp_def]

theorem relabel_spells {N A B : Type*} (D : LabeledDAG N A) (f : A → B) (w : List B) :
    (relabel D f).Spells w ↔ ∃ x, x.map f = w ∧ D.Spells x := by
  constructor
  · rintro ⟨xs, hx, hRead⟩
    rw [relabel_read] at hRead
    exact ⟨D.read xs, hRead, xs, hx, rfl⟩
  · rintro ⟨x, hx, ys, hPath, hRead⟩
    refine ⟨ys, hPath, ?_⟩
    rw [relabel_read, hRead, hx]

theorem relabel_unambiguous {N A B : Type*} (D : LabeledDAG N A) {f : A → B} (hf : Function.Injective f)
    (hD : D.Unambiguous) : (relabel D f).Unambiguous := by
  intro xs ys hX hY hRead
  rw [relabel_read, relabel_read] at hRead
  exact hD xs ys hX hY (List.map_injective_iff.mpr hf hRead)

noncomputable abbrev terrainCount (P : Input n) (p : Fin n) := Nat.card (RightVertex P p)

noncomputable def terrainLabel (P : Input n) (p : Fin n) (hGP : GeneralPosition P) (v : Fin (terrainCount P p)) : Fin n :=
  (CutDAGAdapter.terrainIndex P p hGP v).val

noncomputable def branch (P : Input n) (hGP : GeneralPosition P) (p : Fin n) :
    LabeledDAG (Expanded (terrainCount P p)) (Fin n) :=
  relabel (expanded (orderedTerrain P p hGP)) (terrainLabel P p hGP)

private theorem terrainCount_le (P : Input n) (p : Fin n) : terrainCount P p ≤ n := by
  exact rightVertex_card_le P p

private theorem rank_lt_bound {m : ℕ} (u : Expanded m) : u.rank < (m + 1) * (m + 2) + 1 := by
  have band (v : Fin m) : (v.val + 1) * (m + 2) ≤ (m + 1) * (m + 2) :=
    Nat.mul_le_mul_right (m + 2) (by omega)
  cases u with
  | inr pair =>
    obtain ⟨v, i⟩ := pair
    have h := band v
    rw [Nat.add_mul, Nat.one_mul] at h
    change v.val * (m + 2) + i.val + 2 < _
    have hi := i.isLt
    omega
  | inl u =>
    cases u with
    | source => exact Nat.succ_pos _
    | sink => exact Nat.lt_succ_self _
    | first v =>
      have h := band v
      rw [Nat.add_mul, Nat.one_mul] at h
      change v.val * (m + 2) + 1 < _
      omega
    | turned _ v =>
      have h := band v
      rw [Nat.add_mul, Nat.one_mul] at h
      change v.val * (m + 2) + 1 < _
      omega

theorem branch_rank (P : Input n) (hGP : GeneralPosition P) (p : Fin n) (u : Expanded (terrainCount P p)) :
    (branch P hGP p).rank u < (n + 1) * (n + 2) + 1 :=
  (rank_lt_bound u).trans_le (Nat.add_le_add_right (Nat.mul_le_mul
    (Nat.add_le_add_right (terrainCount_le P p) _) (Nat.add_le_add_right (terrainCount_le P p) _)) _)

noncomputable def allAnchors (P : Input n) (hGP : GeneralPosition P) :
    LabeledDAG (Vertex (fun p => Expanded (terrainCount P p))) (Fin n) :=
  graph (branch P hGP) id (fun _ => inferInstance) ((n + 1) * (n + 2) + 1) (branch_rank P hGP)

def StandardPolygon (P : Input n) (w : List (Fin n)) : Prop := ∃ p vs,
  w = p :: vs ∧ 2 ≤ vs.length ∧ (∀ v ∈ vs, (P.pt p).1 < (P.pt v).1) ∧
    CCW P (p :: vs) ∧ InConvexPosition (pts P (p :: vs).toFinset)

def Before (P : Input n) (p v : Fin n) : Prop :=
  (P.pt p).1 < (P.pt v).1 ∨ ((P.pt p).1 = (P.pt v).1 ∧ (P.pt p).2 < (P.pt v).2)

theorem before_iff_sheared_x (P : Input n) (p v : Fin n) :
    Before P p v ↔ ((sheared P).pt p).1 < ((sheared P).pt v).1 := by
  constructor
  · rintro (h | ⟨hx, hy⟩)
    · exact sheared_x_lt P p v h
    · exact sheared_x_lt_of_tie P p v hx hy
  · intro h
    rcases lt_trichotomy (P.pt p).1 (P.pt v).1 with hx | hx | hx
    · exact Or.inl hx
    · rcases lt_trichotomy (P.pt p).2 (P.pt v).2 with hy | hy | hy
      · exact Or.inr ⟨hx, hy⟩
      · exfalso
        have he := P.distinct (Prod.ext hx hy)
        exact h.ne (congrArg (fun z => ((sheared P).pt z).1) he)
      · exact (h.not_gt (sheared_x_lt_of_tie P v p hx.symm hy)).elim
    · exact (h.not_gt (sheared_x_lt P v p hx)).elim

def CanonicalPolygon (P : Input n) (w : List (Fin n)) : Prop := ∃ p vs,
  w = p :: vs ∧ 2 ≤ vs.length ∧ (∀ v ∈ vs, Before P p v) ∧
    CCW P (p :: vs) ∧ InConvexPosition (pts P (p :: vs).toFinset)

theorem standard_sheared_iff (P : Input n) (w : List (Fin n)) :
    StandardPolygon (sheared P) w ↔ CanonicalPolygon P w := by
  constructor
  · rintro ⟨p, vs, rfl, hLen, hFirst, hC, hP⟩
    exact ⟨p, vs, rfl, hLen, fun v hv => (before_iff_sheared_x P p v).mpr (hFirst v hv),
      (ccw_sheared_iff P _).mp hC, (position_sheared_iff P _).mp hP⟩
  · rintro ⟨p, vs, rfl, hLen, hFirst, hC, hP⟩
    exact ⟨p, vs, rfl, hLen, fun v hv => (before_iff_sheared_x P p v).mp (hFirst v hv),
      (ccw_sheared_iff P _).mpr hC, (position_sheared_iff P _).mpr hP⟩

theorem rightward_preimage (P : Input n) (p : Fin n) (xs : List (Fin n))
    (h : ∀ v ∈ xs, (P.pt p).1 < (P.pt v).1) : ∃ ys : List (RightVertex P p), indices ys = xs := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨ys, he⟩ := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    exact ⟨⟨x, h x List.mem_cons_self⟩ :: ys, by simp [indices, he]⟩

theorem allAnchors_represents (P : Input n) (hGP : GeneralPosition P) :
    (allAnchors P hGP).Represents (StandardPolygon P) := by
  intro w
  rw [allAnchors, AnchorUnion.spells]
  constructor
  · rintro ⟨p, vs, rfl, hLocal⟩
    obtain ⟨ranks, rfl, hWord⟩ := (relabel_spells _ _ _).mp hLocal
    let lifted := ranks.map (CutDAGAdapter.terrainIndex P p hGP)
    obtain ⟨hLen, hTurn, hPos⟩ := (expanded_polygon P p hGP ranks).mp hWord
    have hMap : ranks.map (terrainLabel P p hGP) = indices lifted := by simp [terrainLabel, lifted, List.map_map, Function.comp_def]
    rw [hMap]
    refine ⟨p, indices lifted, rfl, ?_, ?_, hTurn, hPos⟩
    · simpa only [List.length_map, lifted] using hLen
    · intro v hv
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
      exact u.property
  · rintro ⟨p, vs, rfl, hLen, hRight, hCcw, hPos⟩
    obtain ⟨ys, rfl⟩ := rightward_preimage P p vs hRight
    let ranks := ys.map (CutDAGAdapter.terrainIndex P p hGP).toEquiv.symm
    have hYs : ranks.map (CutDAGAdapter.terrainIndex P p hGP) = ys := by simp [ranks, List.map_map, Function.comp_def]
    refine ⟨p, indices ys, rfl, (relabel_spells _ _ _).mpr ⟨ranks, ?_, ?_⟩⟩
    · rw [← hYs]
      simp [terrainLabel, List.map_map, Function.comp_def]
    · apply (expanded_polygon P p hGP ranks).mpr
      rw [hYs]
      exact ⟨by simpa only [List.length_map] using hLen, hCcw, hPos⟩

theorem allAnchors_unambiguous (P : Input n) (hGP : GeneralPosition P) : (allAnchors P hGP).Unambiguous := by
  apply AnchorUnion.unambiguous _ _ _ _ _ Function.injective_id
  intro p
  exact relabel_unambiguous _ (Subtype.val_injective.comp (CutDAGAdapter.terrainIndex P p hGP).toEquiv.injective)
    (expanded_unambiguous _)

theorem allAnchors_canonical (P : Input n) (hGP : GeneralPosition P) :
    (allAnchors (sheared P) ((generalPosition_sheared_iff P).mpr hGP)).Represents (CanonicalPolygon P) :=
  fun w => (allAnchors_represents _ _ w).trans (standard_sheared_iff P w)

theorem allAnchors_size (P : Input n) (hGP : GeneralPosition P) :
    let V := Vertex (fun p => Expanded (terrainCount P p))
    Fintype.card V + (Finset.univ.filter (fun e : V × V => (allAnchors P hGP).arc e.1 e.2)).card ≤
      2 + 2 * n + n * (2 + 2 * n + 7 * n ^ 2) := by
  let nodes (p : Fin n) := Fintype.card (Expanded (terrainCount P p))
  let arcs (p : Fin n) := (Finset.univ.filter (fun e : Expanded (terrainCount P p) × Expanded (terrainCount P p) =>
    ExpandedStep (orderedTerrain P p hGP) e.1 e.2)).card
  have hEach (p : Fin n) : nodes p + arcs p ≤ 2 + 2 * n + 7 * n ^ 2 := by
    have h := expanded_size (orderedTerrain P p hGP)
    have hLe : terrainCount P p ≤ n := terrainCount_le P p
    exact h.trans (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hLe) 2)
      (Nat.mul_le_mul_left 7 (Nat.pow_le_pow_left hLe 2)))
  have hArcs := AnchorUnion.arc_count (branch P hGP)
  change _ ≤ 2 * n + ∑ p : Fin n, arcs p at hArcs
  have hNodes : Fintype.card (Vertex (fun p => Expanded (terrainCount P p))) = 2 + ∑ p : Fin n, nodes p := by
    simp [Vertex, nodes, Fintype.card_sigma]
  change Fintype.card (Vertex (fun p => Expanded (terrainCount P p))) +
    (Finset.univ.filter (fun e : Vertex (fun p => Expanded (terrainCount P p)) × Vertex (fun p => Expanded (terrainCount P p)) =>
      Arc (branch P hGP) e.1 e.2)).card ≤ _
  rw [hNodes]
  apply (Nat.add_le_add_left hArcs _).trans
  calc
    _ = 2 + 2 * n + ∑ p : Fin n, (nodes p + arcs p) := by rw [Finset.sum_add_distrib]; omega
    _ ≤ _ := by
      apply Nat.add_le_add_left
      simpa using (Finset.sum_le_sum (s := Finset.univ) (fun p _ => hEach p))

noncomputable def allHexagons (P : Input n) (hGP : GeneralPosition P) := (allAnchors P hGP).exactLength 6

theorem allHexagons_represents (P : Input n) (hGP : GeneralPosition P) :
    (allHexagons P hGP).Represents (fun word => StandardPolygon P word ∧ word.length = 6) := by
  intro word
  rw [allHexagons, LabeledDAG.exactLength_spells, allAnchors_represents]

theorem allHexagons_unambiguous (P : Input n) (hGP : GeneralPosition P) : (allHexagons P hGP).Unambiguous :=
  (allAnchors P hGP).exactLength_unambiguous (allAnchors_unambiguous P hGP)

theorem allHexagons_canonical (P : Input n) (hGP : GeneralPosition P) :
    (allHexagons (sheared P) ((generalPosition_sheared_iff P).mpr hGP)).Represents
      (fun w => CanonicalPolygon P w ∧ w.length = 6) := by
  intro w
  exact (allHexagons_represents _ _ w).trans (and_congr (standard_sheared_iff P w) Iff.rfl)

theorem allHexagons_size (P : Input n) (hGP : GeneralPosition P) :
    let V := Vertex (fun p => Expanded (terrainCount P p)) × Fin 7
    Fintype.card V + (Finset.univ.filter (fun e : V × V => (allHexagons P hGP).arc e.1 e.2)).card ≤
      7 * (2 + 2 * n + n * (2 + 2 * n + 7 * n ^ 2)) := by
  exact ((allAnchors P hGP).exactLength_size 6).trans (Nat.mul_le_mul_left _ (allAnchors_size P hGP))

noncomputable def oneAnchor (P : Input n) (hGP : GeneralPosition P) (p : Fin n) :=
  prefixed (branch P hGP p) p ((n + 1) * (n + 2) + 1) (branch_rank P hGP p)

theorem oneAnchor_canonical (P : Input n) (hGP : GeneralPosition P) (p : Fin n) :
    (oneAnchor (sheared P) ((generalPosition_sheared_iff P).mpr hGP) p).Represents
      (fun w => CanonicalPolygon P w ∧ w.head? = some p) := by
  intro w
  let Q := sheared P
  let hQ := (generalPosition_sheared_iff P).mpr hGP
  exact (prefixed_iff_graph (branch Q hQ) id (fun _ => inferInstance) _ (branch_rank Q hQ)
    Function.injective_id p w).trans (and_congr (allAnchors_canonical P hGP w) Iff.rfl)

theorem oneAnchor_unambiguous (P : Input n) (hGP : GeneralPosition P) (p : Fin n) : (oneAnchor P hGP p).Unambiguous :=
  prefixed_unambiguous _ _ _ _ (relabel_unambiguous _
    (Subtype.val_injective.comp (CutDAGAdapter.terrainIndex P p hGP).toEquiv.injective) (expanded_unambiguous _))

theorem oneAnchor_size (P : Input n) (hGP : GeneralPosition P) (p : Fin n) :
    let V := Vertex (fun _ : Fin 1 => Expanded (terrainCount P p))
    Fintype.card V + (Finset.univ.filter (fun e : V × V => (oneAnchor P hGP p).arc e.1 e.2)).card ≤
      4 + (2 + 2 * n + 7 * n ^ 2) := by
  apply (prefixed_size _ _ _ _).trans
  apply Nat.add_le_add_left
  have h := expanded_size (orderedTerrain P p hGP)
  have hLe := terrainCount_le P p
  exact h.trans (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hLe) 2)
    (Nat.mul_le_mul_left 7 (Nat.pow_le_pow_left hLe 2)))

end ConvexLean.OrdinaryDAG
