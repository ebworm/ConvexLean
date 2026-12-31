import ConvexLean.EmptySparseMeasured
import ConvexLean.OrdinaryUnion

/-! Keep the compact measured anchor graphs in parallel to represent all empty polygons. -/
namespace ConvexLean.EmptySparseMeasured

open EmptyDagSolve Projection PathRepresentation AnchorUnion
open scoped Classical BigOperators

variable {n : ℕ} {P : Input n} {p : Fin n}

private theorem anchor_endpoints_ne (A : AnchorDAG P p) : A.source ≠ A.target := by
  intro he
  have hPath : Walk A.dag.Arc A.source A.target [] := by rw [← he]; exact .nil _
  have h := (A.language ([A.source].filterMap A.emit)).mp ⟨[], hPath, rfl⟩
  cases hEmit : A.emit A.source <;> simp [hEmit] at h

private def asGraph (A : AnchorDAG P p) (hs : A.emit A.source = none) (ht : A.emit A.target = none) :
    LabeledDAG (Fin A.size) (RightVertex P p) where
  arc := A.dag.Arc
  rank := Fin.val
  advances h := A.dag.advances h
  label := A.emit
  source := A.source
  sink := A.target
  source_ne_sink := anchor_endpoints_ne A
  source_empty := hs
  sink_empty := ht

private theorem asGraph_spells (A : AnchorDAG P p) (hs : A.emit A.source = none) (ht : A.emit A.target = none)
    (qs : List (RightVertex P p)) : (asGraph A hs ht).Spells qs ↔ 2 ≤ qs.length ∧ TerrainClique qs := by
  simpa only [List.filterMap_cons, hs, asGraph, LabeledDAG.Spells, LabeledDAG.Path, LabeledDAG.read] using A.language qs

private theorem asGraph_unambiguous (A : AnchorDAG P p) (hs : A.emit A.source = none) (ht : A.emit A.target = none)
    (hA : A.Unambiguous) : (asGraph A hs ht).Unambiguous := by
  intro xs ys hx hy he
  apply hA xs ys hx hy
  simpa only [AnchorDAG.read, List.filterMap_cons, hs, asGraph, LabeledDAG.read] using he

noncomputable abbrev anchorSize (P : Input n) (hGP : GeneralPosition P) (p : Fin n) := (prepare P p hGP).out.size

noncomputable def branch (P : Input n) (hGP : GeneralPosition P) (p : Fin n) :
    LabeledDAG (Fin (anchorSize P hGP p)) (Fin n) :=
  OrdinaryDAG.relabel (asGraph (prepare P p hGP).out (prepare_emit_source P p hGP) (prepare_emit_target P p hGP)) Subtype.val

theorem branch_represents (P : Input n) (hGP : GeneralPosition P) (p : Fin n) (word : List (Fin n)) :
    (branch P hGP p).Spells word ↔ 2 ≤ word.length ∧ (∀ v ∈ word, (P.pt p).1 < (P.pt v).1) ∧
      CCW P (p :: word) ∧ InEmptyConvexPosition P (p :: word).toFinset := by
  rw [branch, OrdinaryDAG.relabel_spells]
  simp only [asGraph_spells]
  constructor
  · rintro ⟨qs, rfl, hLen, hClique⟩
    have hGood := (emptyAnchoredPolygon_iff_clique hGP (clique_angular hClique) hLen).mpr hClique
    refine ⟨by simpa only [List.length_map] using hLen, ?_, hGood.1, hGood.2⟩
    intro v hv
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
    exact u.property
  · rintro ⟨hLen, hFirst, hTurn, hEmpty⟩
    obtain ⟨qs, rfl⟩ := OrdinaryDAG.rightward_preimage P p word hFirst
    have hLen' : 2 ≤ qs.length := by simpa only [List.length_map] using hLen
    exact ⟨qs, rfl, hLen', (emptyAnchoredPolygon_iff_clique hGP (angular_of_anchored_ccw hTurn) hLen').mp
      ⟨hTurn, hEmpty⟩⟩

theorem branch_unambiguous (P : Input n) (hGP : GeneralPosition P) (p : Fin n) : (branch P hGP p).Unambiguous :=
  OrdinaryDAG.relabel_unambiguous _ Subtype.val_injective (asGraph_unambiguous _ _ _ (prepare_unambiguous P p hGP))

def anchorBudget (n : ℕ) := 1122010 * ((n + 1) * (n.log2 + 2))

private theorem branch_rank (P : Input n) (hGP : GeneralPosition P) (p : Fin n) (u : Fin (anchorSize P hGP p)) :
    (branch P hGP p).rank u < anchorBudget n :=
  u.isLt.trans_le (prepare_bounds P p hGP).2.1

noncomputable def allAnchors (P : Input n) (hGP : GeneralPosition P) :
    LabeledDAG (Vertex (fun p => Fin (anchorSize P hGP p))) (Fin n) :=
  graph (branch P hGP) id (fun _ => inferInstance) (anchorBudget n) (branch_rank P hGP)

def CanonicalEmpty (P : Input n) (word : List (Fin n)) : Prop :=
  OrdinaryDAG.CanonicalPolygon P word ∧ IsEmptyHull P word.toFinset

theorem allAnchors_canonical (P : Input n) (hGP : GeneralPosition P) :
    (allAnchors (sheared P) ((generalPosition_sheared_iff P).mpr hGP)).Represents (CanonicalEmpty P) := by
  intro word
  unfold allAnchors CanonicalEmpty
  rw [AnchorUnion.spells]
  simp only [branch_represents]
  constructor
  · rintro ⟨p, vs, rfl, hLen, hFirst, hTurn, hEmpty⟩
    have h := (emptyPosition_sheared_iff P _).mp hEmpty
    exact ⟨⟨p, vs, rfl, hLen, fun v hv => (OrdinaryDAG.before_iff_sheared_x P p v).mpr (hFirst v hv),
      (ccw_sheared_iff P _).mp hTurn, h.1⟩, h.2⟩
  · rintro ⟨⟨p, vs, rfl, hLen, hFirst, hTurn, hPos⟩, hEmpty⟩
    exact ⟨p, vs, rfl, hLen, fun v hv => (OrdinaryDAG.before_iff_sheared_x P p v).mp (hFirst v hv),
      (ccw_sheared_iff P _).mpr hTurn, (emptyPosition_sheared_iff P _).mpr ⟨hPos, hEmpty⟩⟩

theorem allAnchors_unambiguous (P : Input n) (hGP : GeneralPosition P) : (allAnchors P hGP).Unambiguous :=
  AnchorUnion.unambiguous _ _ _ _ _ Function.injective_id (branch_unambiguous P hGP)

theorem indexed_arc_count {m : ℕ} (D : DagDP.Indexed m) :
    (Finset.univ.filter (fun e : Fin m × Fin m => D.Arc e.1 e.2)).card ≤ D.arcCount := by
  classical
  let arcs := (List.finRange m).flatMap fun u => (D.successors u).map fun v => (u, v)
  have hArc : (Finset.univ.filter (fun e : Fin m × Fin m => D.Arc e.1 e.2)) ⊆ arcs.toFinset := by
    rintro ⟨u, v⟩ h
    rw [List.mem_toFinset, List.mem_flatMap]
    exact ⟨u, List.mem_finRange u, List.mem_map.mpr ⟨v, (Finset.mem_filter.mp h).2, rfl⟩⟩
  exact (Finset.card_le_card hArc).trans (by
    simpa [arcs, DagDP.Indexed.arcCount, List.flatMap_def, List.length_flatten, List.map_map, Function.comp_def] using
      List.toFinset_card_le arcs)

theorem allAnchors_size (P : Input n) (hGP : GeneralPosition P) :
    let V := Vertex (fun p => Fin (anchorSize P hGP p))
    Fintype.card V + (Finset.univ.filter (fun e : V × V => (allAnchors P hGP).arc e.1 e.2)).card ≤
      2 + 2 * n + n * (151122010 * ((n + 1) * (n.log2 + 2))) := by
  let nodes (p : Fin n) := anchorSize P hGP p
  let arcs (p : Fin n) := (Finset.univ.filter (fun e : Fin (nodes p) × Fin (nodes p) => (branch P hGP p).arc e.1 e.2)).card
  have hEach (p : Fin n) : nodes p + arcs p ≤ 151122010 * ((n + 1) * (n.log2 + 2)) := by
    obtain ⟨_, hn, he⟩ := prepare_bounds P p hGP
    have ha := indexed_arc_count (prepare P p hGP).out.dag
    change arcs p ≤ _ at ha
    change nodes p ≤ _ at hn
    omega
  have hArcs := AnchorUnion.arc_count (branch P hGP)
  change _ ≤ 2 * n + ∑ p : Fin n, arcs p at hArcs
  have hNodes : Fintype.card (Vertex (fun p => Fin (nodes p))) = 2 + ∑ p : Fin n, nodes p := by
    simp [Vertex, Fintype.card_sigma]
  change Fintype.card (Vertex (fun p => Fin (nodes p))) +
    (Finset.univ.filter (fun e : Vertex (fun p => Fin (nodes p)) × Vertex (fun p => Fin (nodes p)) =>
      Arc (branch P hGP) e.1 e.2)).card ≤ _
  rw [hNodes]
  apply (Nat.add_le_add_left hArcs _).trans
  calc
    _ = 2 + 2 * n + ∑ p : Fin n, (nodes p + arcs p) := by rw [Finset.sum_add_distrib]; omega
    _ ≤ _ := by
      apply Nat.add_le_add_left
      simpa using (Finset.sum_le_sum (s := Finset.univ) (fun p _ => hEach p))

noncomputable def allHexagons (P : Input n) (hGP : GeneralPosition P) := (allAnchors P hGP).exactLength 6

theorem allHexagons_canonical (P : Input n) (hGP : GeneralPosition P) :
    (allHexagons (sheared P) ((generalPosition_sheared_iff P).mpr hGP)).Represents
      (fun w => CanonicalEmpty P w ∧ w.length = 6) := by
  intro w
  rw [allHexagons, LabeledDAG.exactLength_spells]
  exact and_congr (allAnchors_canonical P hGP w) Iff.rfl

theorem allHexagons_unambiguous (P : Input n) (hGP : GeneralPosition P) : (allHexagons P hGP).Unambiguous :=
  (allAnchors P hGP).exactLength_unambiguous (allAnchors_unambiguous P hGP)

theorem allHexagons_size (P : Input n) (hGP : GeneralPosition P) :
    let V := Vertex (fun p => Fin (anchorSize P hGP p)) × Fin 7
    Fintype.card V + (Finset.univ.filter (fun e : V × V => (allHexagons P hGP).arc e.1 e.2)).card ≤
      7 * (2 + 2 * n + n * (151122010 * ((n + 1) * (n.log2 + 2)))) := by
  exact ((allAnchors P hGP).exactLength_size 6).trans (Nat.mul_le_mul_left _ (allAnchors_size P hGP))

noncomputable def oneAnchor (P : Input n) (hGP : GeneralPosition P) (p : Fin n) :=
  prefixed (branch P hGP p) p (anchorBudget n) (branch_rank P hGP p)

theorem oneAnchor_canonical (P : Input n) (hGP : GeneralPosition P) (p : Fin n) :
    (oneAnchor (sheared P) ((generalPosition_sheared_iff P).mpr hGP) p).Represents
      (fun w => CanonicalEmpty P w ∧ w.head? = some p) := by
  intro w
  let Q := sheared P
  let hQ := (generalPosition_sheared_iff P).mpr hGP
  exact (prefixed_iff_graph (branch Q hQ) id (fun _ => inferInstance) _ (branch_rank Q hQ)
    Function.injective_id p w).trans (and_congr (allAnchors_canonical P hGP w) Iff.rfl)

theorem oneAnchor_unambiguous (P : Input n) (hGP : GeneralPosition P) (p : Fin n) : (oneAnchor P hGP p).Unambiguous :=
  prefixed_unambiguous _ _ _ _ (branch_unambiguous P hGP p)

theorem oneAnchor_size (P : Input n) (hGP : GeneralPosition P) (p : Fin n) :
    let V := Vertex (fun _ : Fin 1 => Fin (anchorSize P hGP p))
    Fintype.card V + (Finset.univ.filter (fun e : V × V => (oneAnchor P hGP p).arc e.1 e.2)).card ≤
      4 + 151122010 * ((n + 1) * (n.log2 + 2)) := by
  apply (prefixed_size _ _ _ _).trans
  apply Nat.add_le_add_left
  obtain ⟨_, hn, he⟩ := prepare_bounds P p hGP
  have ha := indexed_arc_count (prepare P p hGP).out.dag
  rw [Fintype.card_fin]
  exact (Nat.add_le_add hn (ha.trans he)).trans_eq (by omega)

end ConvexLean.EmptySparseMeasured
