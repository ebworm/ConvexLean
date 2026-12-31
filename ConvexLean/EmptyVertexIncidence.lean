import ConvexLean.EmptyPolygonCount
import ConvexLean.DagIncidence

/-! Per-vertex empty-polygon incidences, including the anchor even though
the DAG emits only points to its right. -/

namespace ConvexLean.EmptyDagSolve

open Cost (Counted)
open Projection (GeneralPosition indices clique_angular anchored_nodup_of_angular)

variable {n : Nat} {P : Input n} {p : Fin n}

def AnchorDAG.originalLabel (A : AnchorDAG P p) (u : Fin A.size) : Option (Fin n) :=
  (A.emit u).map Subtype.val

theorem AnchorDAG.labels_original (A : AnchorDAG P p) (nodes : List (Fin A.size)) :
    (nodes.filterMap A.originalLabel) = indices (nodes.filterMap A.emit) := by
  induction nodes with
  | nil => rfl
  | cons u us ih => cases he : A.emit u <;> simp [AnchorDAG.originalLabel, he, ih]

theorem AnchorDAG.emitted_nodup (A : AnchorDAG P p) {xs : List (Fin A.size)}
    (h : PathRepresentation.Walk A.dag.Arc A.source A.target xs) :
    (p :: (A.source :: xs).filterMap A.originalLabel).Nodup := by
  rw [A.labels_original]
  have hc := ((A.language (A.read xs)).mp ⟨xs, h, rfl⟩).2
  exact anchored_nodup_of_angular (clique_angular hc)

def incidenceAt (A : AnchorDAG P p) : Counted (Vector Nat n) :=
  let counts := A.dag.runIncidences A.originalLabel A.source A.target
  ⟨counts.out.1.set p.val counts.out.2 p.isLt, counts.steps + 8⟩

theorem incidenceAt_correct (A : AnchorDAG P p) (q : Fin n) :
    (incidenceAt A).out.get q =
      A.words.countP (fun qs => decide (q ∈ p :: indices qs)) := by
  by_cases hqp : q = p
  · subst q
    change ((A.dag.runIncidences A.originalLabel A.source A.target).out.1.set p.val
      (A.dag.runIncidences A.originalLabel A.source A.target).out.2 p.isLt)[p.val]'p.isLt = _
    rw [Vector.getElem_set_self, DagDP.Indexed.runIncidences_total]
    simp [AnchorDAG.words]
  · change ((A.dag.runIncidences A.originalLabel A.source A.target).out.1.set p.val
      (A.dag.runIncidences A.originalLabel A.source A.target).out.2 p.isLt)[q.val]'q.isLt = _
    rw [Vector.getElem_set_ne p.isLt q.isLt (fun he => hqp (Fin.ext he.symm))]
    change (A.dag.runIncidences A.originalLabel A.source A.target).out.1.get q = _
    rw [DagDP.Indexed.runIncidences_correct _ _ _ _ (fun xs h => (List.nodup_cons.mp (A.emitted_nodup h)).2)]
    simp [AnchorDAG.words, AnchorDAG.read, List.countP_map, Function.comp_def, A.labels_original, hqp]

theorem incidenceAt_steps (A : AnchorDAG P p) :
    (incidenceAt A).steps ≤ 32 * A.dag.arcCount + 68 * A.size + 4 * n + 36 := by
  have h := A.dag.runIncidences_steps A.originalLabel A.source A.target
  change (A.dag.runIncidences A.originalLabel A.source A.target).steps + 8 ≤ _
  omega

def incidenceAnchors (prepare : (p : Fin n) → Counted (AnchorDAG P p)) :
    List (Fin n) → Counted (Vector Nat n)
  | [] => ⟨Vector.replicate n 0, 4 * n + 4⟩
  | p :: ps =>
    let source := prepare p
    let here := incidenceAt source.out
    let rest := incidenceAnchors prepare ps
    ⟨Vector.ofFn (fun q => here.out.get q + rest.out.get q),
      source.steps + here.steps + rest.steps + 8 * n + 8⟩

theorem incidenceAnchors_correct (prepare : (p : Fin n) → Counted (AnchorDAG P p))
    (ps : List (Fin n)) (q : Fin n) :
    (incidenceAnchors prepare ps).out.get q =
      (ps.map fun p => (prepare p).out.words.countP (fun qs => decide (q ∈ p :: indices qs))).sum := by
  induction ps with
  | nil => simp [incidenceAnchors, Vector.get]
  | cons p ps ih =>
    have hGet (f : Fin n → Nat) : (Vector.ofFn f).get q = f q := by
      change (Vector.ofFn f)[q.val]'q.isLt = f q
      rw [Vector.getElem_ofFn]
    simp only [incidenceAnchors, hGet, incidenceAt_correct, ih, List.map_cons, List.sum_cons]

theorem incidenceAnchors_steps (prepare : (p : Fin n) → Counted (AnchorDAG P p)) (ps : List (Fin n)) :
    (incidenceAnchors prepare ps).steps ≤
      (ps.map fun p => (prepare p).steps + 32 * (prepare p).out.dag.arcCount +
        68 * (prepare p).out.size + 12 * n + 44).sum + 4 * n + 4 := by
  induction ps with
  | nil => simp [incidenceAnchors]
  | cons p ps ih =>
    have hHere := incidenceAt_steps (prepare p).out
    simp only [incidenceAnchors, List.map_cons, List.sum_cons]
    omega

noncomputable def incidencePolygons (P : Input n) (prepare : (p : Fin n) → Counted (AnchorDAG (sheared P) p)) :
    Counted (Vector Nat n) :=
  incidenceAnchors prepare (List.finRange n)

theorem incidencePolygons_correct (P : Input n) (hGP : GeneralPosition P)
    (prepare : (p : Fin n) → Counted (AnchorDAG (sheared P) p))
    (hU : ∀ p, (prepare p).out.Unambiguous) (q : Fin n) :
    (incidencePolygons P prepare).out.get q = ((actualPolygons P).filter fun s => q ∈ s).card := by
  classical
  let make := fun p => (prepare p).out
  let polygons := polygonSets make
  have hGP' := (generalPosition_sheared_iff P).mpr hGP
  have hDistinct : polygons.Nodup := polygonSets_nodup make hGP' hU
  have hAll : polygons.toFinset = actualPolygons P := by
    rw [polygonSets_toFinset make (sheared_x_injective P) hGP', actualPolygons_sheared]
  have hFilter : ((actualPolygons P).filter fun s => q ∈ s) =
      (polygons.filter fun s => decide (q ∈ s)).toFinset := by
    ext s
    rw [← hAll]
    simp [and_comm]
  have hCount : (incidencePolygons P prepare).out.get q = polygons.countP (fun s => decide (q ∈ s)) := by
    simp [incidencePolygons, incidenceAnchors_correct, polygons, polygonSets, make,
      AnchorDAG.vertexSets, List.countP_flatMap, List.countP_map, Function.comp_def, List.mem_toFinset]
  rw [hCount, hFilter, List.countP_eq_length_filter,
    List.toFinset_card_of_nodup (hDistinct.filter _)]

end ConvexLean.EmptyDagSolve
