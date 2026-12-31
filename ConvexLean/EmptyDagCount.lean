import ConvexLean.EmptyDagSolve
import ConvexLean.DagLengths

/-! Exact counts for an unambiguous anchored clique representation. -/

namespace ConvexLean.EmptyDagSolve

open Cost (Counted)
open DagDP.Indexed (getLength labelCount)
open Projection (RightVertex TerrainClique)

variable {n : ℕ} {P : Input n} {p : Fin n}

def AnchorDAG.read (A : AnchorDAG P p) (nodes : List (Fin A.size)) : List (RightVertex P p) :=
  (A.source :: nodes).filterMap A.emit

def AnchorDAG.words (A : AnchorDAG P p) : List (List (RightVertex P p)) :=
  (A.dag.paths A.target A.source).map A.read

def AnchorDAG.Unambiguous (A : AnchorDAG P p) : Prop :=
  ∀ xs ys, PathRepresentation.Walk A.dag.Arc A.source A.target xs →
    PathRepresentation.Walk A.dag.Arc A.source A.target ys → A.read xs = A.read ys → xs = ys

theorem AnchorDAG.mem_words (A : AnchorDAG P p) (qs : List (RightVertex P p)) :
    qs ∈ A.words ↔ 2 ≤ qs.length ∧ TerrainClique qs := by
  simp only [AnchorDAG.words, List.mem_map, A.dag.mem_paths]
  exact A.language qs

theorem AnchorDAG.words_nodup (A : AnchorDAG P p) (h : A.Unambiguous) : A.words.Nodup := by
  unfold AnchorDAG.words
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (A.dag.paths_nodup A.target A.source)
  intro xs ys hx hy hNe he
  exact hNe (h xs ys ((A.dag.mem_paths _ _ _).mp hx) ((A.dag.mem_paths _ _ _).mp hy) he)

private theorem labelCount_filterMap {a b : Type*} (f : a → Option b) (xs : List a) :
    (xs.filter (fun v => (f v).isSome)).length = (xs.filterMap f).length := by
  induction xs with
  | nil => rfl
  | cons v vs ih => cases h : f v <;> simp [h, ih]

def countAt (A : AnchorDAG P p) : Counted ℕ :=
  let result := A.dag.runLengthsCounted (fun _ => false) A.target 0
  ⟨getLength result.out A.source 0, result.steps + 3⟩

theorem countAt_spec (A : AnchorDAG P p) :
    (countAt A).out = A.words.length ∧ (countAt A).steps = 16 * A.size + 8 * A.dag.arcCount + 3 := by
  have h := A.dag.runLengthsCounted_verified (fun _ => false) A.target 0
  constructor
  · change getLength (A.dag.runLengthsCounted (fun _ => false) A.target 0).out A.source 0 = _
    rw [h.1]
    simp [AnchorDAG.words, labelCount]
  · change (A.dag.runLengthsCounted (fun _ => false) A.target 0).steps + 3 = _
    rw [h.2]
    simp [DagDP.Indexed.arcCount]

def sizeCountsAt (A : AnchorDAG P p) (cap : ℕ) : Counted (Vector ℕ (cap + 1)) :=
  let result := A.dag.runLengthsCounted (fun v => (A.emit v).isSome) A.target cap
  ⟨Vector.ofFn (fun k => getLength result.out A.source k), result.steps + 5 * (cap + 1) + 3⟩

theorem sizeCountsAt_spec (A : AnchorDAG P p) (cap : ℕ) :
    (∀ k : Fin (cap + 1), (sizeCountsAt A cap).out[k.val]'k.isLt =
      A.words.countP (fun qs => decide (qs.length = k.val))) ∧
    (sizeCountsAt A cap).steps = (cap + 1) * (16 * A.size + 8 * A.dag.arcCount + 5) + 3 := by
  have h := A.dag.runLengthsCounted_verified (fun v => (A.emit v).isSome) A.target cap
  constructor
  · intro k
    simp only [sizeCountsAt, Vector.getElem_ofFn, h.1, AnchorDAG.words, List.countP_map,
      labelCount, labelCount_filterMap]
    rfl
  · change (A.dag.runLengthsCounted (fun v => (A.emit v).isSome) A.target cap).steps + 5 * (cap + 1) + 3 = _
    rw [h.2]
    simp only [DagDP.Indexed.arcCount]
    ring

def countAnchors (prepare : (p : Fin n) → Counted (AnchorDAG P p)) :
    List (Fin n) → Counted ℕ
  | [] => ⟨0, 2⟩
  | p :: ps =>
    let here := prepare p
    let result := countAt here.out
    let tail := countAnchors prepare ps
    ⟨result.out + tail.out, here.steps + result.steps + tail.steps + 3⟩

theorem countAnchors_spec (prepare : (p : Fin n) → Counted (AnchorDAG P p))
    (ps : List (Fin n)) :
    (countAnchors prepare ps).out = (ps.map fun p => (prepare p).out.words.length).sum ∧
    (countAnchors prepare ps).steps =
      (ps.map fun p => (prepare p).steps + 16 * (prepare p).out.size +
        8 * (prepare p).out.dag.arcCount + 6).sum + 2 := by
  induction ps with
  | nil => simp [countAnchors]
  | cons p ps ih =>
    have h := countAt_spec (prepare p).out
    simp only [countAnchors, List.map_cons, List.sum_cons, ih.1, ih.2, h.1, h.2]
    constructor
    · trivial
    · omega

end ConvexLean.EmptyDagSolve
