import ConvexLean.EmptyDagCount

/-! The signed vertex-weight application on the same anchored graph. -/

namespace ConvexLean.EmptyDagSolve

open Cost (Counted)
open Projection (RightVertex TerrainClique)

variable {n : ℕ} {P : Input n} {p : Fin n}

def totalWeight (vWeight : Fin n → ℝ) (vs : List (Fin n)) : ℝ := (vs.map vWeight).sum

def AnchorDAG.emitWeight (A : AnchorDAG P p) (vWeight : Fin n → ℝ) (u : Fin A.size) : ℝ :=
  ((A.emit u).map fun q => vWeight q.val).getD 0

theorem AnchorDAG.emittedWeight_sum (A : AnchorDAG P p) (vWeight : Fin n → ℝ) (xs : List (Fin A.size)) :
    (xs.map (A.emitWeight vWeight)).sum = totalWeight vWeight (Projection.indices (xs.filterMap A.emit)) := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    cases h : A.emit u <;>
      simp [totalWeight, AnchorDAG.emitWeight, h, List.map_map] at ih ⊢ <;> rw [ih]

noncomputable def weightedAt (A : AnchorDAG P p) (vWeight : Fin n → ℝ) :
    Counted (Option (List (Fin n) × ℝ)) :=
  let best := A.dag.runLongest (A.emitWeight vWeight) A.target A.source
  match best.out with
  | none => ⟨none, best.steps + 4⟩
  | some path =>
    let vertices := p :: Projection.indices (A.read path)
    ⟨some (vertices, totalWeight vWeight vertices), best.steps + 20 * (A.source :: path).length + 16⟩

theorem weightedAt_spec (A : AnchorDAG P p) (vWeight : Fin n → ℝ) (hGP : Projection.GeneralPosition P) :
    match (weightedAt A vWeight).out with
    | none => ¬ ∃ qs : List (RightVertex P p), 2 ≤ qs.length ∧ TerrainClique qs
    | some (vs, score) =>
        vs.Nodup ∧ CCW P vs ∧ InEmptyConvexPosition P vs.toFinset ∧ 3 ≤ vs.length ∧
        score = totalWeight vWeight vs ∧
        ∀ qs : List (RightVertex P p), 2 ≤ qs.length → TerrainClique qs →
          totalWeight vWeight (p :: Projection.indices qs) ≤ score := by
  have h := A.dag.runLongest_correct (A.emitWeight vWeight) A.target A.source
  cases he : (A.dag.runLongest (A.emitWeight vWeight) A.target A.source).out with
  | none =>
    rw [he] at h
    simp only [weightedAt, he]
    rintro ⟨qs, hLen, hC⟩
    obtain ⟨nodes, hPath, -⟩ := (A.language qs).mpr ⟨hLen, hC⟩
    exact h ⟨nodes, hPath⟩
  | some nodes =>
    rw [he] at h
    obtain ⟨hPath, hMax⟩ := h
    let qs := A.read nodes
    obtain ⟨hLen, hC⟩ := (A.language qs).mp ⟨nodes, hPath, rfl⟩
    have hAng := Projection.clique_angular hC
    have ⟨hOrder, hValid⟩ := (Projection.emptyAnchoredPolygon_iff_clique hGP hAng hLen).mpr hC
    simp only [weightedAt, he]
    change (p :: Projection.indices qs).Nodup ∧ CCW P (p :: Projection.indices qs) ∧
      InEmptyConvexPosition P (p :: Projection.indices qs).toFinset ∧
      3 ≤ (p :: Projection.indices qs).length ∧ _ ∧ _
    refine ⟨Projection.anchored_nodup_of_angular hAng, hOrder, hValid,
      by simp only [List.length_cons, List.length_map]; omega, trivial, ?_⟩
    intro other hLong hClique
    obtain ⟨otherPath, ho, hRead⟩ := (A.language other).mpr ⟨hLong, hClique⟩
    have hBound := hMax otherPath ho
    rw [A.emittedWeight_sum, A.emittedWeight_sum, hRead] at hBound
    simpa [totalWeight, AnchorDAG.read, add_comm] using add_le_add_left hBound (vWeight p)

theorem weightedAt_steps (A : AnchorDAG P p) (vWeight : Fin n → ℝ) :
    (weightedAt A vWeight).steps ≤ 42 * A.size + 12 * A.dag.arcCount + 23 := by
  have hc := A.dag.runLongest_steps (A.emitWeight vWeight) A.target A.source
  have ht := A.dag.runLongest_correct (A.emitWeight vWeight) A.target A.source
  cases he : (A.dag.runLongest (A.emitWeight vWeight) A.target A.source).out with
  | none => simp only [weightedAt, he]; omega
  | some nodes =>
    rw [he] at ht
    have hNo := ht.1.nodup_of_rank Fin.val (fun {_ _} h => A.dag.advances h)
    have hLen := (A.source :: nodes).toFinset.card_le_univ
    rw [List.toFinset_card_of_nodup hNo, Fintype.card_fin] at hLen
    simp only [weightedAt, he]
    omega

end ConvexLean.EmptyDagSolve
