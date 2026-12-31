import ConvexLean.AreaFaceTraversal
import ConvexLean.AreaUpperSupportFace

/-! From a known optimal site, visit exactly the other hull vertices tied
at a query using the certified incidence rows. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)
open scoped Classical

def collectTiedLifts {n : Nat} (lift : Fin n → Lift) (neighbors : Fin n → List (Fin n))
    (q : Point) (stamp : Nat) (marks : Array Nat) (start : Fin n) : Counted (FaceTraversal n) :=
  let best := value q (lift start)
  let found := collectTiedFace stamp (fun i => decide (value q (lift i) = best)) neighbors marks start
  ⟨found.out, found.steps + 12⟩

theorem collectTiedLifts_verified {n : Nat} (lift : Fin n → Lift) (hLift : Function.Injective lift)
    (hExtreme : Set.range lift ⊆ (convexHull ℝ (Set.range lift)).extremePoints ℝ)
    (neighbors : Fin n → List (Fin n))
    (hRows : ∀ a b, a ≠ b → UpperHullEdge (Set.range lift) (lift a) (lift b) → b ∈ neighbors a)
    (q : Point) (stamp : Nat) (marks : Array Nat) (start : Fin n)
    (hSize : marks.size = n) (hFresh : ∀ v : Fin n, marks.getD v.val 0 < stamp)
    (hBest : ∀ i, value q (lift i) ≤ value q (lift start)) :
    let result := collectTiedLifts lift neighbors q stamp marks start
    result.out.covered.Nodup ∧ (∀ v, v ∈ result.out.covered ↔ value q (lift v) = value q (lift start)) ∧
      result.steps ≤ 24 * faceRowWork neighbors result.out.covered + 24 * result.out.covered.length + 28 ∧
      result.out.marks.size = n ∧ ∀ v : Fin n, result.out.marks.getD v.val 0 < stamp + 1 := by
  let sites := Set.range lift
  let eligible (v : Fin n) := decide (value q (lift v) = value q (lift start))
  let face := {z ∈ sites | value q z = value q (lift start)}
  let step (a b : Fin n) := b ∈ neighbors a ∧ eligible b = true
  let geomStep (a b : Lift) := a ∈ face ∧ b ∈ face ∧ UpperHullEdge sites a b
  have hSupport : ∀ w ∈ sites, value q w ≤ value q (lift start) := by
    rintro w ⟨i, rfl⟩
    exact hBest i
  have hEligible (v : Fin n) : eligible v = true ↔ lift v ∈ face := by
    simp only [eligible, decide_eq_true_eq, face, Set.mem_sep_iff]
    exact ⟨fun h => ⟨⟨v, rfl⟩, h⟩, And.right⟩
  have hStart : eligible start = true := by simp [eligible]
  have hIndexPath (z : Lift) (h : Relation.ReflTransGen geomStep (lift start) z) :
      ∀ v, lift v = z → Relation.ReflTransGen step start v := by
    induction h with
    | refl =>
      intro v hv
      have he := hLift hv
      exact he.symm ▸ Relation.ReflTransGen.refl
    | @tail w z hPath hEdge ih =>
      intro v hv
      obtain ⟨i, hi⟩ := hEdge.1.1
      have hPrev := ih i hi
      by_cases hSame : i = v
      · simpa only [hSame] using hPrev
      have hEdge' : UpperHullEdge sites (lift i) (lift v) := by rw [hi, hv]; exact hEdge.2.2
      have hvEligible : eligible v = true := (hEligible v).mpr (hv.symm ▸ hEdge.2.1)
      exact hPrev.tail (show step i v from ⟨hRows i v hSame hEdge', hvEligible⟩)
  have hConnected (v : Fin n) (hv : eligible v = true) : Relation.ReflTransGen step start v := by
    apply hIndexPath (lift v) _ v rfl
    exact upperSupportFace_graph_connected (Set.finite_range lift) hExtreme q (lift start) hSupport
      ((hEligible start).mp hStart) ((hEligible v).mp hv)
  have h := collectTiedFace_verified stamp eligible neighbors marks start hSize hFresh hStart hConnected
  let found := collectTiedFace stamp eligible neighbors marks start
  change found.out.covered.Nodup ∧ (∀ v, v ∈ found.out.covered ↔ eligible v = true) ∧
    found.steps ≤ 24 * faceRowWork neighbors found.out.covered + 24 * found.out.covered.length + 16 ∧
    found.out.marks.size = n ∧ ∀ v : Fin n, found.out.marks.getD v.val 0 < stamp + 1 at h
  change found.out.covered.Nodup ∧ (∀ v, v ∈ found.out.covered ↔ value q (lift v) = value q (lift start)) ∧
    found.steps + 12 ≤ 24 * faceRowWork neighbors found.out.covered + 24 * found.out.covered.length + 28 ∧
    found.out.marks.size = n ∧ ∀ v : Fin n, found.out.marks.getD v.val 0 < stamp + 1
  exact ⟨h.1, by simpa [eligible] using h.2.1, by have := h.2.2.1; omega, h.2.2.2⟩

end ConvexLean.AreaEnvelope
