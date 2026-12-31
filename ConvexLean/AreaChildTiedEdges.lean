import ConvexLean.AreaChildEdgeBudget
import ConvexLean.AreaUpperSupportFace

/-! Tied sites of one child with at least two contacts are covered by
the upper edges of that child's tied face. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped Classical

def childUpperEdges {n : Nat} (lift : Fin n → Lift) (block : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (block ×ˢ block).filter fun e => e.1 < e.2 ∧ UpperHullEdge (lift '' (block : Set (Fin n))) (lift e.1) (lift e.2)

def childTiedEdges {n : Nat} (lift : Fin n → Lift) (block face : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (childUpperEdges lift block).filter fun e => e.1 ∈ face ∧ e.2 ∈ face

theorem childUpperEdges_bound {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun i => (lift i).1.1)
    (block : Finset (Fin n)) : (childUpperEdges lift block).card ≤ 3 * block.card := by
  apply upperChildEdge_card_le lift hX.injective block
  · exact fun e he => Finset.mem_product.mp (Finset.mem_filter.mp he).1
  · exact fun e he => hX (Finset.mem_filter.mp he).2.1
  · exact fun e he => (Finset.mem_filter.mp he).2.2

set_option maxHeartbeats 450000 in
theorem childTiedEdges_cover {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun i => (lift i).1.1)
    (block face : Finset (Fin n)) (hExtreme : lift '' (block : Set (Fin n)) ⊆
      (convexHull ℝ (lift '' (block : Set (Fin n)))).extremePoints ℝ)
    (q : Point) (top : Lift) (hSupport : ∀ i ∈ block, value q (lift i) ≤ value q top)
    (hFace : ∀ i, i ∈ face ↔ i ∈ block ∧ value q (lift i) = value q top) (hSize : 2 ≤ face.card) :
    face ⊆ (childTiedEdges lift block face).image Prod.fst ∪ (childTiedEdges lift block face).image Prod.snd := by
  intro i hi
  let S := lift '' (block : Set (Fin n))
  have hLift : Function.Injective lift := fun _ _ he => hX.injective (congrArg (fun w : Lift => w.1.1) he)
  have hThere : ∃ j ∈ face, j ≠ i := by
    by_contra! hSame
    have hCard := Finset.card_le_card (show face ⊆ {i} from fun k hk => Finset.mem_singleton.mpr (hSame k hk))
    simp only [Finset.card_singleton] at hCard
    omega
  obtain ⟨j, hj, hDiff⟩ := hThere
  let relation (a b : Lift) := (a ∈ S ∧ value q a = value q top) ∧
    (b ∈ S ∧ value q b = value q top) ∧ UpperHullEdge S a b
  have hBound (w : Lift) (hw : w ∈ S) : value q w ≤ value q top := by
    obtain ⟨k, hk, rfl⟩ := hw
    exact hSupport k hk
  have hPath : Relation.ReflTransGen relation (lift j) (lift i) :=
    upperSupportFace_graph_connected ((Finset.finite_toSet _).image _) hExtreme q top hBound
      ⟨⟨j, ((hFace j).mp hj).1, rfl⟩, ((hFace j).mp hj).2⟩ ⟨⟨i, ((hFace i).mp hi).1, rfl⟩, ((hFace i).mp hi).2⟩
  have hIncidentOfPath (endpoint : Lift) (path : Relation.ReflTransGen relation (lift j) endpoint) :
      endpoint ≠ lift j → ∃ w ∈ S, w ≠ endpoint ∧ value q w = value q top ∧ UpperHullEdge S w endpoint := by
    induction path with
    | refl => exact fun h => (h rfl).elim
    | @tail a b prior hAB ih =>
      intro hNe
      by_cases he : a = b
      · subst b
        exact ih hNe
      · exact ⟨a, hAB.1.1, he, hAB.1.2, hAB.2.2⟩
  obtain ⟨w, ⟨k, hkBlock, rfl⟩, hNe, hEq, hEdge⟩ := hIncidentOfPath (lift i) hPath (fun he => hDiff (hLift he.symm))
  have hk := (hFace k).mpr ⟨hkBlock, hEq⟩
  have hiBlock := ((hFace i).mp hi).1
  have hNeRank : k ≠ i := fun h => hNe (congrArg lift h)
  rcases lt_or_gt_of_ne hNeRank with hSmall | hLarge
  · apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨(k, i), Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hkBlock, hiBlock⟩, hSmall, hEdge⟩, hk, hi⟩, rfl⟩
  · have hRev : UpperHullEdge S (lift i) (lift k) := by
      obtain ⟨q', hQ⟩ := hEdge
      have hTie := (hQ (lift i) ⟨i, hiBlock, rfl⟩).2.mpr (Or.inr rfl)
      exact ⟨q', fun w hw => by rw [hTie]; exact ⟨(hQ w hw).1, (hQ w hw).2.trans (or_comm ..)⟩⟩
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨(i, k), Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hiBlock, hkBlock⟩, hLarge, hRev⟩, hi, hk⟩, rfl⟩

end ConvexLean.AreaEnvelope
