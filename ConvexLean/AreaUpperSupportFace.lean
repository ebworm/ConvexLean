import ConvexLean.AreaBridgeFaceConnected
import ConvexLean.AreaBridgeExpose

/-! Upper edges alone connect a face exposed by an area query. A merge of
upper optimizer diagrams can therefore collect all of its tied contacts
using only the upper incidence rows. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

theorem upperSupportFace_graph_connected {S : Set Lift} (hFinite : S.Finite)
    (hExtreme : S ⊆ (convexHull ℝ S).extremePoints ℝ) (q : Point) (u : Lift)
    (hBest : ∀ w ∈ S, value q w ≤ value q u) {a b : Lift}
    (ha : a ∈ S ∧ value q a = value q u) (hb : b ∈ S ∧ value q b = value q u) :
    let face := {w ∈ S | value q w = value q u}
    Relation.ReflTransGen (fun x y => x ∈ face ∧ y ∈ face ∧ UpperHullEdge S x y) a b := by
  let supportFace := S ∩ {w | objective q (w - u) = 0}
  have hMem (w : Lift) : w ∈ supportFace ↔ w ∈ S ∧ value q w = value q u := by
    simp only [supportFace, Set.mem_inter_iff, Set.mem_ofPred_eq, map_sub, objective_apply, sub_eq_zero]
  have hSupport (w : Lift) (hw : w ∈ S) : objective q (w - u) ≤ 0 := by
    simp only [map_sub, objective_apply, sub_nonpos]
    exact hBest w hw
  have hPath := supportFace_graph_connected hFinite hExtreme (objective q) u hSupport
    ((hMem a).mpr ha) ((hMem b).mpr hb)
  change Relation.ReflTransGen (fun x y => (x ∈ S ∧ value q x = value q u) ∧
    (y ∈ S ∧ value q y = value q u) ∧ UpperHullEdge S x y) a b
  refine Relation.ReflTransGen.mono (fun x y h => ?_) a b hPath
  obtain ⟨hx, hy, hEdge⟩ := h
  have hx' := (hMem x).mp hx
  have hy' := (hMem y).mp hy
  refine ⟨hx', hy', upperHullEdge_of_supported_exposedIncident q (hy'.2.trans hx'.2.symm) ?_ hEdge⟩
  exact fun w hw => (hBest w hw).trans_eq hx'.2.symm

end ConvexLean.AreaEnvelope
