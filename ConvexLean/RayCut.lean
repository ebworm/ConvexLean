import ConvexLean.RaySearch
import ConvexLean.CutArrays
import ConvexLean.ProjectionTerrain

/-! Connections between geometric cut rays and the extremal-neighbor arrays. -/
noncomputable section
namespace ConvexLean.RaySearch

open OrderDual

variable {V : Type*} [LinearOrder V]

def Terrain.visibilityGraph (T : Terrain V) : OrderedGraph V where
  edge := T.Visible
  edge_lt := fun h => h.1

theorem firstAcross_eq_firstVisible (T : Terrain V) (cut : OrderedGraph.Cut V) {p v : V}
    (h : FirstIn cut.right (T.Visible p) v) :
    T.visibilityGraph.firstAcross cut p = (v : WithTop V) := by
  apply le_antisymm (T.visibilityGraph.firstAcross_le h.1 h.2.1)
  unfold OrderedGraph.firstAcross
  apply Finset.le_min
  intro w hw
  obtain ⟨hMember, hVisible⟩ := T.visibilityGraph.mem_rightNeighbors.mp hw
  exact WithTop.coe_le_coe.mpr (h.2.2 w hMember hVisible)

theorem firstAcross_eq_firstHit (T : Terrain V) (cut : OrderedGraph.Cut V) {p r v : V}
    (hCut : Cut p cut.left cut.right) (hMax : LeftMaximum T p cut.left r)
    (hHit : FirstIn cut.right (fun z => (through (T.pt p) (T.pt r)).Hits (T.pt z)) v) :
    T.visibilityGraph.firstAcross cut p = (v : WithTop V) :=
  firstAcross_eq_firstVisible T cut (first_ray_hit_first_visible T hCut hMax hHit)

theorem firstAcross_eq_firstReal (T : Terrain V) (cut : OrderedGraph.Cut V) {p v : V}
    (hCut : Cut p cut.left cut.right) (hNoLeft : ∀ z ∈ cut.left, ¬ p < z)
    (hMin : FirstIn cut.right (fun _ => True) v) :
    T.visibilityGraph.firstAcross cut p = (v : WithTop V) :=
  firstAcross_eq_firstVisible T cut ((first_visible_no_left T hCut hNoLeft).mpr hMin)

theorem firstAcross_eq_top_of_inactive (T : Terrain V) (cut : OrderedGraph.Cut V) {p : V}
    (h : ¬ ∃ z ∈ cut.right, T.Visible p z) : T.visibilityGraph.firstAcross cut p = ⊤ := by
  have hEmpty : T.visibilityGraph.rightNeighbors cut p = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hR, hV⟩ := T.visibilityGraph.mem_rightNeighbors.mp hz
    exact h ⟨z, hR, hV⟩
  simp [OrderedGraph.firstAcross, hEmpty]

/-- Reverse the order and negate horizontal coordinates to reuse rightward
    queries for leftward visibility. -/
def Terrain.reverse (T : Terrain V) : Terrain (OrderDual V) where
  pt i := (-(T.pt (ofDual i)).1, (T.pt (ofDual i)).2)
  x_strict := fun _ _ h => neg_lt_neg (T.x_strict h)

private theorem reversed_height {a b : Point} (hab : a.1 ≠ b.1) (x : ℝ) :
    height (-b.1, b.2) (-a.1, a.2) (-x) = height a b x := by
  have hs : slope (-b.1, b.2) (-a.1, a.2) = -slope a b := by
    simp only [slope]
    rw [show -a.1 - -b.1 = b.1 - a.1 by ring]
    rw [show a.2 - b.2 = -(b.2 - a.2) by ring, neg_div]
  have ht := slope_mul_dx (a := a) (b := b) hab.symm
  change b.2 + slope (-b.1, b.2) (-a.1, a.2) * (-x - -b.1) = height a b x
  rw [hs]
  unfold height
  linear_combination -ht

theorem Terrain.reverse_visible_iff (T : Terrain V) {a b : V} :
    T.reverse.Visible (toDual b) (toDual a) ↔ T.Visible a b := by
  simp only [Terrain.visible_iff_chord]
  change (a < b ∧ _) ↔ (a < b ∧ _)
  apply and_congr_right
  intro hab
  constructor
  · intro h w haw hwb
    have hW := h (toDual w) hwb haw
    change (T.pt w).2 < height (-(T.pt b).1, (T.pt b).2) (-(T.pt a).1, (T.pt a).2) (-(T.pt w).1) at hW
    simpa only [reversed_height (T.x_strict hab).ne] using hW
  · intro h w hwb haw
    change (T.pt (ofDual w)).2 < height (-(T.pt b).1, (T.pt b).2) (-(T.pt a).1, (T.pt a).2)
      (-(T.pt (ofDual w)).1)
    rw [reversed_height (T.x_strict hab).ne]
    exact h (ofDual w) haw hwb

end ConvexLean.RaySearch

namespace ConvexLean.Projection

variable {n : ℕ}

def projectedTerrain (P : Input n) (p : Fin n) (hGP : GeneralPosition P) :
    @RaySearch.Terrain (RightVertex P p) (terrainOrder P p hGP) :=
  @RaySearch.Terrain.mk _ (terrainOrder P p hGP) (terrainPoint P p) (fun {_ _} h => h)

theorem projectedTerrain_visible_iff (P : Input n) (p : Fin n) (hGP : GeneralPosition P)
    (a b : RightVertex P p) :
    @RaySearch.Terrain.Visible _ (terrainOrder P p hGP) (projectedTerrain P p hGP) a b ↔
      Visible P p a b :=
  @RaySearch.Terrain.visible_iff_chord _ (terrainOrder P p hGP) (projectedTerrain P p hGP) a b

end ConvexLean.Projection
