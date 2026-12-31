import ConvexLean.ProjectionPolygon
import ConvexLean.OrderedGraph

/-! Projected terrain visibility is the ordered capped graph used in Section 3. -/
noncomputable section
namespace ConvexLean.Projection

variable {n : ℕ} {P : Input n} {p : Fin n}

private theorem turn_of_below {a b c : Point} (hac : a.1 < c.1) (h : b.2 < height a c b.1) :
    0 < orient a b c := by
  rw [orient_swap_last]
  apply neg_pos.mpr
  rw [orient_eq_height hac.ne']
  exact mul_neg_of_pos_of_neg (sub_pos.mpr hac) (sub_neg.mpr h)

/-- Visibility of a chord relative to a specified collection of terrain vertices. -/
def ChordVisible {V : Type*} (point : V → Point) (a b : V) : Prop :=
  (point a).1 < (point b).1 ∧ ∀ z, (point a).1 < (point z).1 → (point z).1 < (point b).1 →
    (point z).2 < height (point a) (point b) (point z).1

theorem chordVisible_x {V : Type*} {point : V → Point} {a b c d : V}
    (hAB : (point a).1 < (point b).1)
    (hBC : (point b).1 < (point c).1)
    (hCD : (point c).1 < (point d).1)
    (hAC : ChordVisible point a c) (hBD : ChordVisible point b d) : ChordVisible point a d := by
  let A := point a
  let B := point b
  let C := point c
  let D := point d
  change A.1 < B.1 at hAB
  change B.1 < C.1 at hBC
  change C.1 < D.1 at hCD
  have hAD := hAB.trans (hBC.trans hCD)
  have hAC' := hAB.trans hBC
  have hBD' := hBC.trans hCD
  have h₁ := (orient_pos_iff_slope_lt hAB hBC).mp (turn_of_below hAC' (hAC.2 b hAB hBC))
  have h₂ := (orient_pos_iff_slope_lt hBC hCD).mp (turn_of_below hBD' (hBD.2 c hBC hCD))
  have h₁' := (slope_between hAB hBC h₁).2
  have h₂' := (slope_between hBC hCD h₂)
  have hD : height A C D.1 < D.2 :=
    (orient_pos_iff_above hAC').mp
      ((orient_pos_iff_slope_lt hAC' hCD).mpr (h₁'.trans h₂))
  have hA : height B D A.1 < A.2 := by
    apply (orient_pos_iff_above hBD').mp
    rw [← orient_cycle A B D]
    exact (orient_pos_iff_slope_lt hAB hBD').mpr (h₁.trans h₂'.1)
  refine ⟨hAD, ?_⟩
  intro z hAZ hZD
  let Z := point z
  change A.1 < Z.1 at hAZ
  change Z.1 < D.1 at hZD
  change Z.2 < height A D Z.1
  by_cases hZC : Z.1 < C.1
  · have hBelow := hAC.2 z hAZ hZC
    have hLe := height_le_between A C A D hAD hAZ.le hZD.le (by simp [height_left])
      (by rw [height_right hAD.ne']; exact hD.le)
    exact hBelow.trans_le hLe

  · have hbz := hBC.trans_le (le_of_not_gt hZC)
    have hBelow := hBD.2 z hbz hZD
    have hLe := height_le_between B D A D hAD hAZ.le hZD.le
      (by rw [height_left]; exact hA.le) (by rw [height_right hBD'.ne', height_right hAD.ne'])
    exact hBelow.trans_le hLe

theorem visible_x {a b c d : RightVertex P p}
    (hAB : (terrainPoint P p a).1 < (terrainPoint P p b).1)
    (hBC : (terrainPoint P p b).1 < (terrainPoint P p c).1)
    (hCD : (terrainPoint P p c).1 < (terrainPoint P p d).1)
    (hAC : Visible P p a c) (hBD : Visible P p b d) : Visible P p a d :=
  chordVisible_x hAB hBC hCD hAC hBD

/-- The order on rightward vertices inherited from the terrain's horizontal
    coordinates. General position makes the horizontal coordinate injective. -/
def terrainOrder (P : Input n) (p : Fin n) (hGP : GeneralPosition P) :
    LinearOrder (RightVertex P p) :=
  LinearOrder.lift' (fun a => (terrainPoint P p a).1) (terrainSlope_injective hGP)

def terrainGraph (P : Input n) (p : Fin n) (hGP : GeneralPosition P) :
    @OrderedGraph (RightVertex P p) (terrainOrder P p hGP) :=
  @OrderedGraph.mk _ (terrainOrder P p hGP) (Visible P p) (fun {_ _} h => h.1)

theorem terrainGraph_capped (P : Input n) (p : Fin n) (hGP : GeneralPosition P) :
    @OrderedGraph.Capped _ (terrainOrder P p hGP) (terrainGraph P p hGP) := by
  intro a b c d hab hbc hcd hac hbd
  exact visible_x hab hbc hcd hac hbd

theorem terrainGraph_clique_iff (P : Input n) (p : Fin n) (hGP : GeneralPosition P)
    (word : List (RightVertex P p)) :
    @OrderedGraph.Clique _ (terrainOrder P p hGP) (terrainGraph P p hGP) word ↔
      TerrainClique word := Iff.rfl

end ConvexLean.Projection
