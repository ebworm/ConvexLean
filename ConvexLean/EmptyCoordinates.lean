import ConvexLean.ProjectionPolygon
import ConvexLean.Coordinates

/-! Transfer of ordinary planar interiors and the empty-position condition
    through the phase-one horizontal shear. -/
noncomputable section
namespace ConvexLean

private theorem continuous_shear (k : ℝ) : Continuous (shear k) :=
  (continuous_fst.add (continuous_const.mul continuous_snd)).prodMk continuous_snd

def shearHomeomorph (k : ℝ) : Point ≃ₜ Point where
  toFun := shear k
  invFun := shear (-k)
  left_inv := shear_leftInverse k
  right_inv := by
    intro a
    simpa only [neg_neg] using shear_leftInverse (-k) a
  continuous_toFun := continuous_shear k
  continuous_invFun := continuous_shear (-k)

theorem shear_image_interior (k : ℝ) (S : Set Point) :
    shear k '' interior S = interior (shear k '' S) :=
  (shearHomeomorph k).image_interior S

variable {n : ℕ}

theorem emptyHull_sheared_iff (P : Input n) (s : Finset (Fin n)) :
    IsEmptyHull (sheared P) s ↔ IsEmptyHull P s := by
  let k := shearCoefficient P
  have hPts : pts (sheared P) s = shearMap k '' pts P s := by
    rw [pts, pts, Set.image_image]
    rfl
  have hHull : convexHull ℝ (pts (sheared P) s) = shear k '' convexHull ℝ (pts P s) := by
    rw [hPts, ← (shearMap k).image_convexHull]
    rfl
  have hInterior : interior (convexHull ℝ (pts (sheared P) s)) =
      shear k '' interior (convexHull ℝ (pts P s)) := by
    rw [hHull, ← shear_image_interior]
  constructor
  · intro h z hz
    apply h z
    rw [hInterior]
    exact ⟨_, hz, rfl⟩
  · intro h z hz
    rw [hInterior] at hz
    obtain ⟨q, hq, he⟩ := hz
    have he' : q = P.pt z := shear_injective k he
    exact h z (he' ▸ hq)

theorem emptyPosition_sheared_iff (P : Input n) (s : Finset (Fin n)) :
    InEmptyConvexPosition (sheared P) s ↔ InEmptyConvexPosition P s :=
  and_congr (position_sheared_iff P s) (emptyHull_sheared_iff P s)

theorem generalPosition_sheared_iff (P : Input n) :
    Projection.GeneralPosition (sheared P) ↔ Projection.GeneralPosition P := by
  simp [Projection.GeneralPosition, sheared, orient_shear]

end ConvexLean
