import ConvexLean.AreaRadialHull
import ConvexLean.AreaWideSector
import ConvexLean.EmptyCoordinates

/-! An embedded radial fan has a removable ear without angle measurements. -/
namespace ConvexLean.AreaPointLocation

open Projection (triangle)

theorem radial_fan_weak_ear_of_separated {n : ℕ} (P : Input n) (center : Point) (next : Equiv.Perm (Fin n))
    (hx : Function.Injective fun v => (P.pt v).1) (hn : 3 ≤ n)
    (hCycle : ∀ u, next (next (next u)) ≠ u)
    (hTurns : ∀ u, 0 < orient center (P.pt u) (P.pt (next u)))
    (hApart : ∀ u v, u ≠ v → Disjoint (interior (triangle center (P.pt u) (P.pt (next u))))
      (interior (triangle center (P.pt v) (P.pt (next v))))) :
    ∃ u, 0 ≤ orient center (P.pt (next.symm u)) (P.pt (next u)) ∧
      0 < orient (P.pt (next.symm u)) (P.pt u) (P.pt (next u)) := by
  let sector (u : Fin n) := interior (triangle center (P.pt u) (P.pt (next u)))
  let bad (u : Fin n) := orient center (P.pt u) (P.pt (next (next u))) < 0
  have hTouch {u v : Fin n} (hne : u ≠ v) (hu : bad u) (hv : bad v) : next u = v ∨ next v = u := by
    obtain ⟨x, hLeft, hRight⟩ := wide_sectors_overlap (hTurns u) (hTurns (next u))
      (hTurns v) (hTurns (next v)) hu hv
    change x ∈ sector u ∪ sector (next u) at hLeft
    change x ∈ sector v ∪ sector (next v) at hRight
    have hShared {i j : Fin n} (hi : x ∈ sector i) (hj : x ∈ sector j) : i = j := by
      by_contra hij
      exact Set.disjoint_left.mp (hApart i j hij) hi hj
    rcases hLeft with hL | hL <;> rcases hRight with hR | hR
    · exact (hne (hShared hL hR)).elim
    · exact Or.inr (hShared hL hR).symm
    · exact Or.inl (hShared hL hR)
    · exact (hne (next.injective (hShared hL hR))).elim
  have hNotThree {u v w : Fin n} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
      (hu : bad u) (hv : bad v) (hw : bad w) : False := by
    have forward {i j k : Fin n} (hik : i ≠ k) (hjk : j ≠ k) (hIJ : next i = j)
        (hJK : next j = k ∨ next k = j) (hIK : next i = k ∨ next k = i) : False := by
      have hj := hJK.resolve_right (fun h => hik (next.injective (hIJ.trans h.symm)))
      have hk := hIK.resolve_left (fun h => hjk (hIJ.symm.trans h))
      exact hCycle i (by rw [hIJ, hj, hk])
    rcases hTouch huv hu hv with h | h
    · exact forward huw hvw h (hTouch hvw hv hw) (hTouch huw hu hw)
    · exact forward hvw huw h (hTouch huw hu hw) (hTouch hvw hv hw)
  obtain ⟨a, b, c, da, db, dc, hab, hac, hbc, hA, hB, hC⟩ :=
    three_strict_supports_of_planar_span P hx (by omega) (radial_cycle_spans_plane P center next hTurns)
  have hInterior := radial_input_center_interior_of_cycle P (by omega) center next hTurns
  have hNext (u : Fin n) : next u ≠ u := fun h => hCycle u (by simp only [h])
  have hPrev (u : Fin n) : next.symm u ≠ u := fun h =>
    hNext u ((congrArg next h).symm.trans (next.apply_symm_apply u))
  by_contra hNone
  have hEar {u : Fin n} {dir : Point} (hSupport : StrictSupport P u dir) :
      bad (next.symm u) := by
    have hLeft := hTurns (next.symm u)
    rw [next.apply_symm_apply] at hLeft
    have hCorner := exposed_corner_turn dir (hSupport.interior_lt (hNext u) hInterior)
      (hSupport _ (hPrev u)) (hSupport _ (hNext u)) hLeft (hTurns u)
    change orient center (P.pt (next.symm u)) (P.pt (next (next (next.symm u)))) < 0
    rw [next.apply_symm_apply]
    exact lt_of_not_ge (fun h => hNone ⟨u, h, hCorner⟩)
  exact hNotThree (next.symm.injective.ne hab) (next.symm.injective.ne hac) (next.symm.injective.ne hbc)
    (hEar hA) (hEar hB) (hEar hC)

theorem radial_fan_ear_of_separated {n : ℕ} (P : Input n) (center : Point) (next : Equiv.Perm (Fin n))
    (hx : Function.Injective fun v => (P.pt v).1) (hn : 3 ≤ n)
    (hCycle : ∀ u, next (next (next u)) ≠ u)
    (hTurns : ∀ u, 0 < orient center (P.pt u) (P.pt (next u)))
    (hSkip : ∀ u, orient center (P.pt u) (P.pt (next (next u))) ≠ 0)
    (hApart : ∀ u v, u ≠ v → Disjoint (interior (triangle center (P.pt u) (P.pt (next u))))
      (interior (triangle center (P.pt v) (P.pt (next v))))) :
    ∃ u, FanEar center (P.pt (next.symm u)) (P.pt u) (P.pt (next u)) := by
  obtain ⟨u, hCut, hCorner⟩ := radial_fan_weak_ear_of_separated P center next hx hn hCycle hTurns hApart
  have hNe := hSkip (next.symm u)
  rw [next.apply_symm_apply] at hNe
  exact ⟨u, lt_of_le_of_ne hCut hNe.symm, hCorner⟩

theorem radial_fan_weak_ear {n : ℕ} (P : Input n) (center : Point) (next : Equiv.Perm (Fin n))
    (hn : 3 ≤ n) (hCycle : ∀ u, next (next (next u)) ≠ u)
    (hTurns : ∀ u, 0 < orient center (P.pt u) (P.pt (next u)))
    (hApart : ∀ u v, u ≠ v → Disjoint (interior (triangle center (P.pt u) (P.pt (next u))))
      (interior (triangle center (P.pt v) (P.pt (next v))))) :
    ∃ u, 0 ≤ orient center (P.pt (next.symm u)) (P.pt (next u)) ∧
      0 < orient (P.pt (next.symm u)) (P.pt u) (P.pt (next u)) := by
  let k := shearCoefficient P
  have hTriangle (a b c : Point) : triangle (shear k a) (shear k b) (shear k c) = shear k '' triangle a b c := by
    change convexHull ℝ {shear k a, shear k b, shear k c} = (shearMap k) '' convexHull ℝ {a, b, c}
    rw [(shearMap k).image_convexHull]
    simp only [Set.image_insert_eq, Set.image_singleton]
    rfl
  have hImage (a b : Fin n) : interior (triangle (shear k center) ((sheared P).pt a) ((sheared P).pt b)) =
      shear k '' interior (triangle center (P.pt a) (P.pt b)) := by
    change interior (triangle (shear k center) (shear k (P.pt a)) (shear k (P.pt b))) = _
    rw [hTriangle, ← shear_image_interior]
  have hApart' (u v : Fin n) (h : u ≠ v) :
      Disjoint (interior (triangle (shear k center) ((sheared P).pt u) ((sheared P).pt (next u))))
        (interior (triangle (shear k center) ((sheared P).pt v) ((sheared P).pt (next v)))) := by
    rw [hImage, hImage, Set.disjoint_left]
    rintro z ⟨x, hx, hX⟩ ⟨y, hy, hY⟩
    have hxy := shear_injective k (hX.trans hY.symm)
    exact Set.disjoint_left.mp (hApart u v h) hx (hxy.symm ▸ hy)
  have hTurns' : ∀ u, 0 < orient (shear k center) ((sheared P).pt u) ((sheared P).pt (next u)) := by
    intro u
    change 0 < orient (shear k center) (shear k (P.pt u)) (shear k (P.pt (next u)))
    rw [orient_shear]
    exact hTurns u
  obtain ⟨u, hup, huq⟩ := radial_fan_weak_ear_of_separated (sheared P) (shear k center) next
    (sheared_x_injective P) hn hCycle hTurns' hApart'
  change 0 ≤ orient (shear k center) (shear k (P.pt (next.symm u))) (shear k (P.pt (next u))) at hup
  change 0 < orient (shear k (P.pt (next.symm u))) (shear k (P.pt u)) (shear k (P.pt (next u))) at huq
  rw [orient_shear] at hup huq
  exact ⟨u, hup, huq⟩

end ConvexLean.AreaPointLocation
