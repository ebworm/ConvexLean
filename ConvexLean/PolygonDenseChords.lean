import ConvexLean.PolygonDenseTiling

/-! Near-to-remote and remote-to-remote chords in the propagated fan. -/

namespace ConvexLean.PolygonDenseLower

open Projection (triangle mem_triangle_iff)
open PolygonVisibility (Sees)

theorem cross_visible_of_rows {R : Set Point} (A Y : ℕ → Point) {a r : ℕ} (hr : 0 < r)
    (hRows : ∀ i ≤ a, ∀ j < r, triangle (A i) (Y j) (Y (j+1)) ⊆ R)
    {i j : ℕ} (hi : i ≤ a) (hj : j ≤ r) : Sees R (A i) (Y j) := by
  rcases lt_or_eq_of_le hj with h | he
  · exact (segment_subset_convexHull (𝕜 := ℝ) (show A i ∈ ({A i,Y j,Y (j+1)} : Set Point) by simp)
      (show Y j ∈ ({A i,Y j,Y (j+1)} : Set Point) by simp)).trans (hRows i hi j h)
  · subst j
    have hEq : r-1+1 = r := by omega
    have hR := hRows i hi (r-1) (by omega)
    rw [hEq] at hR
    exact (segment_subset_convexHull (𝕜 := ℝ) (show A i ∈ ({A i,Y (r-1),Y r} : Set Point) by simp)
      (show Y r ∈ ({A i,Y (r-1),Y r} : Set Point) by simp)).trans hR

private theorem adjacent_bounds (f : ℕ → ℝ) {u v : ℕ} {x : ℝ} (huv : u < v)
    (hlo : f u ≤ x) (hhi : x ≤ f v) : ∃ j, u ≤ j ∧ j < v ∧ f j ≤ x ∧ x ≤ f (j+1) := by
  induction v generalizing u with
  | zero => omega
  | succ v ih =>
    by_cases he : u = v
    · subst u
      exact ⟨v,le_rfl,Nat.lt_succ_self _,hlo,hhi⟩
    · by_cases ht : x ≤ f v
      · obtain ⟨j,h₁,h₂,h₃,h₄⟩ := ih (by omega) hlo ht
        exact ⟨j,h₁,h₂.trans (Nat.lt_succ_self _),h₃,h₄⟩
      · exact ⟨v,by omega,Nat.lt_succ_self _,(lt_of_not_ge ht).le,hhi⟩

private theorem height_blend (a b : Point) {l u s t : ℝ} (h : s+t=1) :
    height a b (s*l+t*u) = s*height a b l+t*height a b u := by
  unfold height
  linear_combination -(a.2-slope a b*a.1) * h

private theorem height_interval_mono {a b c d : Point} {l u x : ℝ} (hlu : l < u) (hlx : l ≤ x)
    (hxu : x ≤ u) (hl : height a b l ≤ height c d l) (hu : height a b u ≤ height c d u) :
    height a b x ≤ height c d x := by
  let s := (u-x)/(u-l)
  let t := (x-l)/(u-l)
  have hp : 0 < u-l := sub_pos.mpr hlu
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hxu) hp.le
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlx) hp.le
  have hSum : s+t=1 := by dsimp [s,t]; field_simp [hp.ne']; ring
  have hX : s*l+t*u=x := by dsimp [s,t]; field_simp [hp.ne']; ring
  rw [← hX,height_blend a b hSum,height_blend c d hSum]
  exact add_le_add (mul_le_mul_of_nonneg_left hl hs) (mul_le_mul_of_nonneg_left hu ht)

private theorem anchor_nonneg_iff {a b c : Point} (hb : a.1 < b.1) (hc : a.1 < c.1) :
    0 ≤ orient a b c ↔ (Projection.project a b).1 ≤ (Projection.project a c).1 := by
  have hb' : 0 < Projection.dx a b := sub_pos.mpr hb
  have hc' : 0 < Projection.dx a c := sub_pos.mpr hc
  rw [Projection.orient_anchor_eq hb'.ne' hc'.ne',mul_nonneg_iff_of_pos_left (mul_pos hb' hc'),sub_nonneg]

private theorem proj_nonneg_iff {a b c d : Point} (hb : a.1 < b.1) (hc : a.1 < c.1) (hd : a.1 < d.1) :
    (0 ≤ orient (Projection.project a b) (Projection.project a c) (Projection.project a d)) ↔
      0 ≤ orient b c d := by
  have hb' : 0 < Projection.dx a b := sub_pos.mpr hb
  have hc' : 0 < Projection.dx a c := sub_pos.mpr hc
  have hd' : 0 < Projection.dx a d := sub_pos.mpr hd
  rw [Projection.orient_project_eq hb'.ne' hc'.ne' hd'.ne',
    le_div_iff₀ (mul_pos (mul_pos hb' hc') hd'),zero_mul]

theorem remote_chord_of_fan {R : Set Point} (A : Point) (Y : ℕ → Point) (u v : ℕ) (huv : u < v)
    (hRight : ∀ j, u ≤ j → j ≤ v → A.1 < (Y j).1)
    (hAngular : ∀ j k, u ≤ j → j < k → k ≤ v →
      (Projection.project A (Y j)).1 < (Projection.project A (Y k)).1)
    (hTiles : ∀ j, u ≤ j → j < v → triangle A (Y j) (Y (j+1)) ⊆ R)
    (hClear : ∀ j, u < j → j < v → orient (Y u) (Y v) (Y j) ≤ 0) : Sees R (Y u) (Y v) := by
  let q (j : ℕ) := Projection.project A (Y j)
  have hu := hRight u le_rfl huv.le
  have hv := hRight v huv.le le_rfl
  have hOrder : (q u).1 < (q v).1 := hAngular u v le_rfl huv le_rfl
  have hHigh (j : ℕ) (huj : u ≤ j) (hjv : j ≤ v) : (q j).2 ≤ height (q u) (q v) (q j).1 := by
    rcases lt_or_eq_of_le huj with h1 | rfl
    · rcases lt_or_eq_of_le hjv with h2 | rfl
      · have hj := hRight j huj hjv
        have ho := hClear j h1 h2
        have he := Projection.orient_project_eq (sub_pos.mpr hu).ne' (sub_pos.mpr hv).ne'
          (sub_pos.mpr hj).ne'
        have hz : orient (q u) (q v) (q j) ≤ 0 := by
          change orient (Projection.project A (Y u)) (Projection.project A (Y v))
            (Projection.project A (Y j)) ≤ 0
          rw [he]
          have hup : 0 < Projection.dx A (Y u) := sub_pos.mpr hu
          have hvp : 0 < Projection.dx A (Y v) := sub_pos.mpr hv
          have hjp : 0 < Projection.dx A (Y j) := sub_pos.mpr hj
          exact div_nonpos_of_nonpos_of_nonneg ho (mul_nonneg (mul_nonneg hup.le hvp.le) hjp.le)
        rw [orient_eq_height hOrder.ne'] at hz
        exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hz (sub_pos.mpr hOrder))
      · rw [height_right hOrder.ne']
    · rw [height_left]
  intro z hz
  have hZ : A.1 < z.1 :=
    (convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear A.1).segment_subset hu hv hz
  let qz := Projection.project A z
  have hSeg : qz ∈ segment ℝ (q u) (q v) := by
    dsimp [qz]
    obtain ⟨s,t,hs,ht,hSum,rfl⟩ := hz
    obtain ⟨hS,hT,hST,hProj⟩ := Projection.project_segment_formula hu hv hs ht hSum
    exact ⟨_,_,hS,hT,hST,hProj.symm⟩
  have hLo : (q u).1 ≤ qz.1 :=
    (convex_halfSpace_ge (LinearMap.fst ℝ ℝ ℝ).isLinear (q u).1).segment_subset
      (show (q u).1 ≤ (q u).1 from le_rfl) hOrder.le hSeg
  have hHi : qz.1 ≤ (q v).1 :=
    (convex_halfSpace_le (LinearMap.fst ℝ ℝ ℝ).isLinear (q v).1).segment_subset
      hOrder.le (show (q v).1 ≤ (q v).1 from le_rfl) hSeg
  have hAt : qz.2 = height (q u) (q v) qz.1 := by
    have ho := PolygonVisibility.segment_collinear hSeg
    rw [orient_eq_height hOrder.ne',mul_eq_zero] at ho
    exact sub_eq_zero.mp (ho.resolve_left (sub_pos.mpr hOrder).ne')
  obtain ⟨j,huj,hjv,hjz,hznext⟩ := adjacent_bounds (fun k => (q k).1) huv hLo hHi
  have hNext : j+1 ≤ v := by omega
  have hJ := hRight j huj hjv.le
  have hK := hRight (j+1) (by omega) hNext
  have hInc : (q j).1 < (q (j+1)).1 := hAngular j (j+1) huj (Nat.lt_succ_self _) hNext
  have hCompare : height (q j) (q (j+1)) qz.1 ≤ qz.2 := by
    rw [hAt]
    apply height_interval_mono hInc hjz hznext
    · rw [height_left]
      exact hHigh j huj hjv.le
    · rw [height_right hInc.ne']
      exact hHigh (j+1) (by omega) hNext
  have hBase : 0 ≤ orient (Y j) (Y (j+1)) z := by
    apply (proj_nonneg_iff hJ hK hZ).mp
    change 0 ≤ orient (q j) (q (j+1)) qz
    rw [orient_eq_height hInc.ne']
    exact mul_nonneg (sub_nonneg.mpr hInc.le) (sub_nonneg.mpr hCompare)
  have hFirst := (anchor_nonneg_iff hJ hZ).mpr hjz
  have hLast := (anchor_nonneg_iff hZ hK).mpr hznext
  rw [← orient_cycle (Y (j+1)) A z] at hLast
  exact hTiles j huj hjv ((mem_triangle_iff ((Projection.orient_anchor_pos_iff hJ hK).mpr hInc)).mpr
    ⟨hFirst,hBase,hLast⟩)

theorem empty_fan_chord_clear {A : Point} {Y : ℕ → Point} {u v : ℕ}
    (h₁ : 0 < orient A (Y u) (Y v))
    (hMid₁ : ∀ j, u < j → j < v → 0 < orient A (Y u) (Y j))
    (hMid₂ : ∀ j, u < j → j < v → 0 < orient A (Y j) (Y v))
    (hEmpty : ∀ j, u < j → j < v → Y j ∉ interior (triangle A (Y u) (Y v))) :
    ∀ j, u < j → j < v → orient (Y u) (Y v) (Y j) ≤ 0 := by
  intro j huj hjv
  by_contra! h
  have hLast := hMid₂ j huj hjv
  rw [← orient_cycle (Y v) A (Y j)] at hLast
  exact hEmpty j huj hjv ((Projection.mem_interior_triangle_iff h₁).mpr ⟨hMid₁ j huj hjv,h,hLast⟩)

theorem near_skip_visible {R : Set Point} {s y t d : Point}
    (h₁ : 0 < orient s y t) (h₂ : 0 < orient s y d) (h₃ : 0 < orient s t d) (h₄ : 0 < orient y t d)
    (hSD : triangle y d s ⊆ R) (hDT : triangle y t d ⊆ R) : Sees R s t := by
  have hUnion : triangle s y t ∪ triangle s t d ⊆ R := by
    rw [quadrilateral_flip h₁ h₂ h₃ h₄]
    exact Set.union_subset hDT hSD
  have hSeg : segment ℝ s t ⊆ triangle s y t :=
    segment_subset_convexHull (by simp) (by simp)
  exact hSeg.trans (Set.subset_union_left.trans hUnion)

end ConvexLean.PolygonDenseLower
