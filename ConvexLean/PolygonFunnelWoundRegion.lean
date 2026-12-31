import ConvexLean.PolygonFunnelExposedReflex
import ConvexLean.PolygonFunnelLocalConvexity

/-! The closed region filled by a polygonal trace is compact. Its nonzero
winding points can be joined to the trace by straight segments. -/

namespace ConvexLean.PolygonVisibility.PolygonWinding

open scoped Topology
open ParentJournal

noncomputable section

variable {n : ℕ} {P : Input n}

/-- The trace together with all points carrying nonzero winding. -/
def Trace.filled (K : Trace n) (P : Input n) : Set Point :=
  K.support P ∪ {w | K.winding P w ≠ 0}

theorem Trace.filled_closed (K : Trace n)
    (hX : Function.Injective fun u => (P.pt u).1) : IsClosed (K.filled P) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hOff : x ∉ K.support P := fun h => hx (Or.inl h)
  have hZero : K.winding P x = 0 := by
    by_contra h
    exact hx (Or.inr h)
  have hStable := K.winding_near_off_support hX hOff
  have hAway := (K.support_closed P).isOpen_compl.mem_nhds hOff
  filter_upwards [hStable,hAway] with y hY hOffY
  rintro (h | h)
  · exact hOffY h
  · exact h (hY.trans hZero)

private def project (d p : Point) : ℝ := d.1*p.1+d.2*p.2

private theorem support_linear_upper (K : Trace n) (d : Point) {bound : ℝ}
    (hAll : ∀ i, project d (P.pt i) ≤ bound) : ∀ w ∈ K.support P, project d w ≤ bound := by
  rintro w ⟨e,_,hw⟩
  obtain ⟨s,t,hs,ht,hSum,rfl⟩ := hw
  have hAff : project d (s • P.pt e.1+t • P.pt e.2) =
      s*project d (P.pt e.1)+t*project d (P.pt e.2) := by
    unfold project
    change d.1*(s*(P.pt e.1).1+t*(P.pt e.2).1)+d.2*(s*(P.pt e.1).2+t*(P.pt e.2).2) = _
    ring
  rw [hAff]
  calc
    _ ≤ s*bound+t*bound :=
      add_le_add (mul_le_mul_of_nonneg_left (hAll _) hs) (mul_le_mul_of_nonneg_left (hAll _) ht)
    _ = _ := by rw [← add_mul,hSum,one_mul]

private theorem filled_linear_upper (K : Trace n) (hX : Function.Injective fun u => (P.pt u).1)
    (d : Point) {bound : ℝ} (hAll : ∀ i, project d (P.pt i) ≤ bound) :
    ∀ w ∈ K.filled P, project d w ≤ bound := by
  intro w hw
  have hSupport := support_linear_upper K d hAll
  rcases hw with h | h
  · exact hSupport w h
  · by_contra! hBeyond
    exact h (K.winding_zero_beyond_support hX d hSupport hBeyond)

theorem Trace.filled_compact (K : Trace n)
    (hX : Function.Injective fun u => (P.pt u).1) : IsCompact (K.filled P) := by
  obtain ⟨xLo,hXLo⟩ := (Set.finite_range fun i => (P.pt i).1).bddBelow
  obtain ⟨xHi,hXHi⟩ := (Set.finite_range fun i => (P.pt i).1).bddAbove
  obtain ⟨yLo,hYLo⟩ := (Set.finite_range fun i => (P.pt i).2).bddBelow
  obtain ⟨yHi,hYHi⟩ := (Set.finite_range fun i => (P.pt i).2).bddAbove
  have hBox : IsCompact (Set.Icc xLo xHi ×ˢ Set.Icc yLo yHi) := isCompact_Icc.prod isCompact_Icc
  apply hBox.of_isClosed_subset (K.filled_closed hX)
  intro w hw
  have hXL := filled_linear_upper K hX (-1,0) (bound := -xLo) (fun i => by
    simpa [project] using hXLo (Set.mem_range_self i)) w hw
  have hXH := filled_linear_upper K hX (1,0) (bound := xHi) (fun i => by
    simpa [project] using hXHi (Set.mem_range_self i)) w hw
  have hYL := filled_linear_upper K hX (0,-1) (bound := -yLo) (fun i => by
    simpa [project] using hYLo (Set.mem_range_self i)) w hw
  have hYH := filled_linear_upper K hX (0,1) (bound := yHi) (fun i => by
    simpa [project] using hYHi (Set.mem_range_self i)) w hw
  exact ⟨⟨by simpa [project] using hXL,by simpa [project] using hXH⟩,
    ⟨by simpa [project] using hYL,by simpa [project] using hYH⟩⟩

/-- A point with nonzero winding joins a nearest trace point without
crossing the trace on the open segment. -/
theorem Trace.filled_sees_support (K : Trace n) (hX : Function.Injective fun u => (P.pt u).1)
    (hNonempty : (K.support P).Nonempty) {x : Point} (hx : x ∈ K.filled P) :
    ∃ z ∈ K.support P, Sees (K.filled P) x z := by
  by_cases hAt : x ∈ K.support P
  · exact ⟨x,hAt,by rw [Sees,segment_same]; exact Set.singleton_subset_iff.mpr hx⟩
  have hWind : K.winding P x ≠ 0 := hx.resolve_left hAt
  have hCompact : IsCompact (K.support P) := (K.filled_compact hX).of_isClosed_subset
    (K.support_closed P) Set.subset_union_left
  obtain ⟨z,hz,hNear⟩ := hCompact.exists_isMinOn hNonempty (continuous_id.dist continuous_const).continuousOn
    (f := fun y => dist y x)
  have hPos : 0 < dist z x := dist_pos.mpr (fun h => hAt (h ▸ hz))
  let leg := insert x (openSegment ℝ x z)
  have hOff : leg ⊆ (K.support P)ᶜ := by
    intro w hw hTrace
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · exact hAt hTrace
    obtain ⟨s,t,hs,ht,hSum,rfl⟩ := hw
    have hDiff : s • x+t • z-x = t • (z-x) := by
      have hOne : s • x+t • x = x := by rw [← add_smul,hSum,one_smul]
      calc
        _ = s • x+t • z-(s • x+t • x) := congrArg (fun w => s • x+t • z-w) hOne.symm
        _ = _ := by rw [smul_sub]; abel
    have hDist : dist (s • x+t • z) x = t*dist z x := by
      rw [dist_eq_norm,hDiff,norm_smul,Real.norm_of_nonneg ht.le,dist_eq_norm]
    have hSmall := mul_lt_mul_of_pos_right (show t < 1 by linarith) hPos
    exact (not_lt_of_ge ((isMinOn_iff.mp hNear) _ hTrace)) (by simpa [hDist] using hSmall)
  have hConn : IsPreconnected leg :=
    (convex_openSegment (𝕜 := ℝ) x z).isPreconnected.subset_closure
      (fun _ h => Set.mem_insert_of_mem _ h) (by
        intro y hy
        rcases Set.mem_insert_iff.mp hy with hEq | hy
        · rw [hEq]
          exact segment_subset_closure_openSegment (left_mem_segment ℝ x z)
        · exact subset_closure hy)
  have hFilled : openSegment ℝ x z ⊆ K.filled P := by
    intro y hy
    exact Or.inr fun hY => hWind ((K.winding_constant_on hX hConn hOff
      (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hy)).trans hY)
  exact ⟨z,hz,segment_subset_closure_openSegment.trans (closure_minimal hFilled (K.filled_closed hX))⟩

end

end ConvexLean.PolygonVisibility.PolygonWinding
