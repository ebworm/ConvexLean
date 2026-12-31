import ConvexLean.PolygonExteriorCollar
import ConvexLean.PolygonTraceOrientationSeed

/-! The exterior of a compact oriented simple polygonal trace is
preconnected. Each exterior component meets the outward edge neighborhoods
or reaches the upper half-plane. -/

namespace ConvexLean.PolygonVisibility.PolygonWinding

open scoped Topology

noncomputable section

variable {n : ℕ} {P : Input n}

private theorem in_exterior_of_off_and_zero (K : Trace n) {x : Point}
    (hOff : x ∉ K.support P) (hZero : K.winding P x = 0) : x ∈ (K.filled P)ᶜ := by
  rintro (h | h)
  · exact hOff h
  · exact h hZero

private theorem trace_zero_of_exterior (K : Trace n) {x : Point} (hx : x ∈ (K.filled P)ᶜ) :
    K.winding P x = 0 := by
  by_contra h
  exact hx (Or.inr h)

private theorem Trace.uppermost_contact (K : Trace n) (hX : Function.Injective fun i => (P.pt i).1)
    {z : Point} (hz : z ∈ K.support P) :
    ∃ w ∈ K.support P, w.1 = z.1 ∧ ∀ t > w.2, (w.1,t) ∉ K.support P := by
  let J := K.support P ∩ ((Prod.fst : Point → ℝ) ⁻¹' {z.1})
  have hClosed : IsClosed J := (K.support_closed P).inter (isClosed_singleton.preimage continuous_fst)
  have hComp := (K.filled_compact hX).of_isClosed_subset hClosed
    (show J ⊆ K.filled P from fun _ hx => Or.inl hx.1)
  obtain ⟨w,hw,hMax⟩ := hComp.exists_isMaxOn (show J.Nonempty from ⟨z,hz,rfl⟩) continuous_snd.continuousOn
  refine ⟨w,hw.1,hw.2,fun t ht htOn => ?_⟩
  have hT : (w.1,t) ∈ J := ⟨htOn,hw.2⟩
  exact (not_lt_of_ge ((isMaxOn_iff.mp hMax) _ hT)) ht

private theorem Trace.reverse_pos_of_zero_winding (K : Trace n)
    {e : Fin n × Fin n} {q : Point}
    (hGerm : 0 < orient (P.pt e.1) (P.pt e.2) q → K.winding P q = -1)
    (hZero : K.winding P q = 0) (hNe : orient (P.pt e.1) (P.pt e.2) q ≠ 0) :
    0 < orient (P.pt e.2) (P.pt e.1) q := by
  have hn : ¬ 0 < orient (P.pt e.1) (P.pt e.2) q := fun h => by
    have he := hGerm h
    rw [hZero] at he
    omega
  rw [orient_swap (P.pt e.2) (P.pt e.1)]
  exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hn) hNe)

theorem Trace.exterior_preconnected_of_oriented_cycle {cycle : List (Fin n)}
    (hSimple : cycle.Nodup) (hLength : 3 ≤ cycle.length) (K : Trace n)
    (hK : K = ParentJournal.Trace.ofCycle cycle hSimple ((by decide : 2 ≤ 3).trans hLength))
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hIso : K.Isolated P) (hOri : K.Oriented P) : IsPreconnected (K.filled P)ᶜ := by
  let U := (K.filled P)ᶜ
  obtain ⟨b,hBound⟩ := ((K.filled_compact hX).image continuous_snd).bddAbove
  let c : Point := (0,b+1)
  let C := connectedComponentIn U c
  let H : Set Point := {x | b < x.2}
  have hHalf : Convex ℝ H := by
    intro a ha d hd s t hs ht hSum
    change b < s*a.2+t*d.2
    have ha' : b < a.2 := ha
    have hd' : b < d.2 := hd
    calc
      b < min a.2 d.2 := lt_min ha' hd'
      _ = s*min a.2 d.2+t*min a.2 d.2 := by rw [← add_mul,hSum,one_mul]
      _ ≤ s*a.2+t*d.2 := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hs)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) ht)
  have hHU : H ⊆ U := by
    intro x hx hxIn
    exact (not_lt_of_ge (hBound (show x.2 ∈ Prod.snd '' K.filled P from ⟨x,hxIn,rfl⟩))) hx
  have hc : c ∈ H := by dsimp [c,H]; linarith
  have hHC : H ⊆ C := hHalf.isPreconnected.subset_connectedComponentIn hc hHU
  have hExit {x : Point} (hClear : ∀ t ≥ x.2, (x.1,t) ∉ K.support P) : x ∈ C := by
    let V := (fun t : ℝ => ((x.1,t) : Point)) '' Set.Ici x.2
    have hConn : IsPreconnected V := vertical_fiber_preconnected x.1 (convex_Ici x.2)
    have hVU : V ⊆ U := by
      rintro _ ⟨t,ht,rfl⟩
      have hNew (s : ℝ) (hs : s ≥ t) := hClear s (ht.trans hs)
      exact in_exterior_of_off_and_zero K (hClear t ht) (K.winding_zero_on_clear_upward_ray hX hNew)
    let t := max x.2 (b+1)
    have ht : (x.1,t) ∈ V := ⟨t,Set.mem_Ici.mpr (le_max_left _ _),rfl⟩
    have hT : (x.1,t) ∈ H := (show b < b+1 by linarith).trans_le (le_max_right _ _)
    have hEq : C = connectedComponentIn U (x.1,t) := connectedComponentIn_eq (hHC hT)
    rw [hEq]
    exact hConn.subset_connectedComponentIn ht hVU ⟨x.2,Set.mem_Ici.mpr le_rfl,rfl⟩
  have hSome : K.edges.Nonempty := by
    rw [hK]
    let i : Fin cycle.length := ⟨0,by omega⟩
    exact ⟨_,(ParentJournal.Trace.mem_ofCycle_edges hSimple _).mpr ⟨i,rfl⟩⟩
  obtain ⟨f,hf⟩ := hSome
  obtain ⟨z,hz,hGeneric⟩ := generic_open_edge_point hX (K.distinct f hf)
  obtain ⟨w,hW,hWX,hClear⟩ := K.uppermost_contact hX ⟨f,hf,openSegment_subset_segment ℝ _ _ hz⟩
  obtain ⟨e,he,hw⟩ := hW
  have hWVertex (i : Fin n) : w ≠ P.pt i := fun h => hGeneric i (hWX.symm.trans (congrArg Prod.fst h))
  have hwOpen := mem_openSegment_of_ne_left_right (hWVertex e.1).symm (hWVertex e.2).symm hw
  have hwReverse : w ∈ openSegment ℝ (P.pt e.2) (P.pt e.1) := by rwa [openSegment_symm]
  have heReverse : (e.2,e.1) ∈ K.reversed.edges := K.mem_reversed.mpr he
  obtain ⟨r,hr,hGerm⟩ := hOri e he w hwOpen
  obtain ⟨s,hs,hCap⟩ := leftGerm_iff_cap.mp (K.reverse_leftGerm_exterior hIso hOri heReverse hwReverse)
  let d := min r s/2
  have hMin := lt_min hr hs
  have hd : 0 < d := half_pos hMin
  have hSmall := half_lt_self hMin
  have hR : d < r := hSmall.trans_le (min_le_left _ _)
  have hS : d < s := hSmall.trans_le (min_le_right _ _)
  let q : Point := (w.1,w.2+d)
  have hQClear (t : ℝ) (ht : t ≥ q.2) : (q.1,t) ∉ K.support P := by
    apply hClear
    change w.2+d ≤ t at ht
    linarith
  have hQC : q ∈ C := hExit hQClear
  have hNZ : orient (P.pt e.1) (P.pt e.2) q ≠ 0 := by
    rw [orient_vertical_move (segment_collinear hw) (show q.1 = w.1 from rfl)]
    exact mul_ne_zero (sub_ne_zero.mpr fun h => K.distinct e he (hX h.symm))
      (sub_ne_zero.mpr (show q.2 ≠ w.2 by dsimp [q]; linarith))
  have hQPos := K.reverse_pos_of_zero_winding
    (e := e) ((hGerm q (point_above_in_ball w hd hR)).1)
    (trace_zero_of_exterior K (connectedComponentIn_subset U c hQC)) hNZ
  have hQCap : q ∈ leftCap (P.pt e.2) (P.pt e.1) w s := ⟨point_above_in_ball w hd hS,hQPos⟩
  have hEqC : C = connectedComponentIn U q := connectedComponentIn_eq hQC
  have hStart : leftGerm (P.pt e.2) (P.pt e.1) w C := by
    apply leftGerm_iff_cap.mpr
    refine ⟨s,hs,?_⟩
    rw [hEqC]
    exact (leftCap_preconnected _ _ _ _).subset_connectedComponentIn hQCap hCap
  have hAll := K.exterior_component_all_reversed hSimple hLength hK hGP hX hIso hOri heReverse hwReverse hStart
  suffices hFinal : U ⊆ C by
    have hEq : U = C := Set.Subset.antisymm hFinal (connectedComponentIn_subset U c)
    change IsPreconnected U
    rw [hEq]
    exact isPreconnected_connectedComponentIn
  intro x hx
  obtain ⟨ρ,hρ,hBall⟩ := Metric.mem_nhds_iff.mp ((K.filled_closed hX).isOpen_compl.mem_nhds hx)
  obtain ⟨y,hy,hYGeneric⟩ := generic_abscissa_near (P := P) x (Metric.ball_mem_nhds x hρ)
  have hyU : y ∈ U := hBall hy
  have hYOff : y ∉ K.support P := fun h => hyU (Or.inl h)
  have hyC : y ∈ C := by
    rcases K.verticalContact hX hYOff with hEscape | ⟨v,hVOn,hVX,hVY,hClearV⟩
    · exact hExit hEscape
    obtain ⟨g,hg,hv⟩ := hVOn
    have hVVertex (i : Fin n) : v ≠ P.pt i := fun h => hYGeneric i (hVX.symm.trans (congrArg Prod.fst h))
    have hvOpen := mem_openSegment_of_ne_left_right (hVVertex g.1).symm (hVVertex g.2).symm hv
    have hvReverse : v ∈ openSegment ℝ (P.pt g.2) (P.pt g.1) := by rwa [openSegment_symm]
    obtain ⟨p,hp,hLocal⟩ := hOri g hg v hvOpen
    obtain ⟨s,hs,hCCap⟩ := leftGerm_iff_cap.mp (hAll (g.2,g.1) (K.mem_reversed.mpr hg) v hvReverse)
    let d := min p (min s (v.2-y.2))/2
    have hMin := lt_min hp (lt_min hs (sub_pos.mpr hVY))
    have hd : 0 < d := half_pos hMin
    have hSmall := half_lt_self hMin
    have hP : d < p := hSmall.trans_le (min_le_left _ _)
    have hS : d < s := hSmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hShort : d < v.2-y.2 := hSmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    let u : Point := (v.1,v.2-d)
    let J := Set.Ico y.2 v.2
    let V := (fun t : ℝ => ((y.1,t) : Point)) '' J
    have hVConn : IsPreconnected V := vertical_fiber_preconnected y.1 (convex_Ico _ _)
    have hYJ : y.2 ∈ J := ⟨le_rfl,hVY⟩
    have hUJ : u.2 ∈ J := ⟨by dsimp [u]; linarith,by dsimp [u]; linarith⟩
    have huV : u ∈ V := ⟨u.2,hUJ,Prod.ext hVX.symm rfl⟩
    have hyV : y ∈ V := ⟨y.2,hYJ,rfl⟩
    have hVU : V ⊆ U := by
      rintro _ ⟨t,ht,rfl⟩
      refine in_exterior_of_off_and_zero K (hClearV t ht) ?_
      exact (K.winding_vertical_interval hX (convex_Ico _ _) hClearV hYJ ht).symm.trans (trace_zero_of_exterior K hyU)
    have hUNZ : orient (P.pt g.1) (P.pt g.2) u ≠ 0 := by
      rw [orient_vertical_move (segment_collinear hv) (show u.1 = v.1 from rfl)]
      exact mul_ne_zero (sub_ne_zero.mpr fun h => K.distinct g hg (hX h.symm))
        (sub_ne_zero.mpr (ne_of_lt hUJ.2))
    have hUPos := K.reverse_pos_of_zero_winding
      (e := g) ((hLocal u (point_below_in_ball v hd hP)).1) (trace_zero_of_exterior K (hVU huV)) hUNZ
    have huC := hCCap (show u ∈ leftCap (P.pt g.2) (P.pt g.1) v s from ⟨point_below_in_ball v hd hS,hUPos⟩)
    have hEq : C = connectedComponentIn U u := connectedComponentIn_eq huC
    rw [hEq]
    exact hVConn.subset_connectedComponentIn huV hVU hyV
  have hEq : C = connectedComponentIn U y := connectedComponentIn_eq hyC
  rw [hEq]
  exact (point_ball_convex x ρ).isPreconnected.subset_connectedComponentIn hy hBall (Metric.mem_ball_self hρ)

end

end ConvexLean.PolygonVisibility.PolygonWinding
