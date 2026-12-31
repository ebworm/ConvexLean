import ConvexLean.PolygonFunnelWoundRegion

/-! A consistently turning trace with a nonzero left winding and zero
right winding fills a locally convex region. -/

namespace ConvexLean.PolygonVisibility.PolygonWinding

open scoped Topology
open ParentJournal

noncomputable section

variable {n : ℕ} {P : Input n}

private theorem orient_continuous (a b : Point) : Continuous (orient a b) := by
  unfold orient
  fun_prop

private theorem orient_on_open_segment_pos {a b x y w : Point}
    (hx : 0 ≤ orient a b x) (hy : 0 < orient a b y) (hw : w ∈ openSegment ℝ x y) :
    0 < orient a b w := by
  obtain ⟨s,t,hs,ht,hSum,rfl⟩ := hw
  rw [orientation_combination _ _ _ _ hSum]
  exact add_pos_of_nonneg_of_pos (mul_nonneg hs.le hx) (mul_pos ht hy)

private theorem convex_weak_orientation (a b : Point) : Convex ℝ {w | 0 ≤ orient a b w} := by
  intro x hx y hy s t hs ht hSum
  change 0 ≤ orient a b (s • x+t • y)
  rw [orientation_combination _ _ _ _ hSum]
  exact add_nonneg (mul_nonneg hs hx) (mul_nonneg ht hy)

private theorem wedge_sample {a v b z : Point} {r ρ : ℝ}
    (hz : z ∈ openSegment ℝ a v) (hNear : z ∈ Metric.ball v r) (hρ : 0 < ρ)
    (hTurn : orient a v b ≠ 0) :
    ∃ x ∈ leftCornerWedge a v b r, x ∈ Metric.ball z ρ ∧ 0 < orient a v x := by
  have hZero := segment_collinear (openSegment_subset_segment ℝ _ _ hz)
  have hN : Metric.ball v r ∩ Metric.ball z ρ ∈ 𝓝 z :=
    Filter.inter_mem (Metric.isOpen_ball.mem_nhds hNear) (Metric.ball_mem_nhds z hρ)
  rcases lt_or_gt_of_ne hTurn with hNeg | hPos
  · let y := (2 : ℝ) • v-b
    have hY : 0 < orient a v y := by
      have hEq : orient a v y = -orient a v b := by unfold y orient; dsimp; ring
      rw [hEq]
      exact neg_pos.mpr hNeg
    obtain ⟨x,hx,hSign⟩ := left_halfball_reaches hZero hY hN
    exact ⟨x,by rw [leftCornerWedge,if_neg hNeg.not_gt]; exact ⟨hx.1,Or.inl hSign⟩,hx.2,hSign⟩
  · have hOther : 0 < orient v b z := by
      obtain ⟨s,t,hs,_,hSum,rfl⟩ := hz
      have hZero : orient v b v = 0 := by simp [orient]
      rw [orientation_combination _ _ _ _ hSum,hZero,mul_zero,add_zero,← orient_cycle a v b]
      exact mul_pos hs hPos
    have hPositive : {x : Point | 0 < orient v b x} ∈ 𝓝 z :=
      (isOpen_lt continuous_const (orient_continuous v b)).mem_nhds hOther
    obtain ⟨x,hx,hSign⟩ := left_halfball_reaches hZero hPos (Filter.inter_mem hN hPositive)
    exact ⟨x,by rw [leftCornerWedge,if_pos hPos]; exact ⟨hx.1.1,hSign,hx.2⟩,hx.1.2,hSign⟩

private theorem winding_on_corner_ball (K : Trace n) (hX : Function.Injective fun u => (P.pt u).1)
    {a v b : Fin n} (hTurn : orient (P.pt a) (P.pt v) (P.pt b) ≠ 0)
    {r : ℝ} (hr : 0 < r)
    (hIsolated : ∀ w ∈ Metric.ball (P.pt v) r, w ∈ K.support P →
      w ∈ segment ℝ (P.pt a) (P.pt v) ∪ segment ℝ (P.pt v) (P.pt b))
    {value : ℤ} (hValue : K.LeftEdgeWinding P (a,v) value) :
    (leftCornerWedge (P.pt a) (P.pt v) (P.pt b) r).Nonempty ∧
      ∀ w ∈ leftCornerWedge (P.pt a) (P.pt v) (P.pt b) r, K.winding P w = value := by
  obtain ⟨z,hz,_,_,hNear,_⟩ := open_edge_samples_near_corner (P.pt a) (P.pt v) (P.pt b) hr
  obtain ⟨ρ,hρ,hGerm⟩ := hValue z hz
  obtain ⟨x,hx,hClose,hPos⟩ := wedge_sample hz hNear hρ hTurn
  exact ⟨⟨x,hx⟩,fun w hw => (K.winding_constant_on_left_corner hX hTurn hr hIsolated hw hx).trans
    (hGerm x hClose hPos)⟩

/-- A positive trace corner with a wound left side and a zero right side
fills exactly the closed convex wedge in a sufficiently small ball. -/
theorem Trace.filled_locally_convex_at_positive_corner (K : Trace n) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun u => (P.pt u).1) {a v b : Fin n}
    (hA : (a,v) ∈ K.edges) (hB : (v,b) ∈ K.edges) (hTurn : 0 < orient (P.pt a) (P.pt v) (P.pt b))
    {value : ℤ} (hValue : K.LeftEdgeWinding P (a,v) value) (hNonzero : value ≠ 0)
    (hRight : K.reversed.LeftEdgeWinding P (b,v) 0) :
    ∃ r > (0 : ℝ), Convex ℝ (Metric.ball (P.pt v) r ∩ K.filled P) := by
  let A := P.pt a
  let V := P.pt v
  let B := P.pt b
  obtain ⟨r,hr,hIsolated⟩ := K.corner_ball_avoids_other_edges hGP hA hB
  obtain ⟨q,hq,hOther⟩ := K.reversed.corner_ball_avoids_other_edges hGP (K.mem_reversed.mpr hB) (K.mem_reversed.mpr hA)
  let ρ := min r q
  have hρ : 0 < ρ := lt_min hr hq
  let C₁ : Set Point := {w | 0 ≤ orient A V w}
  let C₂ : Set Point := {w | 0 ≤ orient V B w}
  have hTurn' : orient B V A < 0 := by rw [orient_swap B V A,← orient_cycle A V B]; exact neg_neg_of_pos hTurn
  obtain ⟨⟨x,hXinside⟩,hL⟩ := winding_on_corner_ball K hX hTurn.ne' hρ
    (fun w hw => hIsolated w (Metric.ball_subset_ball (min_le_left _ _) hw)) hValue
  obtain ⟨_,hR⟩ := winding_on_corner_ball K.reversed hX hTurn'.ne hρ
    (fun w hw => hOther w (Metric.ball_subset_ball (min_le_right _ _) hw)) hRight
  have hXpos : x ∈ Metric.ball V ρ ∧ 0 < orient A V x ∧ 0 < orient V B x := by
    rw [leftCornerWedge,if_pos hTurn] at hXinside
    exact hXinside
  have hSame : Metric.ball V ρ ∩ K.filled P = Metric.ball V ρ ∩ (C₁ ∩ C₂) := by
    ext w
    constructor
    · rintro ⟨hBall,hFilled⟩
      refine ⟨hBall,?_⟩
      by_contra hw
      have hSign : orient A V w < 0 ∨ orient V B w < 0 := by
        change ¬ (0 ≤ orient A V w ∧ 0 ≤ orient V B w) at hw
        by_cases h : 0 ≤ orient A V w
        · exact Or.inr (lt_of_not_ge (fun hb => hw ⟨h,hb⟩))
        · exact Or.inl (lt_of_not_ge h)
      have hWedge : w ∈ leftCornerWedge B V A ρ := by
        rw [leftCornerWedge,if_neg hTurn'.not_gt]
        refine ⟨hBall,?_⟩
        rcases hSign with hNeg | hNeg
        · exact Or.inr (show 0 < orient V A w by rw [orient_swap V A]; exact neg_pos.mpr hNeg)
        · exact Or.inl (show 0 < orient B V w by rw [orient_swap B V]; exact neg_pos.mpr hNeg)
      have hZero := hR w hWedge
      rw [K.reversed_winding hX] at hZero
      rcases hFilled with hTrace | hWind
      · have hTrace' : w ∈ K.reversed.support P := by rw [K.reversed_support]; exact hTrace
        exact leftCornerWedge_off_rays hWedge (hOther w
          (Metric.ball_subset_ball (min_le_right _ _) hBall) hTrace')
      · exact hWind (neg_eq_zero.mp hZero)
    · rintro ⟨hBall,ha,hb⟩
      refine ⟨hBall,?_⟩
      have hSeg : openSegment ℝ w x ⊆ K.filled P := by
        intro y hy
        have hWedge : y ∈ leftCornerWedge A V B ρ := by
          rw [leftCornerWedge,if_pos hTurn]
          exact ⟨(point_ball_convex V ρ).segment_subset hBall hXpos.1
            (openSegment_subset_segment ℝ _ _ hy),
            orient_on_open_segment_pos ha hXpos.2.1 hy,orient_on_open_segment_pos hb hXpos.2.2 hy⟩
        exact Or.inr ((hL y hWedge).trans_ne hNonzero)
      exact closure_minimal hSeg (K.filled_closed hX)
        (segment_subset_closure_openSegment (left_mem_segment ℝ w x))
  exact ⟨ρ,hρ,hSame.symm ▸ (point_ball_convex V ρ).inter
    ((convex_weak_orientation A V).inter (convex_weak_orientation V B))⟩

/-- At an isolated open edge the filled region is locally its closed
left half-plane. -/
theorem Trace.filled_locally_convex_at_open_edge (K : Trace n)
    (hX : Function.Injective fun u => (P.pt u).1) {e : Fin n × Fin n} (he : e ∈ K.edges)
    {z : Point} (hz : z ∈ openSegment ℝ (P.pt e.1) (P.pt e.2))
    (hOnly : ∀ f ∈ K.edges, f ≠ e → z ∉ segment ℝ (P.pt f.1) (P.pt f.2))
    {value : ℤ} (hValue : K.LeftEdgeWindingAt P e z value) (hNonzero : value ≠ 0)
    (hRight : K.reversed.LeftEdgeWindingAt P (e.2,e.1) z 0) :
    ∃ r > (0 : ℝ), Convex ℝ (Metric.ball z r ∩ K.filled P) := by
  let A := P.pt e.1
  let B := P.pt e.2
  obtain ⟨r,hr,hIsolated⟩ := K.portal_ball_avoids_other_edges hOnly
  obtain ⟨s,hs,hLeft⟩ := hValue
  obtain ⟨t,ht,hZero⟩ := hRight
  let ρ := min r (min s t)
  have hρ : 0 < ρ := lt_min hr (lt_min hs ht)
  have hLeftBall : Metric.ball z ρ ⊆ Metric.ball z s :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have hRightBall : Metric.ball z ρ ⊆ Metric.ball z t :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  have hTrace : ∀ w ∈ Metric.ball z ρ, w ∈ K.support P → orient A B w = 0 := by
    intro w hw hW
    obtain ⟨f,hf,hLine⟩ := hW
    by_cases hSame : f = e
    · subst f
      exact segment_collinear hLine
    · exact False.elim (hIsolated w (Metric.ball_subset_ball (min_le_left r _) hw) f hf hSame hLine)
  have hOn := segment_collinear (openSegment_subset_segment ℝ _ _ hz)
  have hDx : B.1-A.1 ≠ 0 := sub_ne_zero.mpr (fun h => K.distinct _ he (hX h.symm))
  let y : Point := (z.1,z.2+(B.1-A.1))
  have hPosY : 0 < orient A B y := by
    have hEq : orient A B y = orient A B z+(B.1-A.1)*(B.1-A.1) := by unfold y orient; dsimp; ring
    rw [hEq,hOn,zero_add]
    exact mul_self_pos.mpr hDx
  obtain ⟨x,hx,hxPos⟩ := left_halfball_reaches hOn hPosY (Metric.ball_mem_nhds z hρ)
  let H : Set Point := {w | 0 ≤ orient A B w}
  have hSame : Metric.ball z ρ ∩ K.filled P = Metric.ball z ρ ∩ H := by
    ext w
    constructor
    · rintro ⟨hw,hIn⟩
      refine ⟨hw,?_⟩
      change 0 ≤ orient A B w
      by_contra! hNeg
      rcases hIn with hOn | hWind
      · exact hNeg.ne (hTrace w hw hOn)
      · have hPos : 0 < orient B A w := by rw [orient_swap B A]; exact neg_pos.mpr hNeg
        have hClr := hZero w (hRightBall hw) hPos
        rw [K.reversed_winding hX] at hClr
        exact hWind (neg_eq_zero.mp hClr)
    · rintro ⟨hw,hSign⟩
      refine ⟨hw,?_⟩
      have hSeg : openSegment ℝ w x ⊆ K.filled P := by
        intro y hy
        have hNear : y ∈ Metric.ball z ρ :=
          (point_ball_convex z ρ).segment_subset hw hx (openSegment_subset_segment ℝ _ _ hy)
        have hWind := hLeft y (hLeftBall hNear) (orient_on_open_segment_pos hSign hxPos hy)
        exact Or.inr (hWind.trans_ne hNonzero)
      exact closure_minimal hSeg (K.filled_closed hX)
        (segment_subset_closure_openSegment (left_mem_segment ℝ w x))
  exact ⟨ρ,hρ,hSame.symm ▸ (point_ball_convex z ρ).inter (convex_weak_orientation A B)⟩

/-- For a trace with strictly positive turns, isolated edges, and a wound
left side, every point of the filled region has a convex neighborhood. -/
theorem Trace.filled_locally_convex_of_positive_turns (K : Trace n)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun u => (P.pt u).1)
    (hTurns : ∀ a v b, (a,v) ∈ K.edges → (v,b) ∈ K.edges →
      0 < orient (P.pt a) (P.pt v) (P.pt b))
    (hIsolated : ∀ e ∈ K.edges, ∀ z ∈ openSegment ℝ (P.pt e.1) (P.pt e.2),
      ∀ f ∈ K.edges, f ≠ e → z ∉ segment ℝ (P.pt f.1) (P.pt f.2))
    {value : ℤ} (hLeft : ∀ e ∈ K.edges, K.LeftEdgeWinding P e value) (hNonzero : value ≠ 0)
    (hRight : ∀ e ∈ K.reversed.edges, K.reversed.LeftEdgeWinding P e 0) :
    ∀ w ∈ K.filled P, ∃ r > (0 : ℝ), Convex ℝ (Metric.ball w r ∩ K.filled P) := by
  intro w hw
  by_cases hTrace : w ∈ K.support P
  · obtain ⟨e,he,hSeg⟩ := hTrace
    have hEndpoint (v : Fin n) (hv : e.1 = v ∨ e.2 = v) :
        ∃ r > (0 : ℝ), Convex ℝ (Metric.ball (P.pt v) r ∩ K.filled P) := by
      obtain ⟨a,b,ha,hb,_⟩ := K.incident v ⟨e,he,hv⟩
      exact K.filled_locally_convex_at_positive_corner hGP hX ha hb (hTurns a v b ha hb)
        (hLeft _ ha) hNonzero (hRight _ (K.mem_reversed.mpr hb))
    by_cases hFirst : w = P.pt e.1
    · rw [hFirst]
      exact hEndpoint e.1 (Or.inl rfl)
    by_cases hSecond : w = P.pt e.2
    · rw [hSecond]
      exact hEndpoint e.2 (Or.inr rfl)
    have hOpen := mem_openSegment_of_ne_left_right (Ne.symm hFirst) (Ne.symm hSecond) hSeg
    have hOpen' : w ∈ openSegment ℝ (P.pt e.2) (P.pt e.1) := by rw [openSegment_symm]; exact hOpen
    have hReversed : (e.2,e.1) ∈ K.reversed.edges := K.mem_reversed.mpr (show (e.1,e.2) ∈ K.edges from he)
    exact K.filled_locally_convex_at_open_edge hX he hOpen (hIsolated e he w hOpen)
      (hLeft e he w hOpen) hNonzero (hRight _ hReversed w hOpen')
  · have hValue : K.winding P w ≠ 0 := hw.resolve_left hTrace
    obtain ⟨ρ,hρ,hAround⟩ := Metric.mem_nhds_iff.mp (K.winding_near_off_support hX hTrace)
    have hInside : Metric.ball w ρ ⊆ K.filled P := fun x hx => Or.inr ((hAround hx).trans_ne hValue)
    exact ⟨ρ,hρ,(Set.inter_eq_left.mpr hInside).symm ▸ point_ball_convex w ρ⟩

end

end ConvexLean.PolygonVisibility.PolygonWinding
