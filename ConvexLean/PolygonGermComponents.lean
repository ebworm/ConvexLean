import ConvexLean.PolygonOrientedTrace

/-! Local left-side neighborhoods of one trace edge enter a single connected
component of the corresponding open region. -/

namespace ConvexLean.PolygonVisibility.PolygonWinding

open scoped Topology

noncomputable section

variable {n : ℕ} {P : Input n}

def leftCap (a b z : Point) (r : ℝ) : Set Point :=
  Metric.ball z r ∩ {w | 0 < orient a b w}

theorem leftCap_preconnected (a b z : Point) (r : ℝ) : IsPreconnected (leftCap a b z r) :=
  ((point_ball_convex z r).inter (convex_strict_orientation a b)).isPreconnected

def leftGerm (a b z : Point) (U : Set Point) : Prop :=
  ∀ᶠ w in 𝓝 z, 0 < orient a b w → w ∈ U

theorem leftGerm_iff_cap {a b z : Point} {U : Set Point} :
    leftGerm a b z U ↔ ∃ r > (0 : ℝ), leftCap a b z r ⊆ U := by
  constructor
  · intro h
    obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp h
    exact ⟨r,hr,fun w hw => hBall hw.1 hw.2⟩
  · rintro ⟨r,hr,hBall⟩
    exact (show ∀ᶠ w in 𝓝 z, w ∈ Metric.ball z r from Metric.ball_mem_nhds z hr).mono
      fun w hw hPos => hBall ⟨hw,hPos⟩

theorem leftGerm_isOpen (a b : Point) (U : Set Point) : IsOpen {z | leftGerm a b z U} :=
  isOpen_iff_mem_nhds.mpr fun z hz => (show leftGerm a b z U from hz).eventually_nhds

private theorem exists_left_orientation {a b z : Point} (hD : b.1 ≠ a.1)
    (hz : orient a b z = 0) : ∃ y, 0 < orient a b y := by
  let y : Point := (z.1,z.2+(b.1-a.1))
  have h : orient a b y = (b.1-a.1)*(b.1-a.1) := by
    rw [orient_vertical_move hz (show y.1 = z.1 from rfl)]
    dsimp [y]
    ring
  exact ⟨y,by rw [h]; exact mul_self_pos.mpr (sub_ne_zero.mpr hD)⟩

theorem leftCap_nonempty {a b z : Point} (hD : b.1 ≠ a.1) (hz : orient a b z = 0)
    {r : ℝ} (hr : 0 < r) : (leftCap a b z r).Nonempty := by
  obtain ⟨y,hy⟩ := exists_left_orientation hD hz
  obtain ⟨w,hw,hPos⟩ := left_halfball_reaches hz hy (Metric.ball_mem_nhds z hr)
  exact ⟨w,hw,hPos⟩

theorem leftGerm_component_at {a b z : Point} {U : Set Point} (hD : b.1 ≠ a.1)
    (hz : orient a b z = 0) (hU : leftGerm a b z U) :
    ∃ x ∈ U, leftGerm a b z (connectedComponentIn U x) := by
  obtain ⟨r,hr,hCap⟩ := leftGerm_iff_cap.mp hU
  obtain ⟨x,hx⟩ := leftCap_nonempty hD hz hr
  exact ⟨x,hCap hx,leftGerm_iff_cap.mpr ⟨r,hr,
    (leftCap_preconnected a b z r).subset_connectedComponentIn hx hCap⟩⟩

theorem leftGerm_component_along_edge {a b : Point} {U : Set Point} {c : Point}
    (hD : b.1 ≠ a.1) (hU : ∀ z ∈ openSegment ℝ a b, leftGerm a b z U)
    {z : Point} (hz : z ∈ openSegment ℝ a b)
    (hAt : leftGerm a b z (connectedComponentIn U c)) :
    ∀ w ∈ openSegment ℝ a b, leftGerm a b w (connectedComponentIn U c) := by
  let C := connectedComponentIn U c
  let A := {v | leftGerm a b v C}
  let B := {v | leftGerm a b v Cᶜ}
  have hEither (v : Point) (hv : v ∈ openSegment ℝ a b) : v ∈ A ∨ v ∈ B := by
    obtain ⟨r,hr,hCap⟩ := leftGerm_iff_cap.mp (hU v hv)
    by_cases hMeet : ∃ x ∈ leftCap a b v r, x ∈ C
    · obtain ⟨x,hx,hC⟩ := hMeet
      have hEq := connectedComponentIn_eq hC
      refine Or.inl (leftGerm_iff_cap.mpr ⟨r,hr,?_⟩)
      change leftCap a b v r ⊆ connectedComponentIn U c
      rw [hEq]
      exact (leftCap_preconnected a b v r).subset_connectedComponentIn hx hCap
    · exact Or.inr (leftGerm_iff_cap.mpr ⟨r,hr,fun x hx hC => hMeet ⟨x,hx,hC⟩⟩)
  intro w hw
  by_contra hBad
  have hBW := (hEither w hw).resolve_left hBad
  obtain ⟨v,hv,hA,hB⟩ := (convex_openSegment (𝕜 := ℝ) a b).isPreconnected
    A B (leftGerm_isOpen a b C) (leftGerm_isOpen a b Cᶜ) hEither ⟨z,hz,hAt⟩ ⟨w,hw,hBW⟩
  have hLine := segment_collinear (openSegment_subset_segment ℝ _ _ hv)
  obtain ⟨x,hx⟩ := exists_left_orientation hD hLine
  obtain ⟨y,hy,hPos⟩ := left_halfball_reaches hLine hx (Filter.inter_mem hA hB)
  exact hy.2 hPos (hy.1 hPos)

theorem leftGerm_meets_corner_incoming {a v b : Point} {U : Set Point} (hD : v.1 ≠ a.1)
    {r : ℝ} {z : Point} (hz : z ∈ openSegment ℝ a v) (hNear : z ∈ Metric.ball v r)
    (hAt : leftGerm a v z U) : ∃ x ∈ leftCornerWedge a v b r, x ∈ U := by
  have hLine := segment_collinear (openSegment_subset_segment ℝ _ _ hz)
  obtain ⟨y,hy⟩ := exists_left_orientation hD hLine
  have hN := Filter.inter_mem (Metric.isOpen_ball.mem_nhds hNear) hAt
  by_cases hTurn : 0 < orient a v b
  · have hOther : 0 < orient v b z := by
      obtain ⟨s,t,hs,_,hSum,rfl⟩ := hz
      have h0 : orient v b v = 0 := by simp [orient]
      rw [orientation_combination _ _ _ _ hSum,h0,mul_zero,add_zero,← orient_cycle a v b]
      exact mul_pos hs hTurn
    have hCont : Continuous (orient v b) := by unfold orient; fun_prop
    have hO := (isOpen_lt (continuous_const (y := (0 : ℝ))) hCont).mem_nhds
      (show z ∈ {x : Point | 0 < orient v b x} from hOther)
    obtain ⟨x,hx,hPos⟩ := left_halfball_reaches hLine hy (Filter.inter_mem hN hO)
    refine ⟨x,?_,hx.1.2 hPos⟩
    rw [leftCornerWedge,ite_eq_left hTurn]
    exact ⟨hx.1.1,hPos,hx.2⟩
  · obtain ⟨x,hx,hPos⟩ := left_halfball_reaches hLine hy hN
    refine ⟨x,?_,hx.2 hPos⟩
    rw [leftCornerWedge,ite_eq_right hTurn]
    exact ⟨hx.1,Or.inl hPos⟩

theorem leftGerm_meets_corner_outgoing {a v b : Point} {U : Set Point} (hD : b.1 ≠ v.1)
    {r : ℝ} {z : Point} (hz : z ∈ openSegment ℝ v b) (hNear : z ∈ Metric.ball v r)
    (hAt : leftGerm v b z U) : ∃ x ∈ leftCornerWedge a v b r, x ∈ U := by
  have hLine := segment_collinear (openSegment_subset_segment ℝ _ _ hz)
  obtain ⟨y,hy⟩ := exists_left_orientation hD hLine
  have hN := Filter.inter_mem (Metric.isOpen_ball.mem_nhds hNear) hAt
  by_cases hTurn : 0 < orient a v b
  · have hOther : 0 < orient a v z := by
      obtain ⟨s,t,_,ht,hSum,rfl⟩ := hz
      have h0 : orient a v v = 0 := by simp [orient,mul_comm]
      rw [orientation_combination _ _ _ _ hSum,h0,mul_zero,zero_add]
      exact mul_pos ht hTurn
    have hCont : Continuous (orient a v) := by unfold orient; fun_prop
    have hO := (isOpen_lt (continuous_const (y := (0 : ℝ))) hCont).mem_nhds
      (show z ∈ {x : Point | 0 < orient a v x} from hOther)
    obtain ⟨x,hx,hPos⟩ := left_halfball_reaches hLine hy (Filter.inter_mem hN hO)
    refine ⟨x,?_,hx.1.2 hPos⟩
    rw [leftCornerWedge,ite_eq_left hTurn]
    exact ⟨hx.1.1,hx.2,hPos⟩
  · obtain ⟨x,hx,hPos⟩ := left_halfball_reaches hLine hy hN
    refine ⟨x,?_,hx.2 hPos⟩
    rw [leftCornerWedge,ite_eq_right hTurn]
    exact ⟨hx.1,Or.inr hPos⟩

end

end ConvexLean.PolygonVisibility.PolygonWinding
