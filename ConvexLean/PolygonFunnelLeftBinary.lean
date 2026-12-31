import ConvexLean.PolygonFunnelActualProjection

/-! Compute the internal left-arm predecessor with a constant-size chart
and the logarithmic rank search. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence

open scoped List Topology
open BalancedStatus (Balanced size)
open MeetingTree (Tree)
open Cost (Counted)
open PolygonWinding

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {root : Fin n}

/-- The executable test computes projected abscissae and uses the
orientation sign in the original coordinates. -/
def chartedArmTest (P : Input n) (dir target : Point) (e : Fin n × Fin n) : Bool :=
  decide ((directionChart dir (P.pt e.1)).1 ≤ (directionChart dir target).1) &&
    orientationPivotTest P target e

/-- Query an internal tangent rank against the left arm's constant-size
terminal chart. -/
def leftArmRank {F : RootPaths P R root} {p q : Fin n} (B : FunnelBoundary F p q)
    (target : Fin n) (chain : Tree n) : Counted ℕ :=
  let result := pivotRank (chartedArmTest P B.leftArmDirection (P.pt target)) 32 chain
  ⟨result.out,result.steps+32⟩

/-- The nonzero inward side at the portal determines the positive
orientation of the terminal triangle. -/
theorem _root_.ConvexLean.PolygonVisibility.ParentJournal.FunnelBoundary.terminal_turn_positive
    {F : RootPaths P R root} {p q : Fin n} (B : FunnelBoundary F p q) (S : PolygonSides P R)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun u => (P.pt u).1)
    (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R) (hExterior : IsPreconnected Rᶜ)
    (hFar : ∃ x ∉ R, ∀ u, x.1 < (P.pt u).1)
    {value : ℤ} (hValue : ∀ e ∈ B.trace.edges, B.trace.LeftEdgeWinding P e value) (hNonzero : value ≠ 0)
    (hTerminal : orient (P.pt B.cusp) (P.pt p) (P.pt q) ≠ 0) :
    0 < orient (P.pt B.cusp) (P.pt p) (P.pt q) := by
  let A := P.pt p
  let C := P.pt B.cusp
  let D := P.pt q
  by_contra! hTurn
  have hNeg := lt_of_le_of_ne hTurn hTerminal
  have hSwap : 0 < orient D A C := by
    rw [orient_swap D A C,← orient_cycle C A D]
    exact neg_pos.mpr hNeg
  have hHull := B.trace_subset_terminal_triangle S hGP hX hLeft hCompact hExterior hFar
    hValue hNonzero hTerminal
  have hTri : Projection.triangle C A D = Projection.triangle D A C := by
    calc
      _ = Projection.triangle A D C := Projection.triangle_rotate C A D
      _ = _ := by unfold Projection.triangle; rw [Set.insert_comm]
  have hBound (w : Point) (hw : w ∈ B.trace.support P) : orient A D w ≤ 0 := by
    have hIn := hHull hw
    change w ∈ Projection.triangle C A D at hIn
    rw [hTri] at hIn
    have hNonneg := ((Projection.mem_triangle_iff hSwap).mp hIn).1
    rw [orient_swap D A] at hNonneg
    exact neg_nonneg.mp hNonneg
  let z := (1/2 : ℝ) • A+(1/2 : ℝ) • D
  have hz : z ∈ openSegment ℝ A D := ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
  have hOn := segment_collinear (openSegment_subset_segment ℝ _ _ hz)
  let y := (2 : ℝ) • A-C
  have hY : 0 < orient A D y := by
    have hEq : orient A D y = -orient A D C := by unfold y orient; dsimp; ring
    rw [hEq,← orient_cycle C A D]
    exact neg_pos.mpr hNeg
  obtain ⟨r,hr,hGerm⟩ := hValue _ B.portal_mem_trace z hz
  obtain ⟨w,hw,hPos⟩ := left_halfball_reaches hOn hY (Metric.ball_mem_nhds z hr)
  let d : Point := (A.2-D.2,D.1-A.1)
  have hProj (x : Point) : d.1*x.1+d.2*x.2-(d.1*A.1+d.2*A.2) = orient A D x := by
    unfold d orient
    dsimp
    ring
  have hMax : ∀ x ∈ B.trace.support P, d.1*x.1+d.2*x.2 ≤ d.1*A.1+d.2*A.2 := by
    intro x hx
    linarith only [hProj x,hBound x hx]
  have hAbove : d.1*A.1+d.2*A.2 < d.1*w.1+d.2*w.2 := by linarith only [hProj w,hPos]
  exact hNonzero ((hGerm w hw hPos).symm.trans (B.trace.winding_zero_beyond_support hX d hMax hAbove))

/-- On the internal left-arm branch the executable rank query returns
the chosen geodesic parent. No ordered chart or query-ahead assumption
is supplied to the algorithm. -/
theorem leftArmRank_actual_verified {F : RootPaths P R root} {p q : Fin n} (B : FunnelBoundary F p q)
    (S : PolygonSides P R) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun u => (P.pt u).1) (hLeft : S.LeftNeighborhood)
    (hCompact : IsCompact R) (hExterior : IsPreconnected Rᶜ) (hFar : ∃ x ∉ R, ∀ u, x.1 < (P.pt u).1)
    (split : PortalSplit R (P.pt p) (P.pt q)) (hRoot : P.pt root ∈ split.near)
    (hConnected : IsPreconnected (split.far \ segment ℝ (P.pt p) (P.pt q)))
    (hAnchor : ∃ z ∈ split.far \ segment ℝ (P.pt p) (P.pt q), z ∈ frontier R)
    {t a v b : Fin n} (hCell : Projection.triangle (P.pt p) (P.pt q) (P.pt t) ⊆ split.far)
    (hSign : orient (P.pt p) (P.pt q) (P.pt t) < 0)
    (hTerminal : orient (P.pt B.cusp) (P.pt p) (P.pt q) ≠ 0)
    {cacheInput : Input n} {chain : Tree n} (hBalanced : Balanced cacheInput chain) (hChain : chain.lines = B.leftArm)
    {pre post : List (Fin n)} (hList : chain.lines = pre ++ a :: v :: b :: post)
    (hParent : F.paths t = F.paths v ++ [t])
    {z : Point} (hPortal : z ∈ openSegment ℝ (P.pt p) (P.pt q))
    (hCross : z ∈ openSegment ℝ (P.pt v) (P.pt t)) :
    let answer := leftArmRank B t chain
    answer.out = pre.length+1 ∧ (chain.lines.drop answer.out).head? = some v ∧
      answer.steps ≤ 80*(2*(size chain).log2+1)+40 := by
  obtain ⟨value,hNonzero,hWinding⟩ := B.left_winding_of_right_triangle S hGP hX hLeft hCompact
    hExterior hFar split hRoot hConnected hAnchor hCell hSign
  have hTri := B.terminal_turn_positive S hGP hX hLeft hCompact hExterior hFar hWinding hNonzero hTerminal
  obtain ⟨hDir,hOrder⟩ := B.explicit_left_arm_order S hGP hX hLeft hCompact hExterior hFar hWinding hNonzero hTri
  have hTrip : [a,v,b] <:+: B.leftArm := ⟨pre,post,by rw [← hChain,hList]; simp⟩
  obtain ⟨hIn,hOut⟩ := B.left_arm_actual_tangent_signs S hGP hX hLeft hCompact hExterior hFar
    split hRoot hConnected hAnchor hCell hSign hTrip hParent hPortal hCross
  have hTurns (u w x : Fin n) (h : [u,w,x] <:+: chain.lines) :
      orient (P.pt u) (P.pt w) (P.pt x) ≤ 0 := B.left_arm_turn_nonpositive S hGP hX hLeft hCompact
    hExterior hFar hWinding hNonzero (by rw [hChain] at h; exact h)
  have hSame : maskedOrientationPivotTest (projectInput P B.leftArmDirection hDir)
      (directionChart B.leftArmDirection (P.pt t)) = chartedArmTest P B.leftArmDirection (P.pt t) := by
    funext edge
    unfold maskedOrientationPivotTest chartedArmTest
    rw [orientationPivotTest_projectInput]
    rfl
  have hQuery := masked_tangent_pivot_verified P hBalanced B.leftArmDirection (P.pt t) hDir 32
    (hChain.symm ▸ hOrder) hTurns hList hIn hOut
  rw [hSame] at hQuery
  obtain ⟨hRank,hFound,hSteps⟩ := hQuery
  exact ⟨hRank,hFound,by change (pivotRank _ 32 chain).steps+32 ≤ _; simpa using Nat.add_le_add_right hSteps 32⟩

end

end ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence
