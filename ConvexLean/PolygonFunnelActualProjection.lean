import ConvexLean.PolygonFunnelActualCap
import ConvexLean.PolygonFunnelExplicitProjection

/-! A genuine shortest funnel arm has an orientation-preserving chart in
which its vertices have increasing abscissae. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence

open scoped List
open PolygonWinding

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {root : Fin n}

private theorem projection_between_triangle_extremes {a b c d : Point}
    (hAB : (directionChart d a).1 ≤ (directionChart d b).1)
    (hBC : (directionChart d b).1 ≤ (directionChart d c).1) {w : Point}
    (hw : w ∈ Projection.triangle a c b) :
    (directionChart d a).1 ≤ (directionChart d w).1 ∧ (directionChart d w).1 ≤ (directionChart d c).1 := by
  let S := {x : Point | (directionChart d a).1 ≤ (directionChart d x).1 ∧
    (directionChart d x).1 ≤ (directionChart d c).1}
  have hConvex : Convex ℝ S := by
    intro x hx y hy u v hu hv hSum
    have hx' : (directionChart d a).1 ≤ (directionChart d x).1 ∧
        (directionChart d x).1 ≤ (directionChart d c).1 := hx
    have hy' : (directionChart d a).1 ≤ (directionChart d y).1 ∧
        (directionChart d y).1 ≤ (directionChart d c).1 := hy
    have hAffine : (directionChart d (u • x+v • y)).1 =
        u*(directionChart d x).1+v*(directionChart d y).1 := by
      unfold directionChart
      change d.1*(u*x.1+v*y.1)+d.2*(u*x.2+v*y.2) = _
      ring
    change (directionChart d a).1 ≤ (directionChart d (u • x+v • y)).1 ∧
      (directionChart d (u • x+v • y)).1 ≤ (directionChart d c).1
    rw [hAffine]
    constructor
    · calc
        _ = u*(directionChart d a).1+v*(directionChart d a).1 := by rw [← add_mul,hSum,one_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx'.1 hu) (mul_le_mul_of_nonneg_left hy'.1 hv)
    · calc
        _ ≤ u*(directionChart d c).1+v*(directionChart d c).1 :=
          add_le_add (mul_le_mul_of_nonneg_left hx'.2 hu) (mul_le_mul_of_nonneg_left hy'.2 hv)
        _ = _ := by rw [← add_mul,hSum,one_mul]
  have hVertices : ({a,c,b} : Set Point) ⊆ S := by
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨le_rfl,hAB.trans hBC⟩
    · exact ⟨hAB.trans hBC,le_rfl⟩
    · exact ⟨hAB,hBC⟩
  exact convexHull_min hVertices hConvex hw

private theorem arm_last_member {F : RootPaths P R root} {p q : Fin n}
    (B : FunnelBoundary F p q) : B.leftArm.getLast? = some p := by
  have hLast {a b : Fin n} {path : List (Fin n)}
      (h : VertexWalk P R a b path) : (a :: path).getLast? = some b := by
    induction h with
    | nil => rfl
    | cons _ _ ih => simpa only [List.getLast?_cons_cons] using ih
  exact hLast (F.suffix_from_cusp B.left_path)

private theorem not_terminal_of_middle {xs : List (Fin n)} (hDistinct : xs.Nodup) {p a v b : Fin n}
    (hLast : xs.getLast? = some p) (hTrip : [a,v,b] <:+: xs) : v ≠ p := by
  obtain ⟨pre,post,hEq⟩ := hTrip
  have hSplit : xs = (pre ++ [a,v]) ++ b :: post := by simpa [List.append_assoc] using hEq.symm
  have hEnd : (b :: post).getLast? = some p := by
    rw [hSplit,List.getLast?_append_of_ne_nil _ (by simp)] at hLast
    exact hLast
  rw [hSplit] at hDistinct
  have hDiff := (List.nodup_append.mp hDistinct).2.2
  exact hDiff v (by simp) p (List.mem_of_getLast? hEnd)

private theorem support_of_cycle_member {cycle : List (Fin n)} (hSimple : cycle.Nodup)
    (hLength : 2 ≤ cycle.length) {v : Fin n} (hv : v ∈ cycle) :
    P.pt v ∈ (Trace.ofCycle cycle hSimple hLength).support P := by
  obtain ⟨i,hi,hEq⟩ := List.mem_iff_getElem.mp hv
  let j : Fin cycle.length := ⟨i,hi⟩
  let e := (cycle[j.val],cycle[(finRotate _ j).val])
  have he : e ∈ (Trace.ofCycle cycle hSimple hLength).edges :=
    (Trace.mem_ofCycle_edges hSimple hLength).mpr ⟨j,rfl⟩
  exact ⟨e,he,by rw [← hEq]; exact left_mem_segment ℝ _ _⟩

/-- The real left arm admits a strictly ordered projection, obtained from
the triangle of the cusp and the two portal endpoints. -/
theorem _root_.ConvexLean.PolygonVisibility.ParentJournal.FunnelBoundary.left_arm_ordered_chart
    {F : RootPaths P R root} {p q : Fin n}
    (B : FunnelBoundary F p q) (S : PolygonSides P R) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun u => (P.pt u).1) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    (hExterior : IsPreconnected Rᶜ) (hFar : ∃ x ∉ R, ∀ u, x.1 < (P.pt u).1)
    {value : ℤ} (hValue : ∀ e ∈ B.trace.edges, B.trace.LeftEdgeWinding P e value) (hNonzero : value ≠ 0)
    (hTriangle : 0 < orient (P.pt B.cusp) (P.pt p) (P.pt q)) :
    ∃ d : Point, d ≠ (0,0) ∧ B.leftArm.Pairwise fun a b =>
      (directionChart d (P.pt a)).1 < (directionChart d (P.pt b)).1 := by
  have hSwap : orient (P.pt B.cusp) (P.pt q) (P.pt p) ≠ 0 := by
    rw [orient_swap_last]
    exact neg_ne_zero.mpr hTriangle.ne'
  obtain ⟨d,hD,hUnique,hCuspQ,hQP⟩ := exists_generic_projection_order P hX hSwap
  let Q := projectInput P d hD
  have hUni : Function.Injective fun u => (Q.pt u).1 := hUnique
  have hNodup : B.leftArm.Nodup := (List.nodup_append.mp B.cycleVertices_nodup).1
  have hHull := B.trace_subset_terminal_triangle S hGP hX hLeft hCompact hExterior hFar hValue
    hNonzero hTriangle.ne'
  have hBounds (v : Fin n) (hv : v ∈ B.leftArm) :
      (Q.pt B.cusp).1 ≤ (Q.pt v).1 ∧ (Q.pt v).1 ≤ (Q.pt p).1 := by
    have hCycle := List.mem_append_left (B.v :: B.right).reverse hv
    have hIn : P.pt v ∈ B.trace.support P := support_of_cycle_member B.cycleVertices_nodup _ hCycle
    exact projection_between_triangle_extremes hCuspQ.le hQP.le (hHull hIn)
  have hFirst : (Q.pt B.cusp).1 < (Q.pt B.u).1 := by
    have hu : B.u ∈ B.leftArm := List.mem_cons_of_mem _ List.mem_cons_self
    have hDistinct := (List.nodup_cons.mp (show (B.cusp :: B.u :: B.left).Nodup from hNodup)).1
    apply lt_of_le_of_ne (hBounds B.u hu).1
    intro h
    exact hDistinct (by rw [hUni h]; exact List.mem_cons_self)
  by_cases hEmpty : B.left = []
  · refine ⟨d,hD,?_⟩
    change (B.cusp :: B.u :: B.left).Pairwise fun a b => (Q.pt a).1 < (Q.pt b).1
    simpa [hEmpty] using hFirst
  have hLength : 3 ≤ B.leftArm.length := by
    change 3 ≤ (B.cusp :: B.u :: B.left).length
    have hPositive := List.length_pos_iff.mpr hEmpty
    simp only [List.length_cons]
    omega
  let cap := B.leftCap ((by decide : 2 ≤ 3).trans hLength)
  obtain ⟨_,hCap⟩ := B.leftCap_filled_geometry S hGP hX hLeft hCompact hExterior hFar hValue hNonzero
    hTriangle hLength
  have hCapSimple := List.nodup_reverse.mpr hNodup
  have hCapLen : 2 ≤ B.leftArm.reverse.length := by simp only [List.length_reverse]; omega
  have hLast := arm_last_member B
  have hpCap : P.pt p ∈ cap.filled P :=
    Or.inl (support_of_cycle_member hCapSimple hCapLen (List.mem_reverse.mpr (List.mem_of_getLast? hLast)))
  have hScale : 0 < d.1^2+d.2^2 := by
    rcases eq_or_ne d.1 0 with h | h
    · have hY : d.2 ≠ 0 := fun hz => hD (Prod.ext h hz)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hY)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  have hProjected (a b c : Fin n) :
      orient (Q.pt a) (Q.pt b) (Q.pt c) = (d.1^2+d.2^2)*orient (P.pt a) (P.pt b) (P.pt c) :=
    orient_directionChart d _ _ _
  have hTurn (a v b : Fin n) (hTrip : [a,v,b] <:+: B.leftArm) : orient (Q.pt a) (Q.pt v) (Q.pt b) < 0 := by
    have hLocal := hNodup.sublist hTrip.sublist
    have hav : a ≠ v := fun h => (List.nodup_cons.mp hLocal).1 (by simp [h])
    have hab : a ≠ b := fun h => (List.nodup_cons.mp hLocal).1 (by simp [h])
    have hvb : v ≠ b := fun h => (List.nodup_cons.mp (List.nodup_cons.mp hLocal).2).1 (by simp [h])
    have hNonpos := B.left_arm_turn_nonpositive S hGP hX hLeft hCompact hExterior hFar hValue hNonzero hTrip
    rw [hProjected]
    exact mul_neg_of_pos_of_neg hScale (lt_of_le_of_ne hNonpos (hGP a v b hav hab hvb))
  have hSupporting (a v : Fin n) (hPair : [a,v] <:+: B.leftArm) :
      orient (Q.pt a) (Q.pt v) (Q.pt p) ≤ 0 := by
    have hReverse : [v,a] <:+: B.leftArm.reverse := reverse_pair_infix
      (xs := B.leftArm.reverse) (by simpa only [List.reverse_reverse] using hPair)
    have hEdge : (v,a) ∈ cap.edges := Trace.ofCycle_edge_of_infix hCapSimple hCapLen hReverse
    have hSupport := hCap _ hEdge _ hpCap
    rw [orient_swap (P.pt v) (P.pt a)] at hSupport
    rw [hProjected]
    exact mul_nonpos_of_nonneg_of_nonpos hScale.le (neg_nonneg.mp hSupport)
  have hBelow (a v b : Fin n) (h : [a,v,b] <:+: B.leftArm) : (Q.pt v).1 < (Q.pt p).1 :=
    lt_of_le_of_ne (hBounds v (h.subset (by simp))).2 (fun hEq => not_terminal_of_middle hNodup hLast h (hUni hEq))
  exact ⟨d,hD,strictly_ordered_of_supporting_right_turns Q hUni hFirst hTurn hSupporting hBelow⟩

/-- A fixed chart computed directly from the cusp and the two endpoints. -/
def _root_.ConvexLean.PolygonVisibility.ParentJournal.FunnelBoundary.leftArmDirection
    {F : RootPaths P R root} {p q : Fin n} (B : FunnelBoundary F p q) : Point :=
  terminalDirection (P.pt B.cusp) (P.pt q) (P.pt p)

/-- The explicit terminal chart orders the actual left arm, without
searching over possible directions or testing all vertices. -/
theorem _root_.ConvexLean.PolygonVisibility.ParentJournal.FunnelBoundary.explicit_left_arm_order
    {F : RootPaths P R root} {p q : Fin n}
    (B : FunnelBoundary F p q) (S : PolygonSides P R) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun u => (P.pt u).1) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    (hExterior : IsPreconnected Rᶜ) (hFar : ∃ x ∉ R, ∀ u, x.1 < (P.pt u).1)
    {value : ℤ} (hValue : ∀ e ∈ B.trace.edges, B.trace.LeftEdgeWinding P e value) (hNonzero : value ≠ 0)
    (hTriangle : 0 < orient (P.pt B.cusp) (P.pt p) (P.pt q)) :
    B.leftArmDirection ≠ (0,0) ∧ B.leftArm.Pairwise fun a b =>
      (directionChart B.leftArmDirection (P.pt a)).1 < (directionChart B.leftArmDirection (P.pt b)).1 := by
  let d := B.leftArmDirection
  have hSwap : orient (P.pt B.cusp) (P.pt q) (P.pt p) ≠ 0 := by
    rw [orient_swap_last]
    exact neg_ne_zero.mpr hTriangle.ne'
  have ⟨hMiddle,hLast⟩ := terminalDirection_values hSwap
  change (directionChart d (P.pt q)).1-(directionChart d (P.pt B.cusp)).1 = 1 at hMiddle
  change (directionChart d (P.pt p)).1-(directionChart d (P.pt B.cusp)).1 = 2 at hLast
  have hD : d ≠ (0,0) := by intro h; simp [h,directionChart] at hMiddle
  let Q := projectInput P d hD
  have hCuspQ : (Q.pt B.cusp).1 < (Q.pt q).1 := by
    change (directionChart d (P.pt B.cusp)).1 < (directionChart d (P.pt q)).1
    exact sub_pos.mp (by rw [hMiddle]; norm_num)
  have hQP : (Q.pt q).1 < (Q.pt p).1 := by
    change (directionChart d (P.pt q)).1 < (directionChart d (P.pt p)).1
    linarith only [hMiddle,hLast]
  have hNodup : B.leftArm.Nodup := (List.nodup_append.mp B.cycleVertices_nodup).1
  have hHull := B.trace_subset_terminal_triangle S hGP hX hLeft hCompact hExterior hFar hValue
    hNonzero hTriangle.ne'
  have hBounds (v : Fin n) (hv : v ∈ B.leftArm) :
      (v ≠ B.cusp → (Q.pt B.cusp).1 < (Q.pt v).1) ∧ (v ≠ p → (Q.pt v).1 < (Q.pt p).1) := by
    have hCycle := List.mem_append_left (B.v :: B.right).reverse hv
    have hIn : P.pt v ∈ B.trace.support P := support_of_cycle_member B.cycleVertices_nodup _ hCycle
    obtain ⟨hLow,hHigh⟩ := chart_triangle_strict_bounds hTriangle hCuspQ hQP (hHull hIn)
    exact ⟨fun h => hLow (fun he => h (P.distinct he)),fun h => hHigh (fun he => h (P.distinct he))⟩
  have hFirst : (Q.pt B.cusp).1 < (Q.pt B.u).1 := by
    have hu : B.u ∈ B.leftArm := List.mem_cons_of_mem _ List.mem_cons_self
    have hDistinct := (List.nodup_cons.mp (show (B.cusp :: B.u :: B.left).Nodup from hNodup)).1
    exact (hBounds B.u hu).1 (fun he => hDistinct (by rw [← he]; exact List.mem_cons_self))
  by_cases hEmpty : B.left = []
  · refine ⟨hD,?_⟩
    change (B.cusp :: B.u :: B.left).Pairwise fun a b => (Q.pt a).1 < (Q.pt b).1
    simpa [hEmpty] using hFirst
  have hLength : 3 ≤ B.leftArm.length := by
    change 3 ≤ (B.cusp :: B.u :: B.left).length
    have hPositive := List.length_pos_iff.mpr hEmpty
    simp only [List.length_cons]
    omega
  let cap := B.leftCap ((by decide : 2 ≤ 3).trans hLength)
  obtain ⟨_,hCap⟩ := B.leftCap_filled_geometry S hGP hX hLeft hCompact hExterior hFar hValue hNonzero
    hTriangle hLength
  have hCapSimple := List.nodup_reverse.mpr hNodup
  have hCapLen : 2 ≤ B.leftArm.reverse.length := by simp only [List.length_reverse]; omega
  have hLastArm := arm_last_member B
  have hLastReverse : B.leftArm.reverse.getLast? = some B.cusp := by
    simp only [List.getLast?_reverse,FunnelBoundary.leftArm,List.head?_cons]
  have hpCap : P.pt p ∈ cap.filled P :=
    Or.inl (support_of_cycle_member hCapSimple hCapLen (List.mem_reverse.mpr (List.mem_of_getLast? hLastArm)))
  have haCap : P.pt B.cusp ∈ cap.filled P :=
    Or.inl (support_of_cycle_member hCapSimple hCapLen (List.mem_of_getLast? hLastReverse))
  have hScale : 0 < d.1^2+d.2^2 := by
    rcases eq_or_ne d.1 0 with h | h
    · have hY : d.2 ≠ 0 := fun hz => hD (Prod.ext h hz)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hY)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  have hProjected (a b c : Fin n) :
      orient (Q.pt a) (Q.pt b) (Q.pt c) = (d.1^2+d.2^2)*orient (P.pt a) (P.pt b) (P.pt c) :=
    orient_directionChart d _ _ _
  have hTurn (a v b : Fin n) (hTrip : [a,v,b] <:+: B.leftArm) : orient (Q.pt a) (Q.pt v) (Q.pt b) < 0 := by
    have hLocal := hNodup.sublist hTrip.sublist
    have hav : a ≠ v := fun h => (List.nodup_cons.mp hLocal).1 (by simp [h])
    have hab : a ≠ b := fun h => (List.nodup_cons.mp hLocal).1 (by simp [h])
    have hvb : v ≠ b := fun h => (List.nodup_cons.mp (List.nodup_cons.mp hLocal).2).1 (by simp [h])
    have hNonpos := B.left_arm_turn_nonpositive S hGP hX hLeft hCompact hExterior hFar hValue hNonzero hTrip
    rw [hProjected]
    exact mul_neg_of_pos_of_neg hScale (lt_of_le_of_ne hNonpos (hGP a v b hav hab hvb))
  have hSupporting (terminal : Fin n) (hTerminal : P.pt terminal ∈ cap.filled P)
      (a v : Fin n) (hPair : [a,v] <:+: B.leftArm) : orient (Q.pt a) (Q.pt v) (Q.pt terminal) ≤ 0 := by
    have hReverse : [v,a] <:+: B.leftArm.reverse := reverse_pair_infix
      (xs := B.leftArm.reverse) (by simpa only [List.reverse_reverse] using hPair)
    have hEdge : (v,a) ∈ cap.edges := Trace.ofCycle_edge_of_infix hCapSimple hCapLen hReverse
    have hSupport := hCap _ hEdge _ hTerminal
    rw [orient_swap (P.pt v) (P.pt a)] at hSupport
    rw [hProjected]
    exact mul_nonpos_of_nonneg_of_nonpos hScale.le (neg_nonneg.mp hSupport)
  have hBetween (a v b : Fin n) (h : [a,v,b] <:+: B.leftArm) :
      (Q.pt B.cusp).1 < (Q.pt v).1 ∧ (Q.pt v).1 < (Q.pt p).1 := by
    have hReverse : [b,v,a] <:+: B.leftArm.reverse := reverse_triple_infix
      (xs := B.leftArm.reverse) (by simpa only [List.reverse_reverse] using h)
    obtain ⟨hLow,hHigh⟩ := hBounds v (h.subset (by simp))
    exact ⟨hLow (not_terminal_of_middle hCapSimple hLastReverse hReverse),
      hHigh (not_terminal_of_middle hNodup hLastArm h)⟩
  exact ⟨hD,strictly_ordered_of_strict_endpoint_support Q hFirst hTurn
    (hSupporting B.cusp haCap) (hSupporting p hpCap) hBetween⟩

end

end ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence
