import ConvexLean.PolygonMonotoneSweep
import ConvexLean.PolygonVerticalContact

/-! A sweep event with a descending interior ray has a genuine lower helper edge. -/

namespace ConvexLean.PolygonVisibility.MonotoneStatus

open scoped Topology
noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {S : PolygonSides P R}

theorem query_event_down_inside (B : S.CyclicBoundary) (hLeft : S.LeftNeighborhood)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1) (v : Fin n)
    (hEvent : monotoneVertexKind P B.next v = .split ∨ monotoneVertexKind P B.next v = .merge ∨
      monotoneVertexKind P B.next v = .queryLower) :
    ∃ ε > 0, ∀ d, 0 < d → d < ε → ((P.pt v).1, (P.pt v).2 - d) ∈ interior R := by
  let p := P.pt (B.next.symm v)
  let q := P.pt (B.next v)
  let a := P.pt v
  obtain ⟨r, hr, hFill⟩ := S.vertex_filled_ball hLeft hGP (B.incoming v) (B.outgoing v)
    (B.distinctNeighbors v) (B.incident v)
  let near (z : Point) : Prop := if 0 < orient p a q then
    0 < orient p a z ∧ 0 < orient a q z else 0 < orient p a z ∨ 0 < orient a q z
  have hOpen : IsOpen {z | near z} := by
    have hp : IsOpen {z | 0 < orient p a z} := isOpen_lt continuous_const (by unfold orient; fun_prop)
    have hq : IsOpen {z | 0 < orient a q z} := isOpen_lt continuous_const (by unfold orient; fun_prop)
    by_cases hTurn : 0 < orient p a q
    · exact (show {z | near z} = {z | 0 < orient p a z} ∩ {z | 0 < orient a q z} by
        ext z; simp [near, hTurn]) ▸ hp.inter hq
    · exact (show {z | near z} = {z | 0 < orient p a z} ∪ {z | 0 < orient a q z} by
        ext z; simp [near, hTurn]) ▸ hp.union hq
  have hSub : Metric.ball a r ∩ {z | near z} ⊆ R := by
    rintro z ⟨hz, hNear⟩
    apply (hFill z hz).mpr
    change (if 0 < orient p a q then 0 ≤ orient p a z ∧ 0 ≤ orient a q z else 0 ≤ orient p a z ∨ 0 ≤ orient a q z)
    by_cases ht : 0 < orient p a q
    · have hSign := show 0 < orient p a z ∧ 0 < orient a q z by simpa [near, ht] using hNear
      rw [ite_eq_left ht]
      exact ⟨hSign.1.le, hSign.2.le⟩
    · have hSign := show 0 < orient p a z ∨ 0 < orient a q z by simpa [near, ht] using hNear
      rw [ite_eq_right ht]
      exact hSign.imp le_of_lt le_of_lt
  refine ⟨r, hr, fun d hd hD => interior_maximal hSub (Metric.isOpen_ball.inter hOpen) ⟨?_, ?_⟩⟩
  · exact PolygonWinding.point_below_in_ball a hd hD
  · let z : Point := (a.1, a.2-d)
    have hIn : orient p a z = (p.1-a.1)*d := by dsimp [z, orient]; ring
    have hOut : orient a q z = (a.1-q.1)*d := by dsimp [z, orient]; ring
    have hKind := monotoneVertexKind_signature B hGP hX v
    change near z
    rcases hEvent with h | h | h
    · simp only [h] at hKind
      obtain ⟨hp, _, ht⟩ : a.1 < p.1 ∧ a.1 < q.1 ∧ orient p a q < 0 := hKind
      simp only [near, ite_eq_right (not_lt_of_ge ht.le), hIn, hOut]
      exact Or.inl (mul_pos (sub_pos.mpr hp) hd)
    · simp only [h] at hKind
      obtain ⟨_, hq, ht⟩ : p.1 < a.1 ∧ q.1 < a.1 ∧ orient p a q < 0 := hKind
      simp only [near, ite_eq_right (not_lt_of_ge ht.le), hIn, hOut]
      exact Or.inr (mul_pos (sub_pos.mpr hq) hd)
    · simp only [h] at hKind
      obtain ⟨hq, hp⟩ : q.1 < a.1 ∧ a.1 < p.1 := hKind
      have hPos := mul_pos (sub_pos.mpr hp) hd
      have hNeg := mul_pos (sub_pos.mpr hq) hd
      by_cases ht : 0 < orient p a q
      · simp only [near, ite_eq_left ht, hIn, hOut]
        exact ⟨hPos, hNeg⟩
      · simp only [near, ite_eq_right ht, hIn, hOut]
        exact Or.inl hPos

private theorem vertical_frontier_between (hClosed : IsClosed R) {x a b : ℝ} (hAB : a ≤ b)
    (hOutside : (x,a) ∈ closure Rᶜ) (hInside : (x,b) ∈ R) :
    ∃ y ∈ Set.Icc a b, (x,y) ∈ frontier R := by
  let chart (y : ℝ) : Point := (x,y)
  have hc : Continuous chart := continuous_const.prodMk continuous_id
  have hCover : Set.Icc a b ⊆ (chart ⁻¹' closure Rᶜ) ∪ (chart ⁻¹' R) := by
    intro y _
    by_cases h : chart y ∈ R
    · exact Or.inr h
    · exact Or.inl (subset_closure h)
  obtain ⟨y, hy, hout, hin⟩ := isPreconnected_closed_iff.mp (isPreconnected_Icc (a := a) (b := b))
    (chart ⁻¹' closure Rᶜ) (chart ⁻¹' R) (isClosed_closure.preimage hc) (hClosed.preimage hc)
    hCover ⟨a,Set.left_mem_Icc.mpr hAB,hOutside⟩ ⟨b,Set.right_mem_Icc.mpr hAB,hInside⟩
  refine ⟨y, hy, ?_⟩
  rw [frontier_eq_closure_inter_closure]
  exact ⟨subset_closure hin, hout⟩

theorem last_vertical_frontier_below (hCompact : IsCompact R) {x y : ℝ} (hInside : (x,y) ∈ interior R) :
    ∃ z < y, (x,z) ∈ frontier R ∧ ∀ t, z < t → t ≤ y → (x,t) ∈ interior R := by
  obtain ⟨low, hLow⟩ := (hCompact.image continuous_snd).bddBelow
  let a := min low y - 1
  have hAY : a ≤ y := by have := min_le_right low y; dsimp [a]; linarith
  have hOutside : (x,a) ∉ R := by
    intro ha
    have h := hLow (Set.mem_image_of_mem Prod.snd ha)
    change low ≤ a at h
    have := min_le_left low y
    dsimp [a] at h
    linarith
  obtain ⟨w, hw, hFront⟩ := vertical_frontier_between hCompact.isClosed hAY (subset_closure hOutside) (interior_subset hInside)
  let trace := frontier R ∩ (Prod.fst ⁻¹' {x} ∩ Prod.snd ⁻¹' Set.Iic y)
  have hClosed : IsClosed trace := isClosed_frontier.inter
    ((isClosed_singleton.preimage continuous_fst).inter (isClosed_Iic.preimage continuous_snd))
  have hC := hCompact.of_isClosed_subset hClosed
    (fun _ hz => hCompact.isClosed.closure_eq ▸ frontier_subset_closure hz.1)
  obtain ⟨q, hq, hLast⟩ := hC.exists_isMaxOn (show trace.Nonempty from ⟨(x,w),hFront,rfl,hw.2⟩)
    continuous_snd.continuousOn
  have hx : q.1 = x := hq.2.1
  have hRep : (x,q.2) = q := Prod.ext hx.symm rfl
  have hLT : q.2 < y := by
    refine lt_of_le_of_ne hq.2.2 fun he => ?_
    exact Set.disjoint_left.mp disjoint_interior_frontier hInside ((Prod.ext hx he : q = (x,y)) ▸ hq.1)
  refine ⟨q.2, hLT, hRep.symm ▸ hq.1, ?_⟩
  intro t ht htY
  by_contra hNot
  have hT : (x,t) ∈ closure Rᶜ := by
    rwa [closure_compl]
  obtain ⟨r, hr, hrFront⟩ := vertical_frontier_between hCompact.isClosed htY hT (interior_subset hInside)
  have hAt : (x,r) ∈ trace := ⟨hrFront,rfl,hr.2⟩
  have hLe : r ≤ q.2 := (isMaxOn_iff.mp hLast) _ hAt
  exact ht.not_ge (hr.1.trans hLe)

theorem query_event_has_lower_edge (B : S.CyclicBoundary) (hLeft : S.LeftNeighborhood)
    (hCompact : IsCompact R) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) (v : Fin n)
    (hEvent : monotoneVertexKind P B.next v = .split ∨ monotoneVertexKind P B.next v = .merge ∨
      monotoneVertexKind P B.next v = .queryLower) :
    ∃ e, lowerActiveBefore P B.next (P.pt v).1 e ∧ B.next e ≠ v ∧
      lowerHeight P B.next e (P.pt v).1 < (P.pt v).2 ∧
      (∀ y, lowerHeight P B.next e (P.pt v).1 < y → y < (P.pt v).2 → ((P.pt v).1,y) ∈ interior R) ∧
      ∀ f, lowerActiveBefore P B.next (P.pt v).1 f → lowerHeight P B.next f (P.pt v).1 < (P.pt v).2 →
        lowerHeight P B.next f (P.pt v).1 ≤ lowerHeight P B.next e (P.pt v).1 := by
  let x := (P.pt v).1
  let y := (P.pt v).2
  obtain ⟨r, hr, hDown⟩ := query_event_down_inside B hLeft hGP hX v hEvent
  let top := y - r/2
  have hTop : top < y := by dsimp [top]; linarith
  have hTopIn : (x,top) ∈ interior R := hDown (r/2) (by linarith) (by linarith)
  obtain ⟨s, hs, hS, hInside⟩ := last_vertical_frontier_below hCompact hTopIn
  let z : Point := (x,s)
  have hUnseenFront (t : ℝ) (ht : s < t) (htY : t < y) : (x,t) ∈ interior R := by
    by_cases hTop' : t ≤ top
    · exact hInside t ht hTop'
    · have hD : y-t < r := by dsimp [top] at hTop'; linarith
      change ((P.pt v).1,t) ∈ interior R
      change y-t < r at hD
      simpa only [show (P.pt v).2 = y from rfl, sub_sub_cancel] using hDown (y-t) (sub_pos.mpr htY) hD
  obtain ⟨edge, hEdge, hSeg⟩ := S.cover z hS
  let e := edge.1
  have hSide : edge = (e,B.next e) := by
    rcases B.incident e edge hEdge (Or.inl rfl) with h | h
    · exact (S.distinctEndpoints _ (B.incoming e) (congrArg Prod.fst h).symm).elim
    · exact h
  rw [hSide] at hEdge hSeg
  let a := P.pt e
  let b := P.pt (B.next e)
  have hOff (u : Fin n) : z ≠ P.pt u := by
    intro he
    have hxEq := congrArg (fun p : Point => p.1) he
    have hu : v = u := hX (show (P.pt v).1 = (P.pt u).1 from hxEq)
    have hyEq := congrArg (fun p : Point => p.2) he
    exact (hs.trans hTop).ne (hyEq.trans (congrArg (fun i => (P.pt i).2) hu.symm))
  have hOpen : z ∈ openSegment ℝ a b :=
    mem_openSegment_of_ne_left_right (hOff e).symm (hOff (B.next e)).symm hSeg
  obtain ⟨ε, hε, hNear⟩ := hLeft _ hEdge z hOpen
  let d := min ε (top-s)/2
  have hd : 0 < d := by dsimp [d]; linarith [lt_min hε (sub_pos.mpr hs)]
  have hdε : d < ε := by dsimp [d]; linarith [min_le_left ε (top-s)]
  have hNearAbove := PolygonWinding.point_above_in_ball z hd hdε
  have hAbove : (x,s+d) ∈ interior R := by
    apply hInside _ (by linarith)
    dsimp [d]
    linarith [min_le_right ε (top-s)]
  have hDX : b.1 ≠ a.1 := fun h => S.distinctEndpoints _ hEdge (hX h).symm
  have hSign : 0 ≤ orient a b (x,s+d) := by
    by_contra! hNeg
    exact (hNear _ hNearAbove).2 hNeg (interior_subset hAbove)
  have hZero := segment_collinear hSeg
  have hInc : orient a b (x,s+d) = orient a b z + d * (b.1-a.1) := by
    dsimp only [z, orient, Prod.fst, Prod.snd]
    ring
  rw [hInc, hZero, zero_add] at hSign
  have hAB : a.1 < b.1 := sub_pos.mp (lt_of_le_of_ne ((mul_nonneg_iff_of_pos_left hd).mp hSign) (sub_ne_zero.mpr hDX).symm)
  have hBX : x < b.1 := by
    obtain ⟨l,k,hl,hk,hSum,hPoint⟩ := hOpen
    have hPointX : l*a.1+k*b.1=x := congrArg Prod.fst hPoint
    have hDiff : b.1-x = l*(b.1-a.1) := by linear_combination hPointX - b.1*hSum
    exact sub_pos.mp (hDiff.symm ▸ mul_pos hl (sub_pos.mpr hAB))
  have hAX : a.1 < x := by
    obtain ⟨l,k,hl,hk,hSum,hPoint⟩ := hOpen
    have hPointX : l*a.1+k*b.1=x := congrArg Prod.fst hPoint
    have hDiff : x-a.1 = k*(b.1-a.1) := by linear_combination a.1*hSum - hPointX
    exact sub_pos.mp (hDiff.symm ▸ mul_pos hk (sub_pos.mpr hAB))
  have hHeight : lowerHeight P B.next e x = s := by
    change height a b x = s
    have hLine : orient a b z = 0 := hZero
    rw [orient_eq_height hDX] at hLine
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hLine).resolve_left (sub_ne_zero.mpr hDX))).symm
  refine ⟨e, ⟨hAX, hBX.le⟩, (fun he => hBX.ne (congrArg (fun i => (P.pt i).1) he).symm), ?_, ?_, ?_⟩
  · rw [hHeight]
    exact hs.trans hTop
  · rw [hHeight]
    exact hUnseenFront
  · intro f hf hBelow
    rw [hHeight]
    by_contra! hAboveS
    have hContact := vertical_section_mem (convex_segment (P.pt f) (P.pt (B.next f)))
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) (hf.1.trans_le hf.2) hf.1.le hf.2
    exact Set.disjoint_left.mp disjoint_interior_frontier (hUnseenFront _ hAboveS hBelow)
      (S.onFrontier _ (B.outgoing f) hContact)

theorem query_event_findBelow_verified (B : S.CyclicBoundary) (hLeft : S.LeftNeighborhood)
    (hCompact : IsCompact R) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) (v : Fin n)
    (hEvent : monotoneVertexKind P B.next v = .split ∨ monotoneVertexKind P B.next v = .merge ∨
      monotoneVertexKind P B.next v = .queryLower)
    (tree : MeetingTree.Tree n) (hBal : BalancedStatus.Balanced P tree) (hOrder : Ordered P B.next (P.pt v).1 tree)
    (hActive : ∀ f, f ∈ tree.lines ↔ lowerActiveBefore P B.next (P.pt v).1 f ∧ B.next f ≠ v) :
    ∃ e ∈ tree.lines, (findBelow P B.next (P.pt v).1 (P.pt v).2 tree).out = some e ∧
      lowerHeight P B.next e (P.pt v).1 < (P.pt v).2 ∧
      ∀ y, lowerHeight P B.next e (P.pt v).1 < y → y < (P.pt v).2 → (∀ f ∈ tree.lines,
        lowerHeight P B.next f (P.pt v).1 < (P.pt v).2 → lowerHeight P B.next f (P.pt v).1 < y) := by
  obtain ⟨e, he, hEnd, hBelow, _, hNearest⟩ := query_event_has_lower_edge B hLeft hCompact hGP hX v hEvent
  have hMem := (hActive _).mpr ⟨he, hEnd⟩
  have hMax (f) (hf : f ∈ tree.lines) := hNearest f ((hActive f).mp hf).1
  exact ⟨e, hMem, findBelow_verified hBal hOrder hMem hBelow hMax, hBelow,
    fun y hy _ f hf hb => (hMax f hf hb).trans_lt hy⟩

theorem vertical_interval_above_lower_side (hLeft : S.LeftNeighborhood) {e : Fin n × Fin n}
    (he : e ∈ S.sides) {x y : ℝ}
    (hAX : (P.pt e.1).1 < x) (hXB : x < (P.pt e.2).1)
    (hBelow : height (P.pt e.1) (P.pt e.2) x < y)
    (hClear : ∀ t, height (P.pt e.1) (P.pt e.2) x < t → t ≤ y → (x,t) ∉ frontier R) :
    (x,y) ∈ interior R := by
  let p := P.pt e.1
  let q := P.pt e.2
  let lo := height p q x
  let z : Point := (x,lo)
  have hAB : p.1 < q.1 := hAX.trans hXB
  have hSeg : z ∈ segment ℝ p q := vertical_section_mem (convex_segment _ _) (left_mem_segment ℝ _ _)
    (right_mem_segment ℝ _ _) hAB hAX.le hXB.le
  have hOpen : z ∈ openSegment ℝ p q := mem_openSegment_of_ne_left_right
    (fun h => hAX.ne (congrArg Prod.fst h)) (fun h => hXB.ne (congrArg Prod.fst h).symm) hSeg
  obtain ⟨ε,hε,hNear⟩ := hLeft e he z hOpen
  let d := min ε (y-lo)/2
  have hd : 0 < d := by dsimp [d]; linarith [lt_min hε (sub_pos.mpr hBelow)]
  have hdε : d < ε := by dsimp [d]; linarith [min_le_left ε (y-lo)]
  have hdY : lo+d ≤ y := by dsimp [d]; linarith [min_le_right ε (y-lo)]
  have hNear' : (x,lo+d) ∈ Metric.ball z ε := PolygonWinding.point_above_in_ball z hd hdε
  have hSign : 0 < orient p q (x,lo+d) := by
    rw [orient_eq_height hAB.ne']
    exact mul_pos (sub_pos.mpr hAB) (by change 0 < lo+d-lo; linarith)
  have hIn : (x,lo+d) ∈ R := (hNear _ hNear').1 hSign
  by_contra hNot
  have hOut : (x,y) ∈ closure Rᶜ := by rwa [closure_compl]
  let chart (t : ℝ) : Point := (x,t)
  have hc : Continuous chart := continuous_const.prodMk continuous_id
  have hCover : Set.Icc (lo+d) y ⊆ (chart ⁻¹' R) ∪ (chart ⁻¹' closure Rᶜ) := by
    intro t _
    by_cases ht : chart t ∈ R
    · exact Or.inl ht
    · exact Or.inr (subset_closure ht)
  obtain ⟨t, ht, hin, hout⟩ := isPreconnected_closed_iff.mp (isPreconnected_Icc (a := lo+d) (b := y))
    (chart ⁻¹' R) (chart ⁻¹' closure Rᶜ) (S.closed.preimage hc) (isClosed_closure.preimage hc)
    hCover ⟨lo+d,Set.left_mem_Icc.mpr hdY,hIn⟩ ⟨y,Set.right_mem_Icc.mpr hdY,hOut⟩
  apply hClear t (lt_of_lt_of_le (by linarith) ht.1) ht.2
  rw [frontier_eq_closure_inter_closure]
  exact ⟨subset_closure hin, hout⟩

end
end ConvexLean.PolygonVisibility.MonotoneStatus
