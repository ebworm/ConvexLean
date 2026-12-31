import ConvexLean.PolygonCrosscut
import ConvexLean.PolygonShear

/-! Interior contacts and winding jumps along a polygonal crosscut. -/

namespace ConvexLean.PolygonVisibility.PolygonWinding

open scoped Topology
open ParentJournal (BoundaryOrder)

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

private theorem endpoints_off_of_different {a b c d : Fin n} (hGP : Projection.GeneralPosition P)
    (ab : a ≠ b) (cd : c ≠ d) (hEq : (a,b) ≠ (c,d)) (hSwap : (a,b) ≠ (d,c)) :
    ¬ (orient (P.pt a) (P.pt b) (P.pt c) = 0 ∧ orient (P.pt a) (P.pt b) (P.pt d) = 0) := by
  rintro ⟨hc,hd⟩
  rcases vertex_or_endpoint hGP ab hc with rfl | rfl <;>
    rcases vertex_or_endpoint hGP ab hd with rfl | rfl
  · exact cd rfl
  · exact hEq rfl
  · exact hSwap rfl
  · exact cd rfl

theorem diagonal_open_interior (S : PolygonSides P R) (hGP : Projection.GeneralPosition P)
    {a b : Fin n} (hNe : a ≠ b) (hVis : Sees R (P.pt a) (P.pt b))
    (hSide : (a,b) ∉ S.sides) (hReverse : (b,a) ∉ S.sides) :
    openSegment ℝ (P.pt a) (P.pt b) ⊆ interior R := by
  intro x hx
  apply (mem_interior_iff_notMem_frontier (hVis (openSegment_subset_segment ℝ _ _ hx))).mpr
  intro hf
  obtain ⟨⟨c,d⟩,he,hxSide⟩ := S.cover x hf
  have hCD : c ≠ d := S.distinctEndpoints (c,d) he
  have hNotVertex := VisibilityTest.openSegment_nonvertex hGP hNe hx
  have hSecond : x ∈ openSegment ℝ (P.pt c) (P.pt d) :=
    mem_openSegment_of_ne_left_right (hNotVertex c).symm (hNotVertex d).symm hxSide
  have hDiff : (a,b) ≠ (c,d) := fun h => hSide (h.symm ▸ he)
  have hDiffRev : (a,b) ≠ (d,c) := by
    intro h
    have he' : (b,a) = (c,d) := Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    exact hReverse (he'.symm ▸ he)
  have hRevDiff : (c,d) ≠ (b,a) := fun h =>
    hDiffRev (Prod.ext (Prod.mk.inj h).2.symm (Prod.mk.inj h).1.symm)
  have hCross := VisibilityTest.crosses_of_intersection hx hSecond
    (endpoints_off_of_different hGP hNe hCD hDiff hDiffRev)
    (endpoints_off_of_different hGP hCD hNe (Ne.symm hDiff) hRevDiff)
  have hFrontSubset : frontier R ⊆ R := by
    simpa only [S.closed.closure_eq] using (frontier_subset_closure : frontier R ⊆ closure R)
  obtain ⟨y,hy,_,hySide⟩ := VisibilityTest.visible_proper_crossing_interior S hGP hVis
    ((S.onFrontier (c,d) he).trans hFrontSubset) hCross
  exact ((mem_frontier_iff_notMem_interior (interior_subset hy)).mp
    (S.onFrontier (c,d) he (openSegment_subset_segment ℝ _ _ hySide))) hy

private theorem side_height {a b z : Point} (hX : b.1 ≠ a.1) (hz : z ∈ segment ℝ a b) :
    z.2 = height a b z.1 := by
  have hLine := segment_collinear hz
  rw [orient_eq_height hX] at hLine
  exact sub_eq_zero.mp ((mul_eq_zero.mp hLine).resolve_left (sub_ne_zero.mpr hX))

private theorem side_x_strict {a b z : Point} (hX : b.1 ≠ a.1) (hz : z ∈ openSegment ℝ a b) :
    min a.1 b.1 < z.1 ∧ z.1 < max a.1 b.1 := by
  obtain ⟨r,s,hr,hs,hSum,rfl⟩ := hz
  change min a.1 b.1 < r*a.1+s*b.1 ∧ r*a.1+s*b.1 < max a.1 b.1
  rcases lt_or_gt_of_ne hX with hb | hb
  · rw [min_eq_right hb.le,max_eq_left hb.le]
    constructor
    · have h := mul_pos hr (sub_pos.mpr hb)
      have he : r*a.1+s*b.1-b.1 = r*(a.1-b.1) := by linear_combination b.1*hSum
      apply sub_pos.mp
      rwa [he]
    · have h := mul_pos hs (sub_pos.mpr hb)
      have he : a.1-(r*a.1+s*b.1) = s*(a.1-b.1) := by linear_combination -a.1*hSum
      apply sub_pos.mp
      rwa [he]
  · rw [min_eq_left hb.le,max_eq_right hb.le]
    constructor
    · have h := mul_pos hs (sub_pos.mpr hb)
      have he : r*a.1+s*b.1-a.1 = s*(b.1-a.1) := by linear_combination a.1*hSum
      apply sub_pos.mp
      rwa [he]
    · have h := mul_pos hr (sub_pos.mpr hb)
      have he : b.1-(r*a.1+s*b.1) = r*(b.1-a.1) := by linear_combination -b.1*hSum
      apply sub_pos.mp
      rwa [he]

/-- An isolated trace side has interior points with nonzero winding in every neighborhood. -/
theorem Trace.nonzero_left_sample (S : PolygonSides P R) (hLeft : S.LeftNeighborhood)
    (K : Trace n) (hX : Function.Injective fun p => (P.pt p).1) (hIncluded : K.support P ⊆ R)
    (hExterior : IsPreconnected Rᶜ) (hFar : ∃ z ∉ R, ∀ u, z.1 < (P.pt u).1)
    {e : Fin n × Fin n} (hSide : e ∈ S.sides) (he : e ∈ K.edges) {z : Point}
    (hz : z ∈ openSegment ℝ (P.pt e.1) (P.pt e.2)) (hVertex : ∀ u, z.1 ≠ (P.pt u).1)
    (hOnly : ∀ f ∈ K.edges, f ≠ e → z ∉ segment ℝ (P.pt f.1) (P.pt f.2))
    {U : Set Point} (hU : U ∈ 𝓝 z) :
    ∃ w ∈ U, w ∈ interior R ∧ 0 < orient (P.pt e.1) (P.pt e.2) w ∧ K.winding P w ≠ 0 := by
  let a := P.pt e.1
  let b := P.pt e.2
  have hD : b.1 ≠ a.1 := fun h => K.distinct e he (hX h.symm)
  have hHeight := side_height hD (openSegment_subset_segment ℝ _ _ hz)
  obtain ⟨hlo,hhi⟩ := side_x_strict hD hz
  obtain ⟨ε,hε,hJump⟩ := K.winding_jump hX he hlo hhi hHeight hVertex hOnly
  obtain ⟨r,hr,hSideNear⟩ := hLeft e hSide z hz
  obtain ⟨s,hs,hUnear⟩ := Metric.mem_nhds_iff.mp hU
  let δ := min ε (min r s) / 2
  have hδ : 0 < δ := half_pos (lt_min hε (lt_min hr hs))
  have hδe : δ < ε := (half_lt_self (lt_min hε (lt_min hr hs))).trans_le (min_le_left _ _)
  have hδr : δ < r := (half_lt_self (lt_min hε (lt_min hr hs))).trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  have hδs : δ < s := (half_lt_self (lt_min hε (lt_min hr hs))).trans_le
    ((min_le_right _ _).trans (min_le_right _ _))
  let p : Point := (z.1,z.2-δ)
  let q : Point := (z.1,z.2+δ)
  have hpDist : dist p z = δ := by
    simp only [p,Prod.dist_eq,Real.dist_eq,sub_self,abs_zero]
    rw [show z.2-δ-z.2 = -δ from by ring,abs_neg,abs_of_pos hδ,max_eq_right hδ.le]
  have hqDist : dist q z = δ := by
    simp only [q,Prod.dist_eq,Real.dist_eq,sub_self,abs_zero]
    rw [show z.2+δ-z.2 = δ from by ring,abs_of_pos hδ,max_eq_right hδ.le]
  have hpNear (t : ℝ) (ht : δ < t) : p ∈ Metric.ball z t := by
    change dist p z < t
    rwa [hpDist]
  have hqNear (t : ℝ) (ht : δ < t) : q ∈ Metric.ball z t := by
    change dist q z < t
    rwa [hqDist]
  have hpY : p.2 < z.2 := by dsimp [p]; linarith
  have hqY : z.2 < q.2 := by dsimp [q]; linarith
  have hShift := hJump p (hpNear ε hδe) q (hqNear ε hδe) rfl rfl hpY hqY
  have hpSide : orient a b p = (b.1-a.1) * (-δ) := by
    rw [orient_eq_height hD]
    change (b.1-a.1) * (z.2-δ-height a b z.1) = _
    rw [← hHeight]
    ring
  have hqSide : orient a b q = (b.1-a.1) * δ := by
    rw [orient_eq_height hD]
    change (b.1-a.1) * (z.2+δ-height a b z.1) = _
    rw [← hHeight]
    ring
  have hInside {w : Point} (hw : w ∈ Metric.ball z r) (hPos : 0 < orient a b w) : w ∈ interior R := by
    let V := Metric.ball z r ∩ {x | 0 < orient a b x}
    have hCont : Continuous (orient a b) := by unfold orient; fun_prop
    have hOpen : IsOpen V := Metric.isOpen_ball.inter (isOpen_lt continuous_const hCont)
    have hIn : V ⊆ R := fun x hx => (hSideNear x hx.1).1 hx.2
    have hi : w ∈ interior V := by rw [hOpen.interior_eq]; exact ⟨hw,hPos⟩
    exact interior_mono hIn hi
  rcases lt_or_gt_of_ne hD with hNeg | hPos
  · have hpPos : 0 < orient a b p := by
      rw [hpSide]
      exact mul_pos_of_neg_of_neg (sub_neg.mpr hNeg) (neg_neg_of_pos hδ)
    have hqNeg : orient a b q < 0 := by
      rw [hqSide]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr hNeg) hδ
    have hqOut := (hSideNear q (hqNear r hδr)).2 hqNeg
    have hqW := K.winding_zero_exterior hX hIncluded hExterior hFar hqOut
    refine ⟨p,hUnear (hpNear s hδs),hInside (hpNear r hδr) hpPos,hpPos,?_⟩
    rwa [hqW] at hShift
  · have hpNeg : orient a b p < 0 := by
      rw [hpSide]
      exact mul_neg_of_pos_of_neg (sub_pos.mpr hPos) (neg_neg_of_pos hδ)
    have hqPos : 0 < orient a b q := by rw [hqSide]; exact mul_pos (sub_pos.mpr hPos) hδ
    have hpOut := (hSideNear p (hpNear r hδr)).2 hpNeg
    have hpW := K.winding_zero_exterior hX hIncluded hExterior hFar hpOut
    refine ⟨q,hUnear (hqNear s hδs),hInside (hqNear r hδr) hqPos,hqPos,?_⟩
    have hEq := Ne.symm hShift
    rwa [hpW] at hEq

private theorem not_side_of_nonadjacent {S : PolygonSides P R} (B : S.CyclicBoundary)
    {a b : Fin n} (hNe : a ≠ b) (hNext : B.next a ≠ b) : (a,b) ∉ S.sides := by
  intro he
  rcases B.incident a (a,b) he (Or.inl rfl) with h | h
  · exact hNe (Prod.mk.inj h).2.symm
  · exact hNext (Prod.mk.inj h).2.symm

private theorem corner_frontier_near {S : PolygonSides P R} (B : S.CyclicBoundary)
    (hGP : Projection.GeneralPosition P) (p : Fin n) :
    ∃ r > 0, ∀ z ∈ Metric.ball (P.pt p) r, z ∈ frontier R →
      z ∈ segment ℝ (P.pt (B.next.symm p)) (P.pt p) ∨
      z ∈ segment ℝ (P.pt p) (P.pt (B.next p)) := by
  let edges := {e : Fin n × Fin n // e ∈ S.sides ∧ e.1 ≠ p ∧ e.2 ≠ p}
  let away := ⋃ e : edges, segment ℝ (P.pt e.val.1) (P.pt e.val.2)
  have hClosed : IsClosed away := isClosed_iUnion_of_finite fun _ => closed_edge_segment _ _
  have hP : P.pt p ∉ away := by
    intro hp
    obtain ⟨e,he⟩ := Set.mem_iUnion.mp hp
    rcases vertex_or_endpoint hGP (S.distinctEndpoints e.val e.property.1) (segment_collinear he) with h | h
    · exact e.property.2.1 h.symm
    · exact e.property.2.2 h.symm
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp (hClosed.isOpen_compl.mem_nhds hP)
  refine ⟨r,hr,fun z hz hf => ?_⟩
  obtain ⟨e,he,hSeg⟩ := S.cover z hf
  by_cases h : e.1 = p ∨ e.2 = p
  · rcases B.incident p e he h with rfl | rfl
    · exact Or.inl hSeg
    · exact Or.inr hSeg
  · exact (hBall hz (Set.mem_iUnion.mpr
      ⟨⟨e,he,fun heq => h (Or.inl heq),fun heq => h (Or.inr heq)⟩,hSeg⟩)).elim

private theorem ray_near_vertex_no_vertical_alignment (hX : Function.Injective fun p => (P.pt p).1)
    {c d : Fin n} (hc : c ≠ d) {U : Set Point} (hU : U ∈ 𝓝 (P.pt c)) :
    ∃ z ∈ U, z ∈ openSegment ℝ (P.pt c) (P.pt d) ∧ ∀ v, z.1 ≠ (P.pt v).1 := by
  let others := {v : Fin n // v ≠ c}
  let bad : Set ℝ := Set.range fun v : others => (P.pt v.val).1
  have hClosed : IsClosed bad := (Set.finite_range _).isClosed
  have hAvoid : (P.pt c).1 ∉ bad := fun ⟨v,hv⟩ => v.property (hX hv)
  have hA : {z : Point | z.1 ∉ bad} ∈ 𝓝 (P.pt c) :=
    (hClosed.isOpen_compl.preimage continuous_fst).mem_nhds hAvoid
  have hCl : P.pt c ∈ closure (openSegment ℝ (P.pt c) (P.pt d)) :=
    segment_subset_closure_openSegment (left_mem_segment ℝ _ _)
  obtain ⟨z,hZU,hSeg⟩ := mem_closure_iff_nhds.mp hCl _ (Filter.inter_mem hU hA)
  refine ⟨z,hZU.1,hSeg,?_⟩
  intro v he
  by_cases hv : v = c
  · subst v
    obtain ⟨r,s,_,hs,hSum,hEq⟩ := hSeg
    have hXeq := congrArg Prod.fst hEq
    change r*(P.pt c).1+s*(P.pt d).1 = z.1 at hXeq
    rw [he] at hXeq
    have hZero : s*((P.pt d).1-(P.pt c).1) = 0 := by linear_combination hXeq-(P.pt c).1*hSum
    exact hc (hX (sub_eq_zero.mp ((mul_eq_zero.mp hZero).resolve_left hs.ne')).symm)
  · exact hZU.2 ⟨⟨v,hv⟩,he.symm⟩

private theorem strict_gate_convex (a b : Point) : Convex ℝ {z | 0 < orient a b z} := by
  intro u hu v hv r s hr hs hSum
  change 0 < orient a b (r • u + s • v)
  rw [orientation_combination _ _ _ _ hSum]
  change 0 < orient a b u at hu
  change 0 < orient a b v at hv
  rcases hr.eq_or_lt with h | h
  · have hs' : s = 1 := by linarith
    rw [← h,hs',zero_mul,zero_add,one_mul]
    exact hv
  · exact add_pos_of_pos_of_nonneg (mul_pos h hu) (mul_nonneg hs hv.le)

private theorem strict_gate_open (a b : Point) : IsOpen {z | 0 < orient a b z} := by
  have h : Continuous (orient a b) := by unfold orient; fun_prop
  exact isOpen_lt continuous_const h

theorem Trace.nonzero_near_middle_vertex {S : PolygonSides P R} (B : S.CyclicBoundary)
    (hLeft : S.LeftNeighborhood) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun p => (P.pt p).1) (hExterior : IsPreconnected Rᶜ)
    (hFar : ∃ z ∉ R, ∀ u, z.1 < (P.pt u).1)
    (K : Trace n) (closing : Fin n × Fin n) (hIncluded : K.support P ⊆ R)
    (hEdges : ∀ e ∈ K.edges, e ∈ S.sides ∨ e = closing)
    {p q : Fin n} (hNe : p ≠ q) (hPrev : B.next.symm p ≠ q) (hNext : B.next p ≠ q)
    (hIncoming : (B.next.symm p,p) ∈ K.edges) (hOutgoing : (p,B.next p) ∈ K.edges)
    (hCut : P.pt p ∉ segment ℝ (P.pt closing.1) (P.pt closing.2))
    (hVis : Sees R (P.pt p) (P.pt q)) :
    ∃ x ∈ openSegment ℝ (P.pt p) (P.pt q), K.winding P x ≠ 0 := by
  let a := P.pt (B.next.symm p)
  let b := P.pt p
  let c := P.pt (B.next p)
  let d := P.pt q
  have ha : B.next.symm p ≠ p := S.distinctEndpoints _ (B.incoming p)
  have hc : p ≠ B.next p := S.distinctEndpoints _ (B.outgoing p)
  have hTurn : orient a b c ≠ 0 := hGP _ _ _ ha (B.distinctNeighbors p) hc
  obtain ⟨r₀,hr₀,hFront⟩ := corner_frontier_near B hGP p
  obtain ⟨r₁,hr₁,hAvoid⟩ := Metric.mem_nhds_iff.mp
    ((closed_edge_segment (P.pt closing.1) (P.pt closing.2)).isOpen_compl.mem_nhds hCut)
  let r := min r₀ r₁
  let D := Metric.ball b r
  have hr : 0 < r := lt_min hr₀ hr₁
  have hBall₀ : D ⊆ Metric.ball b r₀ := Metric.ball_subset_ball (min_le_left _ _)
  have hBall₁ : D ⊆ Metric.ball b r₁ := Metric.ball_subset_ball (min_le_right _ _)
  have hCorner (z : Point) (hz : z ∈ D) : z ∈ R ↔
      if 0 < orient a b c then 0 ≤ orient a b z ∧ 0 ≤ orient b c z
        else 0 ≤ orient a b z ∨ 0 ≤ orient b c z :=
    filled_corner S.closed hr hTurn (fun w hw hf => hFront w (hBall₀ hw) hf)
      (fun y hy => hLeft (B.next.symm p,p) (B.incoming p) y hy) hz
  let gate (out : Bool) : Set Point := if out then {z | 0 < orient b c z} else {z | 0 < orient a b z}
  let other (out : Bool) : Set Point := if 0 < orient a b c then gate (!out) else Set.univ
  let patch (out : Bool) : Set Point := D ∩ (gate out ∩ other out)
  have hGateOpen (out : Bool) : IsOpen (gate out) := by cases out <;> exact strict_gate_open _ _
  have hGateConvex (out : Bool) : Convex ℝ (gate out) := by cases out <;> exact strict_gate_convex _ _
  have hOtherOpen (out : Bool) : IsOpen (other out) := by
    by_cases ht : 0 < orient a b c
    · simpa [other,ht] using hGateOpen (!out)
    · simp [other,ht]
  have hOtherConvex (out : Bool) : Convex ℝ (other out) := by
    by_cases ht : 0 < orient a b c
    · simpa [other,ht] using hGateConvex (!out)
    · simp [other,ht,convex_univ]
  have hPatchOpen (out : Bool) : IsOpen (patch out) :=
    Metric.isOpen_ball.inter ((hGateOpen out).inter (hOtherOpen out))
  have hPatchConvex (out : Bool) : Convex ℝ (patch out) :=
    (point_ball_convex b r).inter ((hGateConvex out).inter (hOtherConvex out))
  have hPatchIn (out : Bool) : patch out ⊆ R := by
    intro z hz
    apply (hCorner z hz.1).mpr
    obtain ⟨hOne,hOther⟩ := hz.2
    by_cases ht : 0 < orient a b c
    · rw [ite_eq_left ht]
      cases out
      · exact ⟨(show 0 < orient a b z from hOne).le,
          (show 0 < orient b c z from by simpa [other,gate,ht] using hOther).le⟩
      · exact ⟨(show 0 < orient a b z from by simpa [other,gate,ht] using hOther).le,
          (show 0 < orient b c z from hOne).le⟩
    · rw [ite_eq_right ht]
      cases out
      · exact Or.inl (show 0 < orient a b z from hOne).le
      · exact Or.inr (show 0 < orient b c z from hOne).le
  have hPatchOff (out : Bool) : patch out ⊆ (K.support P)ᶜ := by
    intro z hz hSupp
    have hLocal : z ∈ interior (patch out) := by rwa [(hPatchOpen out).interior_eq]
    have hInt : z ∈ interior R := interior_mono (hPatchIn out) hLocal
    obtain ⟨e,he,hSeg⟩ := hSupp
    rcases hEdges e he with hSide | rfl
    · exact (mem_frontier_iff_notMem_interior (interior_subset hInt)).mp (S.onFrontier e hSide hSeg) hInt
    · exact hAvoid (hBall₁ hz.1) hSeg
  have hSample (out : Bool) : ∃ w ∈ patch out, K.winding P w ≠ 0 := by
    let otherVertex := if out then B.next p else B.next.symm p
    let e : Fin n × Fin n := if out then (p,B.next p) else (B.next.symm p,p)
    have hOtherVertex : p ≠ otherVertex := by
      cases out
      · exact Ne.symm ha
      · exact hc
    have he : e ∈ K.edges := by cases out <;> assumption
    have hSide : e ∈ S.sides := by
      cases out
      · exact B.incoming p
      · exact B.outgoing p
    obtain ⟨z,hzD,hSeg,hVertical⟩ := ray_near_vertex_no_vertical_alignment hX hOtherVertex
      (Metric.ball_mem_nhds _ hr)
    have hzSide : z ∈ openSegment ℝ (P.pt e.1) (P.pt e.2) := by
      cases out
      · rw [openSegment_symm]
        exact hSeg
      · exact hSeg
    have hOther : z ∈ other out := by
      by_cases ht : 0 < orient a b c
      · simp only [other,ite_eq_left ht]
        cases out
        · change 0 < orient b c z
          change z ∈ openSegment ℝ b a at hSeg
          obtain ⟨u,v,_,hv,hSum,rfl⟩ := hSeg
          rw [orientation_combination _ _ _ _ hSum,show orient b c b = 0 from by simp [orient],
            mul_zero,zero_add,← orient_cycle a b c]
          exact mul_pos hv ht
        · change 0 < orient a b z
          change z ∈ openSegment ℝ b c at hSeg
          obtain ⟨u,v,_,hv,hSum,rfl⟩ := hSeg
          rw [orientation_combination _ _ _ _ hSum,show orient a b b = 0 from by simp [orient,mul_comm],
            mul_zero,zero_add]
          exact mul_pos hv ht
      · simp [other,ht]
    have hZvertex (u : Fin n) : z ≠ P.pt u := fun hz => hVertical u (congrArg Prod.fst hz)
    have hOnly (f : Fin n × Fin n) (hf : f ∈ K.edges) (hDiff : f ≠ e) :
        z ∉ segment ℝ (P.pt f.1) (P.pt f.2) := by
      intro hzF
      rcases hEdges f hf with hSideF | rfl
      · exact hDiff ((S.uniqueSide e hSide f hSideF z hZvertex
          (openSegment_subset_segment ℝ _ _ hzSide) hzF).symm)
      · exact hAvoid (hBall₁ hzD) hzF
    have hNear : D ∩ other out ∈ 𝓝 z :=
      (Metric.isOpen_ball.inter (hOtherOpen out)).mem_nhds ⟨hzD,hOther⟩
    obtain ⟨w,hw,_,hPos,hW⟩ := K.nonzero_left_sample S hLeft hX hIncluded hExterior hFar
      hSide he hzSide hVertical hOnly hNear
    have hwGate : w ∈ gate out := by cases out <;> exact hPos
    exact ⟨w,⟨hw.1,hwGate,hw.2⟩,hW⟩
  let Q := openSegment ℝ b d
  have hCl : b ∈ closure Q := segment_subset_closure_openSegment (left_mem_segment ℝ b d)
  obtain ⟨x,hxD,hx⟩ := mem_closure_iff_nhds.mp hCl D (Metric.ball_mem_nhds _ hr)
  have hXIn : x ∈ R := hVis (openSegment_subset_segment ℝ _ _ hx)
  have hSigns := (hCorner x hxD).mp hXIn
  have hInNe : orient a b x ≠ 0 := by
    obtain ⟨u,v,_,hv,hSum,rfl⟩ := hx
    rw [orientation_combination _ _ _ _ hSum,show orient a b b = 0 from by simp [orient,mul_comm],mul_zero,zero_add]
    exact mul_ne_zero hv.ne' (hGP _ _ _ ha hPrev hNe)
  have hOutNe : orient b c x ≠ 0 := by
    obtain ⟨u,v,_,hv,hSum,rfl⟩ := hx
    rw [orientation_combination _ _ _ _ hSum,show orient b c b = 0 from by simp [orient],mul_zero,zero_add]
    exact mul_ne_zero hv.ne' (hGP _ _ _ hc hNe hNext)
  have hXpatch : ∃ out, x ∈ patch out := by
    by_cases ht : 0 < orient a b c
    · rw [ite_eq_left ht] at hSigns
      have h₁ := lt_of_le_of_ne hSigns.1 (Ne.symm hInNe)
      have h₂ := lt_of_le_of_ne hSigns.2 (Ne.symm hOutNe)
      refine ⟨true,hxD,h₂,?_⟩
      simpa [other,gate,ht] using h₁
    · rw [ite_eq_right ht] at hSigns
      rcases hSigns with hn | hn
      · exact ⟨false,hxD,lt_of_le_of_ne hn (Ne.symm hInNe),by simp [other,ht]⟩
      · exact ⟨true,hxD,lt_of_le_of_ne hn (Ne.symm hOutNe),by simp [other,ht]⟩
  obtain ⟨out,hxPatch⟩ := hXpatch
  obtain ⟨w,hwPatch,hwW⟩ := hSample out
  exact ⟨x,hx,fun he => hwW ((K.winding_constant_on hX (hPatchConvex out).isPreconnected
    (hPatchOff out) hwPatch hxPatch).trans he)⟩

/-- Two visible vertex chords with alternating endpoints on the boundary cross properly. -/
theorem alternating_visible_chords_cross {S : PolygonSides P R} (B : S.CyclicBoundary)
    (hLeft : S.LeftNeighborhood) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun p => (P.pt p).1) (hExterior : IsPreconnected Rᶜ)
    (hFar : ∃ z ∉ R, ∀ u, z.1 < (P.pt u).1)
    (C : BoundaryOrder n) (hNextEq : ∀ p, C.next p = B.next p)
    (root : Fin n) {lo hi j k : Fin n} (hlo : lo < j) (hhi : j < hi) (hk : k < lo ∨ hi < k)
    (hAB : Sees R (P.pt (C.fromRoot root lo)) (P.pt (C.fromRoot root hi)))
    (hPQ : Sees R (P.pt (C.fromRoot root j)) (P.pt (C.fromRoot root k))) :
    VisibilityTest.Crosses (P.pt (C.fromRoot root lo)) (P.pt (C.fromRoot root hi))
      (P.pt (C.fromRoot root j)) (P.pt (C.fromRoot root k)) := by
  let order := C.fromRoot root
  let a := order lo
  let b := order hi
  let p := order j
  let q := order k
  let closing : Fin n × Fin n := (b,a)
  let K := cutTrace C root lo hi (hlo.trans hhi)
  change VisibilityTest.Crosses (P.pt a) (P.pt b) (P.pt p) (P.pt q)
  by_contra hNoCross
  have hab : a ≠ b := fun h => (hlo.trans hhi).ne (order.injective h)
  have hpq : p ≠ q := by
    intro h
    have hEq := order.injective h
    rcases hk with hk | hk
    · exact ((hk.trans hlo).ne hEq.symm)
    · exact ((hhi.trans hk).ne hEq)
  have hCloseAdj : B.next a ≠ b ∧ B.next b ≠ a := by
    simpa only [a,b,order,hNextEq] using cutTrace_endpoints_not_adjacent C root lo hi hlo hhi hk
  have hOtherAdj : B.next p ≠ q ∧ B.next q ≠ p := by
    rcases hk with hk | hk
    · have he := cutTrace_endpoints_not_adjacent C root k j hk hlo (Or.inr hhi)
      exact ⟨by simpa only [p,q,order,hNextEq] using he.2,by simpa only [p,q,order,hNextEq] using he.1⟩
    · simpa only [p,q,order,hNextEq] using cutTrace_endpoints_not_adjacent C root j k hhi hk (Or.inl hlo)
  have hABint := diagonal_open_interior S hGP hab hAB (not_side_of_nonadjacent B hab hCloseAdj.1)
    (not_side_of_nonadjacent B (Ne.symm hab) hCloseAdj.2)
  have hPQint := diagonal_open_interior S hGP hpq hPQ (not_side_of_nonadjacent B hpq hOtherAdj.1)
    (not_side_of_nonadjacent B (Ne.symm hpq) hOtherAdj.2)
  have hEdges (e : Fin n × Fin n) (he : e ∈ K.edges) : e ∈ S.sides ∨ e = closing := by
    rcases cutTrace_edge C root lo hi (hlo.trans hhi) he with h | ⟨v,rfl⟩
    · exact Or.inr h
    · apply Or.inl
      rw [hNextEq]
      exact B.outgoing v
  have hIncluded : K.support P ⊆ R := by
    rintro z ⟨e,he,hSeg⟩
    rcases hEdges e he with hSide | rfl
    · have h := frontier_subset_closure (S.onFrontier e hSide hSeg)
      rwa [S.closed.closure_eq] at h
    · apply hAB
      rwa [segment_symm]
  have hpCut : P.pt p ∉ segment ℝ (P.pt closing.1) (P.pt closing.2) := by
    intro hSeg
    have hBP : b ≠ p := fun he => hhi.ne (order.injective he).symm
    have hAP : a ≠ p := fun he => hlo.ne (order.injective he)
    exact hGP b a p (Ne.symm hab) hBP hAP (segment_collinear hSeg)
  have hPrev : B.next.symm p ≠ q := fun he =>
    hOtherAdj.2 ((congrArg B.next he.symm).trans (B.next.apply_symm_apply p))
  have hOut : (p,B.next p) ∈ K.edges := by
    simpa only [p,order,hNextEq] using cutTrace_outgoing C root lo hi (hlo.trans hhi) hlo.le hhi
  obtain ⟨prev,hIn,hPrevEq⟩ := cutTrace_incoming C root lo hi (hlo.trans hhi) hlo hhi.le
  have hPPrev : order prev = B.next.symm p := by
    apply B.next.injective
    rw [B.next.apply_symm_apply]
    simpa only [p,order,hNextEq] using hPrevEq
  have hIn' : (B.next.symm p,p) ∈ K.edges := by
    change (order prev,p) ∈ K.edges at hIn
    rwa [hPPrev] at hIn
  obtain ⟨x,hx,hWindX⟩ := K.nonzero_near_middle_vertex B hLeft hGP hX hExterior hFar closing hIncluded
    hEdges hpq hPrev hOtherAdj.1 hIn' hOut hpCut hPQ
  have hQOff : P.pt q ∉ K.support P := by
    rintro ⟨e,he,hSeg⟩
    obtain ⟨hFirst,hSecond⟩ := cutTrace_visits_only_interval C root lo hi (hlo.trans hhi) he
    have hb₁ : q ≠ e.1 := by
      intro heq
      rw [← heq] at hFirst
      change lo ≤ order.symm (order k) ∧ order.symm (order k) ≤ hi at hFirst
      rw [order.symm_apply_apply] at hFirst
      exact hk.elim (fun h => h.not_ge hFirst.1) (fun h => h.not_ge hFirst.2)
    have hb₂ : q ≠ e.2 := by
      intro heq
      rw [← heq] at hSecond
      change lo ≤ order.symm (order k) ∧ order.symm (order k) ≤ hi at hSecond
      rw [order.symm_apply_apply] at hSecond
      exact hk.elim (fun h => h.not_ge hSecond.1) (fun h => h.not_ge hSecond.2)
    exact hGP _ _ q (K.distinct e he) (Ne.symm hb₁) (Ne.symm hb₂) (segment_collinear hSeg)
  have hNearQ := K.winding_near_off_support hX hQOff
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp hNearQ
  have hQclose : P.pt q ∈ closure Rᶜ := by
    apply frontier_subset_closure
    rw [frontier_compl]
    exact S.vertices q
  obtain ⟨z,hzNear,hzOut⟩ := mem_closure_iff_nhds.mp hQclose _ (Metric.ball_mem_nhds _ hδ)
  have hWindQ := (hBall hzNear).symm.trans (K.winding_zero_exterior hX hIncluded hExterior hFar hzOut)
  have hChordClos : P.pt q ∈ closure (openSegment ℝ (P.pt p) (P.pt q)) :=
    segment_subset_closure_openSegment (right_mem_segment ℝ _ _)
  obtain ⟨y,hyNear,hy⟩ := mem_closure_iff_nhds.mp hChordClos _ (Metric.ball_mem_nhds _ hδ)
  have hWindY := (hBall hyNear).trans hWindQ
  have hChordOff : openSegment ℝ (P.pt p) (P.pt q) ⊆ (K.support P)ᶜ := by
    intro w hw hSupp
    have hwInt := hPQint hw
    obtain ⟨e,he,hAlong⟩ := hSupp
    rcases hEdges e he with hSide | rfl
    · exact (mem_frontier_iff_notMem_interior (interior_subset hwInt)).mp
        (S.onFrontier e hSide hAlong) hwInt
    · have hABseg : w ∈ segment ℝ (P.pt a) (P.pt b) := by rwa [segment_symm]
      have hNotA : P.pt a ≠ w := fun h =>
        (mem_frontier_iff_notMem_interior (interior_subset hwInt)).mp (h ▸ S.vertices a) hwInt
      have hNotB : P.pt b ≠ w := fun h =>
        (mem_frontier_iff_notMem_interior (interior_subset hwInt)).mp (h ▸ S.vertices b) hwInt
      have hABopen := mem_openSegment_of_ne_left_right hNotA hNotB hABseg
      have hAP : a ≠ p := fun h => hlo.ne (order.injective h)
      have hBP : b ≠ p := fun h => hhi.ne (order.injective h).symm
      have hAQ : a ≠ q := by
        intro he
        have hEq := order.injective he
        exact hk.elim (fun h => h.ne hEq.symm) (fun h => ((hlo.trans hhi).trans h).ne hEq)
      exact hNoCross (VisibilityTest.crosses_of_intersection hABopen hw
        (fun h => hGP a b p hab hAP hBP h.1)
        (fun h => hGP p q a hpq (Ne.symm hAP) (Ne.symm hAQ) h.1))
  exact hWindX ((K.winding_constant_on hX (convex_openSegment (𝕜 := ℝ) _ _).isPreconnected
    hChordOff hx hy).trans hWindY)

end
end ConvexLean.PolygonVisibility.PolygonWinding
