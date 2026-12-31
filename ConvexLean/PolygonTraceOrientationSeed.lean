import ConvexLean.PolygonOrientedTrace
import ConvexLean.PolygonCrosscutGeometry

/-! The signed winding values of a simple cut cycle are determined at any
of its original boundary edges. -/

namespace ConvexLean.PolygonVisibility.PolygonWinding

open scoped Topology BigOperators

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

theorem generic_open_edge_point (hX : Function.Injective fun i => (P.pt i).1)
    {a b : Fin n} (hNe : a ≠ b) :
    ∃ z ∈ openSegment ℝ (P.pt a) (P.pt b), ∀ i : Fin n, z.1 ≠ (P.pt i).1 := by
  let D := (P.pt b).1-(P.pt a).1
  have hD : D ≠ 0 := sub_ne_zero.mpr fun h => hNe (hX h.symm)
  let bad := Finset.univ.image fun i : Fin n => ((P.pt i).1-(P.pt a).1)/D
  obtain ⟨t,ht,hGood⟩ := (Set.Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).exists_notMem_finset bad
  refine ⟨(1-t) • P.pt a+t • P.pt b,⟨1-t,t,sub_pos.mpr ht.2,ht.1,by ring,rfl⟩,?_⟩
  intro i hi
  change (1-t)*(P.pt a).1+t*(P.pt b).1 = (P.pt i).1 at hi
  apply hGood
  apply Finset.mem_image.mpr
  refine ⟨i,Finset.mem_univ _,?_⟩
  apply (div_eq_iff hD).mpr
  dsimp [D]
  linear_combination -hi

private theorem open_edge_abscissa_bounds {a b z : Point} (hX : a.1 ≠ b.1)
    (hz : z ∈ openSegment ℝ a b) : min a.1 b.1 < z.1 ∧ z.1 < max a.1 b.1 := by
  obtain ⟨s,t,hs,ht,hSum,rfl⟩ := hz
  change min a.1 b.1 < s*a.1+t*b.1 ∧ s*a.1+t*b.1 < max a.1 b.1
  rcases lt_or_gt_of_ne hX with h | h
  · rw [min_eq_left h.le,max_eq_right h.le]
    have hLo : 0 < t*(b.1-a.1) := mul_pos ht (sub_pos.mpr h)
    have hHi : 0 < s*(b.1-a.1) := mul_pos hs (sub_pos.mpr h)
    constructor <;> nlinarith [congrArg (fun w => w*a.1) hSum,congrArg (fun w => w*b.1) hSum]
  · rw [min_eq_right h.le,max_eq_left h.le]
    have hLo : 0 < s*(a.1-b.1) := mul_pos hs (sub_pos.mpr h)
    have hHi : 0 < t*(a.1-b.1) := mul_pos ht (sub_pos.mpr h)
    constructor <;> nlinarith [congrArg (fun w => w*a.1) hSum,congrArg (fun w => w*b.1) hSum]

theorem Trace.open_edge_winding_jump_exact (K : Trace n)
    (hX : Function.Injective fun i => (P.pt i).1) (hIso : K.Isolated P)
    {e : Fin n × Fin n} (he : e ∈ K.edges) {z : Point}
    (hz : z ∈ openSegment ℝ (P.pt e.1) (P.pt e.2)) (hGeneric : ∀ i, z.1 ≠ (P.pt i).1) :
    ∃ r > (0 : ℝ), ∀ d : ℝ, 0 < d → d < r →
      K.winding P (z.1,z.2-d) = K.winding P (z.1,z.2+d) +
        if (P.pt e.1).1 < (P.pt e.2).1 then 1 else -1 := by
  let a := P.pt e.1
  let b := P.pt e.2
  let rest := K.edges.erase e
  let total (y : Point) := ∑ f ∈ rest, edgeWeight (P.pt f.1) (P.pt f.2) y
  have hDx : b.1 ≠ a.1 := fun h => K.distinct e he (hX h.symm)
  have hOn : z.2 = height a b z.1 := by
    have h := segment_collinear (openSegment_subset_segment ℝ _ _ hz)
    rw [orient_eq_height hDx,mul_eq_zero] at h
    exact sub_eq_zero.mp (h.resolve_left (sub_ne_zero.mpr hDx))
  have hStable : total =ᶠ[𝓝 z] fun _ => total z := by
    have hOne (f : Fin n × Fin n) (hf : f ∈ rest) :
        edgeWeight (P.pt f.1) (P.pt f.2) =ᶠ[𝓝 z] fun _ => edgeWeight (P.pt f.1) (P.pt f.2) z := by
      obtain ⟨hNe,hIn⟩ := Finset.mem_erase.mp hf
      exact edgeWeight_near_off_edge (fun h => K.distinct f hIn (hX h.symm))
        (hGeneric f.1) (hGeneric f.2) (hIso e he z hz f hIn hNe)
    filter_upwards [(Filter.eventually_all_finset rest).mpr hOne] with y hy
    exact Finset.sum_congr rfl hy
  obtain ⟨r,hr,hNear⟩ := Metric.mem_nhds_iff.mp hStable
  refine ⟨r,hr,fun d hd hSmall => ?_⟩
  have hLow := hNear (point_below_in_ball z hd hSmall)
  have hHigh := hNear (point_above_in_ball z hd hSmall)
  have hSplit (y : Point) : K.winding P y = total y+edgeWeight a b y :=
    (Finset.sum_erase_add _ _ he).symm
  rw [hSplit,hSplit,show total (z.1,z.2-d) = total z from hLow,show total (z.1,z.2+d) = total z from hHigh]
  have hBelow : z.2-d < height a b z.1 := by rw [← hOn]; linarith
  have hAbove : ¬ z.2+d < height a b z.1 := by rw [← hOn]; linarith
  obtain ⟨hLo,hHi⟩ := open_edge_abscissa_bounds hDx.symm hz
  change total z + (if z.2-d < height a b z.1 then
    (if a.1 ≤ z.1 then (1 : ℤ) else 0) - (if b.1 ≤ z.1 then 1 else 0) else 0) =
    total z + (if z.2+d < height a b z.1 then
    (if a.1 ≤ z.1 then (1 : ℤ) else 0) - (if b.1 ≤ z.1 then 1 else 0) else 0) +
    if a.1 < b.1 then 1 else -1
  rcases lt_or_gt_of_ne hDx.symm with h | h
  · have ha : a.1 ≤ z.1 := (min_eq_left h.le ▸ hLo).le
    have hb : ¬ b.1 ≤ z.1 := not_le.mpr (max_eq_right h.le ▸ hHi)
    simp [hBelow,hAbove,ha,hb,h]
  · have ha : ¬ a.1 ≤ z.1 := not_le.mpr (max_eq_left h.le ▸ hHi)
    have hb : b.1 ≤ z.1 := (min_eq_right h.le ▸ hLo).le
    rw [ite_eq_left hBelow,ite_eq_right hAbove]
    simp [ha,hb,h.not_gt,sub_eq_add_neg]

theorem Trace.seed_from_parent_side (S : PolygonSides P R) (hLeft : S.LeftNeighborhood)
    (K : Trace n) (hX : Function.Injective fun i => (P.pt i).1) (hIso : K.Isolated P)
    (hIn : K.support P ⊆ R) (hExterior : IsPreconnected Rᶜ)
    (hFar : ∃ z ∉ R, ∀ i, z.1 < (P.pt i).1)
    {e : Fin n × Fin n} (he : e ∈ K.edges) (hSide : e ∈ S.sides) :
    ∃ z ∈ openSegment ℝ (P.pt e.1) (P.pt e.2), K.LeftEdgeWindingAt P e z (-1) ∧
      K.reversed.LeftEdgeWindingAt P (e.2,e.1) z 0 := by
  obtain ⟨z,hz,hGeneric⟩ := generic_open_edge_point hX (K.distinct e he)
  obtain ⟨v,hGerm⟩ := K.left_edge_winding_exists hX he
    (openSegment_subset_segment ℝ _ _ hz) (hIso e he z hz)
  obtain ⟨r,hr,hLocal⟩ := hGerm
  obtain ⟨s,hs,hParent⟩ := hLeft e hSide z hz
  obtain ⟨t,ht,hJump⟩ := K.open_edge_winding_jump_exact hX hIso he hz hGeneric
  let d := min r (min s t) / 2
  have hMin := lt_min hr (lt_min hs ht)
  have hd : 0 < d := half_pos hMin
  have hSmall := half_lt_self hMin
  have hR : d < r := hSmall.trans_le (min_le_left _ _)
  have hS : d < s := hSmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hT : d < t := hSmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let p : Point := (z.1,z.2-d)
  let q : Point := (z.1,z.2+d)
  let a := P.pt e.1
  let b := P.pt e.2
  have hOn := segment_collinear (openSegment_subset_segment ℝ _ _ hz)
  have hP : orient a b p = (b.1-a.1)*(-d) := by
    rw [orient_vertical_move hOn (show p.1 = z.1 from rfl)]
    congr 1
    dsimp [p]
    ring
  have hQ : orient a b q = (b.1-a.1)*d := by
    rw [orient_vertical_move hOn (show q.1 = z.1 from rfl)]
    congr 1
    dsimp [q]
    ring
  have hOut {y : Point} (hy : y ∈ Metric.ball z s) (hNeg : orient a b y < 0) : K.winding P y = 0 :=
    K.winding_zero_exterior hX hIn hExterior hFar ((hParent y hy).2 hNeg)
  have hVal : v = -1 := by
    have hEq := hJump d hd hT
    rcases lt_or_gt_of_ne (show a.1 ≠ b.1 from fun h => K.distinct e he (hX h)) with h | h
    · have hp : orient a b p < 0 := by rw [hP]; exact mul_neg_of_pos_of_neg (sub_pos.mpr h) (neg_neg_of_pos hd)
      have hq : 0 < orient a b q := by rw [hQ]; exact mul_pos (sub_pos.mpr h) hd
      change K.winding P p = K.winding P q+(if a.1 < b.1 then 1 else -1) at hEq
      rw [hOut (point_below_in_ball z hd hS) hp,hLocal q (point_above_in_ball z hd hR) hq,ite_eq_left h] at hEq
      omega
    · have hp : 0 < orient a b p := by rw [hP]; exact mul_pos_of_neg_of_neg (sub_neg.mpr h) (neg_neg_of_pos hd)
      have hq : orient a b q < 0 := by rw [hQ]; exact mul_neg_of_neg_of_pos (sub_neg.mpr h) hd
      change K.winding P p = K.winding P q+(if a.1 < b.1 then 1 else -1) at hEq
      rw [hLocal p (point_below_in_ball z hd hR) hp,hOut (point_above_in_ball z hd hS) hq,ite_eq_right h.not_gt] at hEq
      omega
  refine ⟨z,hz,?_,s,hs,fun y hy hSide => ?_⟩
  · rw [← hVal]
    exact ⟨r,hr,hLocal⟩
  · have hNeg : orient a b y < 0 := by
      have hPos : 0 < orient b a y := hSide
      rwa [orient_swap b a,neg_pos] at hPos
    rw [K.reversed_winding hX,hOut hy hNeg,neg_zero]

theorem Trace.oriented_of_parent_side {cycle : List (Fin n)} (hSimple : cycle.Nodup)
    (hLength : 3 ≤ cycle.length) (S : PolygonSides P R) (hLeft : S.LeftNeighborhood)
    (K : Trace n) (hK : K = ParentJournal.Trace.ofCycle cycle hSimple ((by decide : 2 ≤ 3).trans hLength))
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hIso : K.Isolated P) (hIn : K.support P ⊆ R) (hExterior : IsPreconnected Rᶜ)
    (hFar : ∃ z ∉ R, ∀ i, z.1 < (P.pt i).1)
    {e : Fin n × Fin n} (he : e ∈ K.edges) (hSide : e ∈ S.sides) : K.Oriented P := by
  obtain ⟨z,hz,hInward,hOutward⟩ := K.seed_from_parent_side S hLeft hX hIso hIn hExterior hFar he hSide
  have hLeftAll := left_edge_winding_cycle hSimple hLength hGP hX K hK hIso he hz hInward
  have heReverse := K.mem_reversed.mpr he
  have hzReverse : z ∈ openSegment ℝ (P.pt e.2) (P.pt e.1) := by rw [openSegment_symm]; exact hz
  have hRightAll := left_edge_winding_reversed_cycle hSimple hLength hGP hX K hK
    (K.open_edges_isolated_reversed hIso) heReverse hzReverse hOutward
  intro f hf w hw
  obtain ⟨r,hr,hR⟩ := hLeftAll f hf w hw
  have hwReverse : w ∈ openSegment ℝ (P.pt f.2) (P.pt f.1) := by rw [openSegment_symm]; exact hw
  obtain ⟨s,hs,hS⟩ := hRightAll (f.2,f.1) (K.mem_reversed.mpr hf) w hwReverse
  refine ⟨min r s,lt_min hr hs,fun y hy => ⟨?_,?_⟩⟩
  · exact hR y (Metric.ball_subset_ball (min_le_left _ _) hy)
  · intro hNeg
    have hPos : 0 < orient (P.pt f.2) (P.pt f.1) y := by
      rw [orient_swap (P.pt f.2) (P.pt f.1)]
      exact neg_pos.mpr hNeg
    have hZero := hS y (Metric.ball_subset_ball (min_le_right _ _) hy) hPos
    rwa [K.reversed_winding hX,neg_eq_zero] at hZero

end

end ConvexLean.PolygonVisibility.PolygonWinding
