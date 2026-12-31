import ConvexLean.PolygonLocalAngle
import Mathlib.Analysis.Convex.Topology

/-! The filled angle at an oriented polygon vertex is determined by its
    two incident sides. -/
namespace ConvexLean.PolygonVisibility

open Projection (GeneralPosition)
open scoped Topology

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

/-- An oriented side has its filled side on the left near each point of
    its open segment. -/
def PolygonSides.LeftNeighborhood (S : PolygonSides P R) : Prop :=
  ∀ e ∈ S.sides, ∀ y ∈ openSegment ℝ (P.pt e.1) (P.pt e.2),
    ∃ r > 0, ∀ z ∈ Metric.ball y r,
      (0 < orient (P.pt e.1) (P.pt e.2) z → z ∈ R) ∧
      (orient (P.pt e.1) (P.pt e.2) z < 0 → z ∉ R)

private def left (a b : Point) : Set Point := {z | 0 < orient a b z}

private theorem orient_continuous (a b : Point) : Continuous (orient a b) := by
  unfold orient
  fun_prop

private theorem convex_left (a b : Point) : Convex ℝ (left a b) := by
  intro u hu v hv r s hr hs hSum
  change 0 < orient a b u at hu
  change 0 < orient a b v at hv
  change 0 < orient a b (r • u + s • v)
  rw [orientation_combination _ _ _ _ hSum]
  let low := min (orient a b u) (orient a b v)
  have hLow : 0 < low := lt_min hu hv
  calc
    0 < low := hLow
    _ = r*low+s*low := by rw [← add_mul,hSum,one_mul]
    _ ≤ r*orient a b u+s*orient a b v :=
      add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hr)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hs)

private theorem along_orientation (a b x y : Point) {u : Point}
    (hu : u ∈ openSegment ℝ x y) (hx : 0 ≤ orient a b x) (hy : 0 < orient a b y) :
    0 < orient a b u := by
  obtain ⟨r,s,hr,hs,hSum,rfl⟩ := hu
  rw [orientation_combination _ _ _ _ hSum]
  exact add_pos_of_nonneg_of_pos (mul_nonneg hr.le hx) (mul_pos hs hy)

private theorem near_positive {a b x u : Point} {U : Set Point}
    (hU : U ∈ 𝓝 x) (hx : orient a b x = 0) (hu : 0 < orient a b u) :
    ∃ z ∈ U, 0 < orient a b z := by
  have h := segment_subset_closure_openSegment (left_mem_segment ℝ x u)
  obtain ⟨z,hz,hSeg⟩ := mem_closure_iff_nhds.mp h U hU
  exact ⟨z,hz,along_orientation _ _ _ _ hSeg hx.symm.le hu⟩

private theorem near_both_sides {a b x u : Point} {U : Set Point}
    (hU : U ∈ 𝓝 x) (hx : orient a b x = 0) (hu : orient a b u ≠ 0) :
    (∃ z ∈ U, 0 < orient a b z) ∧ (∃ z ∈ U, orient a b z < 0) := by
  let v := (2 : ℝ) • x + (-1 : ℝ) • u
  have hv : orient a b v = -orient a b u := by
    rw [orientation_combination a b x u (by norm_num),hx]
    ring
  have hx' : orient b a x = 0 := by rw [orient_swap b a,hx,neg_zero]
  have nearNeg {w : Point} (hw : orient a b w < 0) : ∃ z ∈ U, orient a b z < 0 := by
    have hw' : 0 < orient b a w := by rw [orient_swap b a]; exact neg_pos.mpr hw
    obtain ⟨z,hz,hPos⟩ := near_positive hU hx' hw'
    rw [orient_swap b a] at hPos
    exact ⟨z,hz,neg_pos.mp hPos⟩
  rcases lt_or_gt_of_ne hu with hn | hp
  · exact ⟨near_positive hU hx (hv.symm ▸ neg_pos.mpr hn),nearNeg hn⟩
  · exact ⟨near_positive hU hx hp,nearNeg (hv.symm ▸ neg_neg_of_pos hp)⟩

private theorem PolygonSides.local_incident (S : PolygonSides P R) (hGP : GeneralPosition P)
    {a p b : Fin n}
    (hEnds : ∀ e ∈ S.sides, (e.1 = p ∨ e.2 = p) → e = (a,p) ∨ e = (p,b)) :
    ∃ r > 0, ∀ z ∈ Metric.ball (P.pt p) r, z ∈ frontier R →
      z ∈ segment ℝ (P.pt a) (P.pt p) ∨ z ∈ segment ℝ (P.pt p) (P.pt b) := by
  let I := {e : Fin n × Fin n // e ∈ S.sides ∧ e.1 ≠ p ∧ e.2 ≠ p}
  let U := ⋃ e : I, segment ℝ (P.pt e.val.1) (P.pt e.val.2)
  have hU : IsClosed U := isClosed_iUnion_of_finite (fun e => closed_edge_segment (P.pt e.val.1) (P.pt e.val.2))
  have hp : P.pt p ∈ Uᶜ := by
    intro h
    obtain ⟨e,he⟩ := Set.mem_iUnion.mp h
    have ho := segment_collinear he
    rcases vertex_or_endpoint hGP (S.distinctEndpoints e.val e.property.1) ho with h1 | h2
    · exact e.property.2.1 h1.symm
    · exact e.property.2.2 h2.symm
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp (hU.isOpen_compl.mem_nhds hp)
  refine ⟨r,hr,fun z hz hFront => ?_⟩
  obtain ⟨e,he,hSeg⟩ := S.cover z hFront
  by_cases h : e.1 = p ∨ e.2 = p
  · rcases hEnds e he h with rfl | rfl
    · exact Or.inl hSeg
    · exact Or.inr hSeg
  · exact (hBall hz (Set.mem_iUnion.mpr
      ⟨⟨e,he,fun hh => h (Or.inl hh),fun hh => h (Or.inr hh)⟩,hSeg⟩)).elim

private theorem incident_signs {a p b z : Point}
    (h : z ∈ segment ℝ a p ∨ z ∈ segment ℝ p b) :
    (orient a p z = 0 ∧ ∃ t ≥ 0, orient p b z = t*orient a p b) ∨
      (orient p b z = 0 ∧ ∃ t ≥ 0, orient a p z = t*orient a p b) := by
  rcases h with h | h
  · refine Or.inl ⟨segment_collinear h,?_⟩
    obtain ⟨r,s,hr,_,hSum,rfl⟩ := h
    refine ⟨r,hr,?_⟩
    rw [orientation_combination _ _ _ _ hSum,← orient_cycle a p b]
    have hp0 : orient p b p = 0 := by simp [orient]
    rw [hp0,mul_zero,add_zero]
  · refine Or.inr ⟨segment_collinear h,?_⟩
    obtain ⟨r,s,_,hs,hSum,rfl⟩ := h
    refine ⟨s,hs,?_⟩
    have hp0 : orient a p p = 0 := by simp [orient,mul_comm]
    rw [orientation_combination _ _ _ _ hSum,hp0,mul_zero,zero_add]

private theorem incoming_strict_sign {a p b y : Point} (hy : y ∈ openSegment ℝ a p) :
    ∃ t > 0, orient p b y = t*orient a p b := by
  obtain ⟨r,s,hr,_,hSum,rfl⟩ := hy
  refine ⟨r,hr,?_⟩
  have hp0 : orient p b p = 0 := by simp [orient]
  rw [orientation_combination _ _ _ _ hSum,← orient_cycle a p b,hp0,mul_zero,add_zero]

private theorem opposite_turn_point (a p b : Point) {r : ℝ} (hr : 0 < r) :
    ∃ y ∈ Metric.ball p r, ∃ k > 0,
      orient a p y = -(k*orient a p b) ∧ orient p b y = -(k*orient a p b) := by
  let m := (1/2 : ℝ) • a + (1/2 : ℝ) • b
  let w := (2 : ℝ) • p + (-1 : ℝ) • m
  have hInM : orient a p m = (1/2)*orient a p b := by
    rw [orientation_combination a p a b (by norm_num)]
    simp [orient]
  have hOutM : orient p b m = (1/2)*orient a p b := by
    rw [orientation_combination p b a b (by norm_num),← orient_cycle a p b]
    simp [orient,mul_comm]
  have hInP : orient a p p = 0 := by simp [orient,mul_comm]
  have hOutP : orient p b p = 0 := by simp [orient]
  have hInW : orient a p w = -((1/2)*orient a p b) := by
    rw [orientation_combination a p p m (by norm_num),hInP,hInM]
    ring
  have hOutW : orient p b w = -((1/2)*orient a p b) := by
    rw [orientation_combination p b p m (by norm_num),hOutP,hOutM]
    ring
  have h := segment_subset_closure_openSegment (left_mem_segment ℝ p w)
  obtain ⟨y,hy,hSeg⟩ := mem_closure_iff_nhds.mp h _ (Metric.ball_mem_nhds p hr)
  refine ⟨y,hy,?_⟩
  obtain ⟨u,v,_,hv,hSum,rfl⟩ := hSeg
  refine ⟨v/2,div_pos hv (by norm_num),?_⟩
  rw [orientation_combination a p p w hSum,orientation_combination p b p w hSum,hInP,hOutP,hInW,hOutW]
  constructor <;> ring

private theorem locally_constant {U : Set Point} (hR : IsClosed R) (hConn : IsPreconnected U)
    (hFront : ∀ x ∈ U, x ∉ frontier R) : U ⊆ interior R ∨ U ⊆ Rᶜ := by
  have hCover : U ⊆ interior R ∪ Rᶜ := by
    intro x hx
    by_cases h : x ∈ R
    · exact Or.inl ((mem_interior_iff_notMem_frontier h).mpr (hFront _ hx))
    · exact Or.inr h
  have hDisj : Disjoint (interior R) Rᶜ := Set.disjoint_left.mpr fun _ h h' => h' (interior_subset h)
  exact hConn.subset_or_subset isOpen_interior hR.isOpen_compl hDisj hCover

/-- To orient a side it suffices to find filled points strictly to its left
    arbitrarily close to each point of its open segment. -/
theorem PolygonSides.leftNeighborhood_of_positive_samples (S : PolygonSides P R)
    (hGP : GeneralPosition P)
    (hPositive : ∀ e ∈ S.sides, ∀ y ∈ openSegment ℝ (P.pt e.1) (P.pt e.2),
      ∀ r > 0, ∃ z ∈ Metric.ball y r, z ∈ R ∧ 0 < orient (P.pt e.1) (P.pt e.2) z) :
    S.LeftNeighborhood := by
  intro e he y hy
  let a := P.pt e.1
  let b := P.pt e.2
  have hAB : a ≠ b := fun h => S.distinctEndpoints e he (P.distinct h)
  have hSeg := openSegment_subset_segment ℝ a b hy
  have hyOn := segment_collinear hSeg
  have hyFront := S.onFrontier e he hSeg
  have hNonvertex (i : Fin n) : y ≠ P.pt i := by
    intro h
    have hh : orient a b (P.pt i) = 0 := h ▸ hyOn
    rcases vertex_or_endpoint hGP (S.distinctEndpoints e he) hh with hi | hi
    · have he' : y = a := h.trans (congrArg P.pt hi)
      rw [he'] at hy
      exact hAB (left_mem_openSegment_iff.mp hy)
    · have he' : y = b := h.trans (congrArg P.pt hi)
      rw [he'] at hy
      exact hAB (right_mem_openSegment_iff.mp hy)
  obtain ⟨r,hr,hLine⟩ := S.localLine he hNonvertex hSeg
  obtain ⟨x,hx,hxR,hxPos⟩ := hPositive e he y hy r hr
  let D := Metric.ball y r
  let U := D ∩ left a b
  let V := D ∩ left b a
  have hD := point_ball_convex y r
  have hConnU : IsPreconnected U := (hD.inter (convex_left a b)).isPreconnected
  have hConnV : IsPreconnected V := (hD.inter (convex_left b a)).isPreconnected
  have hu : U ⊆ R := by
    have hNo (z : Point) (hz : z ∈ U) : z ∉ frontier R := fun hf =>
      (show 0 < orient a b z from hz.2).ne' (hLine z hz.1 hf)
    rcases locally_constant S.closed hConnU hNo with hh | hh
    · exact hh.trans interior_subset
    · exact (hh ⟨hx,hxPos⟩ hxR).elim
  have hv : V ⊆ Rᶜ := by
    have hNo (z : Point) (hz : z ∈ V) : z ∉ frontier R := by
      intro hf
      have hPos : 0 < orient b a z := hz.2
      rw [orient_swap b a,hLine z hz.1 hf,neg_zero] at hPos
      exact (lt_irrefl _ hPos).elim
    rcases locally_constant S.closed hConnV hNo with hh | hh
    · have hFill : D ⊆ R := by
        intro z hz
        rcases lt_trichotomy (orient a b z) 0 with hl | h0 | hp
        · have hNeg : 0 < orient b a z := by rw [orient_swap b a]; exact neg_pos.mpr hl
          exact interior_subset (hh ⟨hz,hNeg⟩)
        · have hSeg' : openSegment ℝ z x ⊆ R := fun w hw => hu
            ⟨hD.segment_subset hz hx (openSegment_subset_segment ℝ z x hw),
              along_orientation a b z x hw h0.symm.le hxPos⟩
          exact closure_minimal hSeg' S.closed (segment_subset_closure_openSegment (left_mem_segment ℝ z x))
        · exact hu ⟨hz,hp⟩
      have hIn : y ∈ interior R := mem_interior_iff_mem_nhds.mpr
        (Filter.mem_of_superset (Metric.ball_mem_nhds y hr) hFill)
      exact ((mem_interior_iff_notMem_frontier (interior_subset hIn)).mp hIn hyFront).elim
    · exact hh
  refine ⟨r,hr,fun z hz => ⟨fun h => hu ⟨hz,h⟩,?_⟩⟩
  intro h
  apply hv ⟨hz,?_⟩
  change 0 < orient b a z
  rw [orient_swap b a]
  exact neg_pos.mpr h

private theorem corner_samples {a p b : Point} {r : ℝ} (hr : 0 < r)
    (hTurn : orient a p b ≠ 0)
    (hLeft : ∀ y ∈ openSegment ℝ a p, ∃ δ > 0, ∀ z ∈ Metric.ball y δ,
      (0 < orient a p z → z ∈ R) ∧ (orient a p z < 0 → z ∉ R)) :
    (∃ u ∈ Metric.ball p r, u ∈ R ∧ 0 < orient a p u ∧ 0 < orient a p b * orient p b u) ∧
      ∃ v ∈ Metric.ball p r, v ∉ R ∧ orient a p v < 0 ∧ 0 < orient a p b * orient p b v := by
  have hp := segment_subset_closure_openSegment (right_mem_segment ℝ a p)
  obtain ⟨y,hy,hSeg⟩ := mem_closure_iff_nhds.mp hp _ (Metric.ball_mem_nhds p hr)
  obtain ⟨δ,hδ,hSample⟩ := hLeft y hSeg
  obtain ⟨k,hK,hO⟩ := incoming_strict_sign hSeg
  let s := orient a p b
  let U := Metric.ball p r ∩ Metric.ball y δ ∩ {z | 0 < s * orient p b z}
  have hY : y ∈ U := by
    refine ⟨⟨hy,Metric.mem_ball_self hδ⟩,?_⟩
    change 0 < s*orient p b y
    rw [hO]
    change 0 < s*(k*s)
    rw [mul_left_comm s k]
    exact mul_pos hK (mul_self_pos.mpr hTurn)
  have hOpen : IsOpen U := (Metric.isOpen_ball.inter Metric.isOpen_ball).inter
    (isOpen_lt continuous_const (continuous_const.mul (orient_continuous p b)))
  have hyZero := segment_collinear (openSegment_subset_segment ℝ a p hSeg)
  obtain ⟨⟨u,hu,hU⟩,⟨v,hv,hV⟩⟩ := near_both_sides (hOpen.mem_nhds hY) hyZero hTurn
  exact ⟨⟨u,hu.1.1,(hSample u hu.1.2).1 hU,hU,hu.2⟩,
    ⟨v,hv.1.1,(hSample v hv.1.2).2 hV,hV,hv.2⟩⟩

theorem filled_corner {a p b : Point} {r : ℝ} (hR : IsClosed R) (hr : 0 < r)
    (hTurn : orient a p b ≠ 0)
    (hFront : ∀ z ∈ Metric.ball p r, z ∈ frontier R →
      z ∈ segment ℝ a p ∨ z ∈ segment ℝ p b)
    (hLeft : ∀ y ∈ openSegment ℝ a p, ∃ δ > 0, ∀ z ∈ Metric.ball y δ,
      (0 < orient a p z → z ∈ R) ∧ (orient a p z < 0 → z ∉ R))
    {z : Point} (hz : z ∈ Metric.ball p r) :
    z ∈ R ↔ if 0 < orient a p b then 0 ≤ orient a p z ∧ 0 ≤ orient p b z
      else 0 ≤ orient a p z ∨ 0 ≤ orient p b z := by
  let D := Metric.ball p r
  let ip := D ∩ left a p
  let op := D ∩ left p b
  let im := D ∩ left p a
  let om := D ∩ left b p
  let inside := if 0 < orient a p b then ip ∩ op else ip ∪ op
  let outside := if 0 < orient a p b then im ∪ om else im ∩ om
  have hD := point_ball_convex p r
  have hip : Convex ℝ ip := hD.inter (convex_left a p)
  have hop : Convex ℝ op := hD.inter (convex_left p b)
  have him : Convex ℝ im := hD.inter (convex_left p a)
  have hom : Convex ℝ om := hD.inter (convex_left b p)
  have hInside {x : Point} (hx : x ∈ D) : x ∈ inside ↔
      if 0 < orient a p b then 0 < orient a p x ∧ 0 < orient p b x
        else 0 < orient a p x ∨ 0 < orient p b x := by
    by_cases ht : 0 < orient a p b <;> simp [inside,ht,ip,op,left,hx]
  have hOutside {x : Point} (hx : x ∈ D) : x ∈ outside ↔
      if 0 < orient a p b then orient a p x < 0 ∨ orient p b x < 0
        else orient a p x < 0 ∧ orient p b x < 0 := by
    by_cases ht : 0 < orient a p b <;>
      simp [outside,ht,im,om,left,hx,orient_swap p a x,orient_swap b p x]
  have hID : inside ⊆ D := by
    have hp : ip ⊆ D := Set.inter_subset_left
    have hq : op ⊆ D := Set.inter_subset_left
    by_cases ht : 0 < orient a p b
    · simp only [inside,ite_eq_left ht]
      exact Set.inter_subset_left.trans hp
    · simp only [inside,ite_eq_right ht]
      exact Set.union_subset hp hq
  have hOD : outside ⊆ D := by
    have hp : im ⊆ D := Set.inter_subset_left
    have hq : om ⊆ D := Set.inter_subset_left
    by_cases ht : 0 < orient a p b
    · simp only [outside,ite_eq_left ht]
      exact Set.union_subset hp hq
    · simp only [outside,ite_eq_right ht]
      exact Set.inter_subset_left.trans hp
  obtain ⟨w,hw,k,hk,hwI,hwO⟩ := opposite_turn_point a p b hr
  have hConnIn : IsPreconnected inside := by
    by_cases ht : 0 < orient a p b
    · simp only [inside,ite_eq_left ht]
      exact (hip.inter hop).isPreconnected
    · have hNeg : orient a p b < 0 := lt_of_le_of_ne (le_of_not_gt ht) hTurn
      have hPos := neg_pos.mpr (mul_neg_of_pos_of_neg hk hNeg)
      have hwIn : w ∈ left a p := by
        change 0 < orient a p w
        rw [hwI]
        exact hPos
      have hwOut : w ∈ left p b := by
        change 0 < orient p b w
        rw [hwO]
        exact hPos
      simp only [inside,ite_eq_right ht]
      exact IsPreconnected.union' ⟨w,⟨hw,hwIn⟩,⟨hw,hwOut⟩⟩ hip.isPreconnected hop.isPreconnected
  have hConnOut : IsPreconnected outside := by
    by_cases ht : 0 < orient a p b
    · have hPos := mul_pos hk ht
      have hwIn : 0 < orient p a w := by rw [orient_swap p a w,hwI,neg_neg]; exact hPos
      have hwOut : 0 < orient b p w := by rw [orient_swap b p w,hwO,neg_neg]; exact hPos
      simp only [outside,ite_eq_left ht]
      exact IsPreconnected.union' ⟨w,⟨hw,hwIn⟩,⟨hw,hwOut⟩⟩ him.isPreconnected hom.isPreconnected
    · simp only [outside,ite_eq_right ht]
      exact (him.inter hom).isPreconnected
  have hExclusion {x : Point} (hx : x ∈ D) (hf : x ∈ frontier R) : x ∉ inside ∧ x ∉ outside := by
    rcases incident_signs (hFront x hx hf) with ⟨hZero,t,ht,hOther⟩ | ⟨hZero,t,ht,hOther⟩
    · by_cases h : 0 < orient a p b
      · have hSign := mul_nonneg ht h.le
        simp only [hInside hx,hOutside hx,ite_eq_left h,hZero,hOther,lt_self_iff_false,false_and,false_or,
          not_false_eq_true,true_and]
        exact not_lt_of_ge hSign
      · have hSign := mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt h)
        simp only [hInside hx,hOutside hx,ite_eq_right h,hZero,hOther,lt_self_iff_false,false_and,false_or,
          not_false_eq_true,and_true]
        exact not_lt_of_ge hSign
    · by_cases h : 0 < orient a p b
      · have hSign := mul_nonneg ht h.le
        simp only [hInside hx,hOutside hx,ite_eq_left h,hZero,hOther,lt_self_iff_false,and_false,or_false,
          not_false_eq_true,true_and]
        exact not_lt_of_ge hSign
      · have hSign := mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt h)
        simp only [hInside hx,hOutside hx,ite_eq_right h,hZero,hOther,lt_self_iff_false,and_false,or_false,
          not_false_eq_true,and_true]
        exact not_lt_of_ge hSign
  obtain ⟨⟨u,hu,huR,huI,huO⟩,⟨v,hv,hvR,hvI,hvO⟩⟩ := corner_samples hr hTurn hLeft
  have huInside : u ∈ inside := by
    apply (hInside hu).mpr
    by_cases ht : 0 < orient a p b
    · rw [ite_eq_left ht]
      exact ⟨huI,pos_of_mul_pos_right huO ht.le⟩
    · rw [ite_eq_right ht]
      exact Or.inl huI
  have hvOutside : v ∈ outside := by
    apply (hOutside hv).mpr
    by_cases ht : 0 < orient a p b
    · rw [ite_eq_left ht]
      exact Or.inl hvI
    · rw [ite_eq_right ht]
      refine ⟨hvI,?_⟩
      rcases mul_pos_iff.mp hvO with hs | hs
      · exact (ht hs.1).elim
      · exact hs.2
  have inRegion : inside ⊆ R := by
    rcases locally_constant hR hConnIn (fun x hx hf => (hExclusion (hID hx) hf).1 hx) with hh | hh
    · exact hh.trans interior_subset
    · exact (hh huInside huR).elim
  have outRegion : outside ⊆ Rᶜ := by
    rcases locally_constant hR hConnOut (fun x hx hf => (hExclusion (hOD hx) hf).2 hx) with hh | hh
    · exact (hvR (interior_subset (hh hvOutside))).elim
    · exact hh
  constructor
  · intro hzR
    by_cases ht : 0 < orient a p b
    · rw [ite_eq_left ht]
      by_contra! h
      have hout : orient a p z < 0 ∨ orient p b z < 0 := by
        by_cases hi : 0 ≤ orient a p z
        · exact Or.inr (h hi)
        · exact Or.inl (not_le.mp hi)
      exact outRegion ((hOutside hz).mpr (by simpa only [ite_eq_left ht] using hout)) hzR
    · rw [ite_eq_right ht]
      by_contra! h
      exact outRegion ((hOutside hz).mpr (by simpa only [ite_eq_right ht] using h)) hzR
  · intro hzClosed
    have hBoth : ∃ x ∈ D, 0 < orient a p x ∧ 0 < orient p b x := by
      by_cases ht : 0 < orient a p b
      · exact ⟨u,hu,huI,pos_of_mul_pos_right huO ht.le⟩
      · have hNeg : orient a p b < 0 := lt_of_le_of_ne (le_of_not_gt ht) hTurn
        have hPos := neg_pos.mpr (mul_neg_of_pos_of_neg hk hNeg)
        exact ⟨w,hw,hwI.symm ▸ hPos,hwO.symm ▸ hPos⟩
    obtain ⟨x,hx,hxI,hxO⟩ := hBoth
    have hSeg : openSegment ℝ z x ⊆ R := by
      intro y hy
      have hyD := hD.segment_subset hz hx (openSegment_subset_segment ℝ z x hy)
      apply inRegion ((hInside hyD).mpr ?_)
      by_cases ht : 0 < orient a p b
      · rw [ite_eq_left ht] at hzClosed ⊢
        exact ⟨along_orientation _ _ _ _ hy hzClosed.1 hxI,along_orientation _ _ _ _ hy hzClosed.2 hxO⟩
      · rw [ite_eq_right ht] at hzClosed ⊢
        exact hzClosed.imp (fun h => along_orientation _ _ _ _ hy h hxI)
          (fun h => along_orientation _ _ _ _ hy h hxO)
    exact closure_minimal hSeg hR (segment_subset_closure_openSegment (left_mem_segment ℝ z x))

/-- The complete filled ball around a vertex, in terms of its two incident sides. -/
theorem PolygonSides.vertex_filled_ball (S : PolygonSides P R) (hLeft : S.LeftNeighborhood)
    (hGP : GeneralPosition P) {a p b : Fin n} (hA : (a,p) ∈ S.sides) (hB : (p,b) ∈ S.sides)
    (hDistinct : a ≠ b)
    (hEnds : ∀ e ∈ S.sides, (e.1 = p ∨ e.2 = p) → e = (a,p) ∨ e = (p,b)) :
    ∃ r > 0, ∀ x ∈ Metric.ball (P.pt p) r, x ∈ R ↔
      if 0 < orient (P.pt a) (P.pt p) (P.pt b) then
        0 ≤ orient (P.pt a) (P.pt p) x ∧ 0 ≤ orient (P.pt p) (P.pt b) x
      else 0 ≤ orient (P.pt a) (P.pt p) x ∨ 0 ≤ orient (P.pt p) (P.pt b) x := by
  obtain ⟨r,hr,hNear⟩ := S.local_incident hGP hEnds
  have ha : a ≠ p := S.distinctEndpoints (a,p) hA
  have hb : b ≠ p := (S.distinctEndpoints (p,b) hB).symm
  have hTurn := hGP a p b ha hDistinct hb.symm
  exact ⟨r,hr,fun x hx => filled_corner S.closed hr hTurn hNear (hLeft (a,p) hA) hx⟩

def PolygonSides.localAngle (S : PolygonSides P R) (hLeft : S.LeftNeighborhood)
    (hGP : GeneralPosition P) {a p b : Fin n} (hA : (a,p) ∈ S.sides) (hB : (p,b) ∈ S.sides)
    (hDistinct : a ≠ b)
    (hEnds : ∀ e ∈ S.sides, (e.1 = p ∨ e.2 = p) → e = (a,p) ∨ e = (p,b)) : LocalAngle P R p := by
  have ha : a ≠ p := S.distinctEndpoints (a,p) hA
  have hb : b ≠ p := (S.distinctEndpoints (p,b) hB).symm
  have hTurn : orient (P.pt a) (P.pt p) (P.pt b) ≠ 0 := hGP a p b ha hDistinct hb.symm
  refine ⟨a,b,ha,hb,hDistinct,?_⟩
  obtain ⟨r, hr, hLocal⟩ := S.local_incident hGP hEnds
  refine ⟨r, hr, ?_⟩
  intro x hx _
  exact filled_corner S.closed hr hTurn hLocal (hLeft (a,p) hA) hx

end
end ConvexLean.PolygonVisibility
