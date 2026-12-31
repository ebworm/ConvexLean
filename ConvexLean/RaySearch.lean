import ConvexLean.Geometry
import Mathlib.Data.Finset.Max

/-! Geometric correctness of the first-visible-neighbor ray queries in
    Section 4.1. Finite blocks contain their real vertices; padded positions
    are not vertices of the terrain. -/
noncomputable section
namespace ConvexLean.RaySearch

structure Terrain (V : Type*) [LinearOrder V] where
  pt : V → Point
  x_strict : StrictMono (fun i => (pt i).1)

structure Ray where
  slope : ℝ
  offset : ℝ

def Ray.Hits (r : Ray) (q : Point) : Prop := r.slope * q.1 + r.offset < q.2

def through (p q : Point) : Ray := ⟨ConvexLean.slope p q, p.2 - ConvexLean.slope p q * p.1⟩

theorem through_hits_iff_slope {p q z : Point} (hz : p.1 < z.1) :
    (through p q).Hits z ↔ ConvexLean.slope p q < ConvexLean.slope p z := by
  unfold Ray.Hits through
  change slope p q * z.1 + (p.2 - slope p q * p.1) < z.2 ↔
    slope p q < (z.2 - p.2) / (z.1 - p.1)
  rw [lt_div_iff₀ (sub_pos.mpr hz)]
  constructor <;> intro h <;> nlinarith only [h]

variable {V : Type*} [LinearOrder V]

def Terrain.Visible (T : Terrain V) (p z : V) : Prop :=
  p < z ∧ ∀ w, p < w → w < z → slope (T.pt p) (T.pt w) < slope (T.pt p) (T.pt z)

theorem Terrain.visible_iff_chord (T : Terrain V) {p z : V} :
    T.Visible p z ↔ p < z ∧ ∀ w, p < w → w < z → (T.pt w).2 <
      height (T.pt p) (T.pt z) (T.pt w).1 := by
  unfold Terrain.Visible
  apply and_congr_right
  intro _
  apply forall_congr'
  intro w
  apply imp_congr_right
  intro hw
  apply imp_congr_right
  intro _
  unfold height
  rw [slope, div_lt_iff₀ (sub_pos.mpr (T.x_strict hw))]
  constructor <;> intro h <;> linarith only [h]

def FirstIn (S : Finset V) (predicate : V → Prop) (z : V) : Prop :=
  z ∈ S ∧ predicate z ∧ ∀ w ∈ S, predicate w → z ≤ w

theorem firstIn_exists {S : Finset V} {predicate : V → Prop}
    (h : ∃ z ∈ S, predicate z) : ∃ z, FirstIn S predicate z := by
  classical
  let candidates := S.filter predicate
  obtain ⟨z, hz, hp⟩ := h
  have hCandidates : candidates.Nonempty := ⟨z, Finset.mem_filter.mpr ⟨hz, hp⟩⟩
  obtain ⟨w, hw, hMin⟩ := candidates.exists_min_image id hCandidates
  obtain ⟨hwS, hwP⟩ := Finset.mem_filter.mp hw
  exact ⟨w, hwS, hwP, fun v hv hp => hMin v (Finset.mem_filter.mpr ⟨hv, hp⟩)⟩

/-- The sibling blocks straddle a cut. Every intervening real terrain
    vertex seen by a right query is included in one of the two blocks. -/
structure Cut (p : V) (L R : Finset V) : Prop where
  after : ∀ z ∈ R, p < z
  before : ∀ w ∈ L, ∀ z ∈ R, w < z
  covers : ∀ z ∈ R, ∀ w, p < w → w < z → w ∈ L ∨ w ∈ R

structure LeftMaximum (T : Terrain V) (p : V) (L : Finset V) (r : V) : Prop where
  mem : r ∈ L
  after : p < r
  max : ∀ i ∈ L, p < i → slope (T.pt p) (T.pt i) ≤ slope (T.pt p) (T.pt r)

theorem first_ray_hit_first_visible (T : Terrain V) {p r v : V} {L R : Finset V}
    (cut : Cut p L R) (hMax : LeftMaximum T p L r)
    (hHit : FirstIn R (fun i => (through (T.pt p) (T.pt r)).Hits (T.pt i)) v) :
    FirstIn R (T.Visible p) v := by
  have hBeat : ∀ z ∈ R, T.Visible p z → (through (T.pt p) (T.pt r)).Hits (T.pt z) := by
    intro z hz hVisible
    exact (through_hits_iff_slope (T.x_strict (cut.after z hz))).mpr
      (hVisible.2 r hMax.after (cut.before r hMax.mem z hz))
  refine ⟨hHit.1, ⟨cut.after v hHit.1, ?_⟩, ?_⟩
  · intro w hpw hwv
    have hSlope := (through_hits_iff_slope (T.x_strict (cut.after v hHit.1))).mp hHit.2.1
    rcases cut.covers v hHit.1 w hpw hwv with hwL | hwR
    · exact (hMax.max w hwL hpw).trans_lt hSlope
    · have hn : ¬ (through (T.pt p) (T.pt r)).Hits (T.pt w) :=
        fun h => hwv.not_ge (hHit.2.2 w hwR h)
      have hLE := le_of_not_gt (mt (through_hits_iff_slope (T.x_strict hpw)).mpr hn)
      exact hLE.trans_lt hSlope
  · exact fun w hw hVis => hHit.2.2 w hw (hBeat w hw hVis)

/-- The first rightward record after a nonempty left prefix is the first
    vertex strictly above the ray through a left maximum. -/
theorem first_visible_iff_first_ray_hit (T : Terrain V) {p r v : V} {L R : Finset V}
    (cut : Cut p L R) (hMax : LeftMaximum T p L r) :
    FirstIn R (T.Visible p) v ↔
      FirstIn R (fun i => (through (T.pt p) (T.pt r)).Hits (T.pt i)) v := by
  refine ⟨?_, first_ray_hit_first_visible T cut hMax⟩
  intro hV
  have hHit : (through (T.pt p) (T.pt r)).Hits (T.pt v) :=
    (through_hits_iff_slope (T.x_strict (cut.after v hV.1))).mpr
      (hV.2.1.2 r hMax.after (cut.before r hMax.mem v hV.1))
  obtain ⟨w, hw⟩ := firstIn_exists
    (predicate := fun i => (through (T.pt p) (T.pt r)).Hits (T.pt i)) ⟨v, hV.1, hHit⟩
  have hwVisible := first_ray_hit_first_visible T cut hMax hw
  have he := (hw.2.2 v hV.1 hHit).antisymm (hV.2.2 w hwVisible.1 hwVisible.2.1)
  exact he ▸ hw

/-- Without a left successor, the first visible right endpoint is the first
    real vertex of the sibling block. -/
theorem first_visible_no_left (T : Terrain V) {p v : V} {L R : Finset V}
    (cut : Cut p L R) (hNoLeft : ∀ z ∈ L, ¬ p < z) :
    FirstIn R (T.Visible p) v ↔ FirstIn R (fun _ => True) v := by
  have hMinVisible : ∀ z, FirstIn R (fun _ => True) z → T.Visible p z := by
    intro z hz
    refine ⟨cut.after z hz.1, ?_⟩
    intro w hpw hwz
    rcases cut.covers z hz.1 w hpw hwz with hwL | hwR
    · exact (hNoLeft w hwL hpw).elim
    · exact (hwz.not_ge (hz.2.2 w hwR trivial)).elim
  constructor
  · intro hv
    obtain ⟨w, hw⟩ := firstIn_exists (predicate := fun _ => True) ⟨v, hv.1, trivial⟩
    have he := (hw.2.2 v hv.1 trivial).antisymm (hv.2.2 w hw.1 (hMinVisible w hw))
    exact he ▸ hw
  · intro hv
    exact ⟨hv.1, hMinVisible v hv, fun w hw _ => hv.2.2 w hw trivial⟩

/-- The earliest among all maximum-slope successors; ties do not set a
    new strict record. -/
structure EarliestSlopeMaximum (T : Terrain V) (p : V) (S : Finset V) (m : V) : Prop where
  mem : m ∈ S
  after : p < m
  max : ∀ v ∈ S, p < v → slope (T.pt p) (T.pt v) ≤ slope (T.pt p) (T.pt m)
  earliest : ∀ v ∈ S, p < v → slope (T.pt p) (T.pt v) = slope (T.pt p) (T.pt m) → m ≤ v

theorem earliestSlopeMaximum_exists (T : Terrain V) {p : V} {S : Finset V}
    (h : ∃ v ∈ S, p < v) : ∃ m, EarliestSlopeMaximum T p S m := by
  classical
  let eligible := S.filter (fun i => p < i)
  obtain ⟨z, hz, hp⟩ := h
  have hEligible : eligible.Nonempty := ⟨z, Finset.mem_filter.mpr ⟨hz, hp⟩⟩
  let lam (i : V) := slope (T.pt p) (T.pt i)
  obtain ⟨r, hr, hMax⟩ := eligible.exists_max_image lam hEligible
  let tied := eligible.filter (fun i => lam i = lam r)
  obtain ⟨m, hm, hMin⟩ := tied.exists_min_image id ⟨r, Finset.mem_filter.mpr ⟨hr, rfl⟩⟩
  obtain ⟨hmE, hmlam⟩ := Finset.mem_filter.mp hm
  obtain ⟨hmS, hmP⟩ := Finset.mem_filter.mp hmE
  refine ⟨m, hmS, hmP, ?_, ?_⟩
  · intro v hv hP
    exact (hMax v (Finset.mem_filter.mpr ⟨hv, hP⟩)).trans_eq hmlam.symm
  · intro v hv hP hEq
    exact hMin v (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hv, hP⟩, hEq.trans hmlam⟩)

/-- For a consecutive interval of real vertices, the earliest maximizer is
    the last strict slope record. This form makes the prefix hypothesis
    explicit, so it also applies to intervals with empty padded positions. -/
theorem earliestSlopeMaximum_lastVisible (T : Terrain V) {p m : V} {S : Finset V}
    (hComplete : ∀ z ∈ S, ∀ w, p < w → w < z → w ∈ S)
    (h : EarliestSlopeMaximum T p S m) :
    T.Visible p m ∧ ∀ v ∈ S, T.Visible p v → v ≤ m := by
  constructor
  · refine ⟨h.after, fun w hw hwm => ?_⟩
    have hwS := hComplete m h.mem w hw hwm
    exact lt_of_le_of_ne (h.max w hwS hw) (fun he => hwm.not_ge (h.earliest w hwS hw he))
  · intro v hv hvis
    by_contra! hMv
    exact (hvis.2 m h.after hMv).not_ge (h.max v hv hvis.1)

theorem active_iff_maximum_in_right (T : Terrain V) {p m : V} {L R : Finset V}
    (cut : Cut p L R) (hm : EarliestSlopeMaximum T p (L ∪ R) m) :
    (∃ z ∈ R, T.Visible p z) ↔ m ∈ R := by
  constructor
  · rintro ⟨z, hz, hVisible⟩
    by_contra hn
    have hmL := (Finset.mem_union.mp hm.mem).resolve_right hn
    exact (hVisible.2 m hm.after (cut.before m hmL z hz)).not_ge
      (hm.max z (Finset.mem_union.mpr (Or.inr hz)) hVisible.1)
  · intro hmR
    refine ⟨m, hmR, hm.after, fun w hw hwm => ?_⟩
    have hwS := Finset.mem_union.mpr (cut.covers m hmR w hw hwm)
    exact lt_of_le_of_ne (hm.max w hwS hw) (fun he => hwm.not_ge (hm.earliest w hwS hw he))

def intercept (lam : ℝ) (q : Point) : ℝ := q.2 - lam * q.1

structure BlockMaximum (T : Terrain V) (J : Finset V) (lam : ℝ) (i : V) : Prop where
  mem : i ∈ J
  max : ∀ z ∈ J, intercept lam (T.pt z) ≤ intercept lam (T.pt i)

theorem slope_le_iff_intercept_le {a b : Point} (hab : a.1 < b.1) (lam : ℝ) :
    slope a b ≤ lam ↔ intercept lam b ≤ intercept lam a := by
  rw [slope, div_le_iff₀ (sub_pos.mpr hab)]
  unfold intercept
  constructor <;> intro h <;> nlinarith only [h]

theorem slope_lt_iff_intercept_lt {a b : Point} (hab : a.1 < b.1) (lam : ℝ) :
    slope a b < lam ↔ intercept lam b < intercept lam a := by
  rw [slope, div_lt_iff₀ (sub_pos.mpr hab)]
  unfold intercept
  constructor <;> intro h <;> nlinarith only [h]

/-- Every pair of nonempty, strictly separated sibling blocks admits a
    common upper support line through a vertex from each block. -/
theorem bridge_exists (T : Terrain V) {L R : Finset V}
    (hSep : ∀ i ∈ L, ∀ j ∈ R, i < j) (hL : L.Nonempty) (hR : R.Nonempty) :
    ∃ (beta : ℝ) (l r : V), BlockMaximum T L beta l ∧ BlockMaximum T R beta r ∧
      intercept beta (T.pt l) = intercept beta (T.pt r) := by
  classical
  let rightBest (i : V) := Classical.choose (R.exists_max_image (fun j => slope (T.pt i) (T.pt j)) hR)
  have hBest (i : V) : rightBest i ∈ R ∧
      ∀ j ∈ R, slope (T.pt i) (T.pt j) ≤ slope (T.pt i) (T.pt (rightBest i)) :=
    Classical.choose_spec (R.exists_max_image (fun j => slope (T.pt i) (T.pt j)) hR)
  let steepness (i : V) := slope (T.pt i) (T.pt (rightBest i))
  obtain ⟨l, hl, hMin⟩ := L.exists_min_image steepness hL
  let r := rightBest l
  let beta := steepness l
  have hr : r ∈ R := (hBest l).1
  have hRight : ∀ i ∈ R, intercept beta (T.pt i) ≤ intercept beta (T.pt l) := by
    intro i hi
    exact (slope_le_iff_intercept_le (T.x_strict (hSep l hl i hi)) beta).mp ((hBest l).2 i hi)
  have he : intercept beta (T.pt l) = intercept beta (T.pt r) := by
    have hs := slope_mul_dx (a := T.pt l) (b := T.pt r) (T.x_strict (hSep l hl r hr)).ne'
    change beta * ((T.pt r).1 - (T.pt l).1) = (T.pt r).2 - (T.pt l).2 at hs
    unfold intercept
    linear_combination hs
  refine ⟨beta, l, r, ⟨hl, ?_⟩, ⟨hr, ?_⟩, he⟩
  · intro i hi
    by_contra! h
    have hAbove := (hRight (rightBest i) (hBest i).1).trans_lt h
    have hSlope := (slope_lt_iff_intercept_lt
      (T.x_strict (hSep i hi (rightBest i) (hBest i).1)) beta).mpr hAbove
    exact hSlope.not_ge (hMin i hi)
  · intro i hi
    exact (hRight i hi).trans_eq he

theorem block_hits_iff_maximum (T : Terrain V) (r : Ray) {J : Finset V} {i : V}
    (h : BlockMaximum T J r.slope i) :
    (∃ z ∈ J, r.Hits (T.pt z)) ↔ r.offset < intercept r.slope (T.pt i) := by
  have hHit (v : V) : r.Hits (T.pt v) ↔ r.offset < intercept r.slope (T.pt v) := by
    unfold Ray.Hits intercept
    constructor <;> intro h <;> linarith only [h]
  exact ⟨fun ⟨z, hz, hZ⟩ => ((hHit z).mp hZ).trans_le (h.max z hz),
    fun hi => ⟨i, h.mem, (hHit i).mpr hi⟩⟩

theorem block_max_difference_strict (T : Terrain V) {L R : Finset V}
    (hSep : ∀ i ∈ L, ∀ j ∈ R, i < j) {lam mu : ℝ} (hlammu : lam < mu)
    {li ri lj rj : V} (hli : BlockMaximum T L lam li) (hri : BlockMaximum T R lam ri)
    (hlj : BlockMaximum T L mu lj) (hrj : BlockMaximum T R mu rj) :
    intercept lam (T.pt li) - intercept lam (T.pt ri) <
      intercept mu (T.pt lj) - intercept mu (T.pt rj) := by
  have hx := T.x_strict (hSep li hli.mem rj hrj.mem)
  have h₁ := hri.max rj hrj.mem
  have h₂ := hlj.max li hli.mem
  have hpos := mul_pos (sub_pos.mpr hlammu) (sub_pos.mpr hx)
  unfold intercept at *
  nlinarith only [h₁, h₂, hpos]

/-- At a bridge slope, both sides have the same maximum. Above it the
    left side is selected, including the equality case. -/
theorem bridge_left_wins_iff (T : Terrain V) {L R : Finset V}
    (hSep : ∀ i ∈ L, ∀ j ∈ R, i < j) {beta lam : ℝ} {lbeta rbeta l r : V}
    (hlbeta : BlockMaximum T L beta lbeta) (hrbeta : BlockMaximum T R beta rbeta)
    (hBridge : intercept beta (T.pt lbeta) = intercept beta (T.pt rbeta))
    (hl : BlockMaximum T L lam l) (hr : BlockMaximum T R lam r) :
    intercept lam (T.pt r) ≤ intercept lam (T.pt l) ↔ beta ≤ lam := by
  rcases lt_trichotomy lam beta with h | rfl | h
  · have hd := block_max_difference_strict T hSep h hl hr hlbeta hrbeta
    rw [hBridge, sub_self] at hd
    simp [h.not_ge, (sub_neg.mp hd).not_ge]
  · have hlE := (hl.max lbeta hlbeta.mem).antisymm (hlbeta.max l hl.mem)
    have hrE := (hr.max rbeta hrbeta.mem).antisymm (hrbeta.max r hr.mem)
    simp [← hlE, ← hrE, hBridge]
  · have hd := block_max_difference_strict T hSep h hlbeta hrbeta hl hr
    rw [hBridge, sub_self] at hd
    simp [h.le, (sub_pos.mp hd).le]

end ConvexLean.RaySearch


