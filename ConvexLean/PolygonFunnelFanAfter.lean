import ConvexLean.PolygonFunnelVisibleFan
import ConvexLean.AreaPerturbation

/-! A comparison immediately after a source move uses the sign of an
affine orientation, avoiding a sampled point or a resort at each event. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open AreaEnvelope (FirstPositive firstPositive_eventually_sign)
open Cost (Counted)

noncomputable section

variable {n : ℕ} {P : Input n}

private def sideProjection (p q x u : Point) : ℝ := (q.1-p.1)*(u.1-x.1)+(q.2-p.2)*(u.2-x.2)

private def sideHeight (p q x u : Point) : ℝ := (q.1-p.1)*(u.2-x.2)-(q.2-p.2)*(u.1-x.1)

private theorem sideHeight_eq_left {p q x u : Point} (hLine : orient p q x = 0) :
    sideHeight p q x u = orient p q u := by
  unfold sideHeight orient at *
  linear_combination -hLine

private theorem sideProjection_height_det (p q x u v : Point) :
    sideProjection p q x u*sideHeight p q x v-sideProjection p q x v*sideHeight p q x u =
      ((q.1-p.1)^2+(q.2-p.2)^2)*orient x u v := by
  unfold sideProjection sideHeight orient
  ring

def sideEndpointClass (e : Fin n × Fin n) (u : Fin n) : ℕ :=
  if u = e.2 then 0 else if u = e.1 then 2 else 1

/-- The static ray order on the filled side, from the outgoing edge
direction to the opposite endpoint direction. -/
def visibleFanDirectionKey (P : Input n) (e : Fin n × Fin n) (x : Point) (u : Fin n) : ℕ ×ₗ ℝ :=
  toLex (sideEndpointClass e u,if u = e.2 ∨ u = e.1 then 0 else
    -sideProjection (P.pt e.1) (P.pt e.2) x (P.pt u)/sideHeight (P.pt e.1) (P.pt e.2) x (P.pt u))

theorem inner_fan_key_lt_iff {e : Fin n × Fin n} {x : Point} {u v : Fin n}
    (hDx : (P.pt e.2).1 ≠ (P.pt e.1).1) (hLine : orient (P.pt e.1) (P.pt e.2) x = 0)
    (hU : u ≠ e.1 ∧ u ≠ e.2) (hV : v ≠ e.1 ∧ v ≠ e.2)
    (hUH : 0 < orient (P.pt e.1) (P.pt e.2) (P.pt u)) (hVH : 0 < orient (P.pt e.1) (P.pt e.2) (P.pt v)) :
    visibleFanDirectionKey P e x u < visibleFanDirectionKey P e x v ↔ 0 < orient x (P.pt u) (P.pt v) := by
  let p := P.pt e.1
  let q := P.pt e.2
  let hu := sideHeight p q x (P.pt u)
  let hv := sideHeight p q x (P.pt v)
  let lu := sideProjection p q x (P.pt u)
  let lv := sideProjection p q x (P.pt v)
  have hpU : 0 < hu := by unfold hu; rwa [sideHeight_eq_left hLine]
  have hpV : 0 < hv := by unfold hv; rwa [sideHeight_eq_left hLine]
  have hLength : 0 < (q.1-p.1)^2+(q.2-p.2)^2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hDx)) (sq_nonneg _)
  have hDet := sideProjection_height_det p q x (P.pt u) (P.pt v)
  simp only [visibleFanDirectionKey,sideEndpointClass,hU.1,hU.2,hV.1,hV.2,false_or,ite_false,
    Prod.Lex.toLex_lt_toLex,lt_irrefl,true_and,false_or]
  change -lu/hu < -lv/hv ↔ _
  rw [div_lt_div_iff₀ hpU hpV]
  have hCross : -lu*hv < -lv*hu ↔ 0 < lu*hv-lv*hu := by constructor <;> intro h <;> linarith
  rw [hCross,show lu*hv-lv*hu = _ from hDet]
  exact ⟨fun h => pos_of_mul_pos_right h hLength.le,mul_pos hLength⟩

def movingFanComparison (P : Input n) (e : Fin n × Fin n) (t : ℝ) (u v : Fin n) : Counted Bool :=
  let cu := sideEndpointClass e u
  let cv := sideEndpointClass e v
  let p := P.pt e.1
  let q := P.pt e.2
  let atTime := orient (sideParameterPoint p q t) (P.pt u) (P.pt v)
  let rate := orient q (P.pt u) (P.pt v)-orient p (P.pt u) (P.pt v)
  if cu = 1 ∧ cv = 1 then
    ⟨decide (0 < atTime ∨ atTime = 0 ∧ 0 < rate),64⟩
  else ⟨decide (cu < cv),64⟩

theorem movingFanComparison_steps (P : Input n) (e : Fin n × Fin n) (t : ℝ) (u v : Fin n) :
    (movingFanComparison P e t u v).steps = 64 := by
  simp only [movingFanComparison]
  split <;> rfl

theorem side_orientation_affine_first (p q u v : Point) (r : ℝ) :
    orient (sideParameterPoint p q r) u v = (1-r)*orient p u v+r*orient q u v := by
  rw [orient_cycle (sideParameterPoint p q r) u v]
  unfold sideParameterPoint
  rw [orientation_combination _ _ _ _ (by ring),← orient_cycle p u v,← orient_cycle q u v]

/-- For two nonendpoint active targets, the measured predicate is their
exact radial comparison at every sufficiently small later position. -/
theorem movingFanComparison_inner_verified (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun w => (P.pt w).1) {e : Fin n × Fin n} (hE : e.1 ≠ e.2)
    {u v : Fin n} (hU : u ≠ e.1 ∧ u ≠ e.2) (hV : v ≠ e.1 ∧ v ≠ e.2)
    (hUH : 0 < orient (P.pt e.1) (P.pt e.2) (P.pt u)) (hVH : 0 < orient (P.pt e.1) (P.pt e.2) (P.pt v))
    {t : ℝ} (hLo : 0 ≤ t) (hHi : t < 1) : ∃ ε > 0, ∀ d, 0 < d → d < ε →
      let x := sideParameterPoint (P.pt e.1) (P.pt e.2) (t+d)
      ((movingFanComparison P e t u v).out = true ↔ visibleFanDirectionKey P e x u < visibleFanDirectionKey P e x v) := by
  by_cases hSame : u = v
  · subst v
    refine ⟨1,zero_lt_one,?_⟩
    intro d _ _
    simp [movingFanComparison,sideEndpointClass,hU.1,hU.2,orient,mul_comm]
  let p := P.pt e.1
  let q := P.pt e.2
  let start := orient p (P.pt u) (P.pt v)
  let finish := orient q (P.pt u) (P.pt v)
  let atTime := orient (sideParameterPoint p q t) (P.pt u) (P.pt v)
  have hStart : start ≠ 0 := hGP e.1 u v hU.1.symm hV.1.symm hSame
  have hCoefficients : atTime ≠ 0 ∨ finish-start ≠ 0 ∨ (0 : ℝ) ≠ 0 := by
    by_contra! hZero
    have hAt : (1-t)*start+t*finish = 0 := by simpa only [atTime,side_orientation_affine_first] using hZero.1
    have hFinish : finish = start := sub_eq_zero.mp hZero.2.1
    rw [hFinish,← add_mul,sub_add_cancel,one_mul] at hAt
    exact hStart hAt
  obtain ⟨δ,hδ,hTest⟩ := firstPositive_eventually_sign hCoefficients
  refine ⟨min δ (1-t),lt_min hδ (sub_pos.mpr hHi),?_⟩
  intro d hd hSmall
  let x := sideParameterPoint p q (t+d)
  have hPoint : x ∈ segment ℝ p q :=
    ⟨1-(t+d),t+d,by linarith only [hSmall.trans_le (min_le_right δ (1-t))],by linarith,by ring,rfl⟩
  have hLine := segment_collinear hPoint
  have hDx : q.1 ≠ p.1 := fun he => hE (hX he).symm
  have hAffine : orient x (P.pt u) (P.pt v) = atTime+(finish-start)*d := by
    unfold x atTime start finish
    rw [side_orientation_affine_first,side_orientation_affine_first]
    ring
  change (movingFanComparison P e t u v).out = true ↔ visibleFanDirectionKey P e x u < visibleFanDirectionKey P e x v
  rw [inner_fan_key_lt_iff hDx hLine hU hV hUH hVH,hAffine]
  simpa [movingFanComparison,sideEndpointClass,hU.1,hU.2,hV.1,hV.2,FirstPositive,atTime,finish,start,p,q] using
    (hTest d hd (hSmall.trans_le (min_le_left δ (1-t)))).symm

end

end ConvexLean.PolygonVisibility.ParentJournal
