import ConvexLean.PolygonFunnelFanEdit

/-! Negative-direction perturbation gives the stored angular order just
before a visibility window, without choosing a numerical epsilon. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open AreaEnvelope (FirstPositive firstPositive_eventually_sign)

noncomputable section

variable {n : ℕ} {P : Input n}

theorem movingFanComparisonBefore_inner_verified (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun w => (P.pt w).1) {e : Fin n × Fin n} (hE : e.1 ≠ e.2)
    {u v : Fin n} (hU : u ≠ e.1 ∧ u ≠ e.2) (hV : v ≠ e.1 ∧ v ≠ e.2)
    (hUH : 0 < orient (P.pt e.1) (P.pt e.2) (P.pt u)) (hVH : 0 < orient (P.pt e.1) (P.pt e.2) (P.pt v))
    {t : ℝ} (hLo : 0 < t) (hHi : t ≤ 1) : ∃ ε > 0, ∀ d, 0 < d → d < ε →
      let x := sideParameterPoint (P.pt e.1) (P.pt e.2) (t-d)
      ((movingFanComparisonBefore P e t u v).out = true ↔
        visibleFanDirectionKey P e x u < visibleFanDirectionKey P e x v) := by
  by_cases hSame : u = v
  · subst v
    refine ⟨1,zero_lt_one,?_⟩
    intro d _ _
    simp [movingFanComparisonBefore,sideEndpointClass,hU.1,hU.2,orient,mul_comm]
  let p := P.pt e.1
  let q := P.pt e.2
  let start := orient p (P.pt u) (P.pt v)
  let finish := orient q (P.pt u) (P.pt v)
  let atTime := orient (sideParameterPoint p q t) (P.pt u) (P.pt v)
  have hStart : start ≠ 0 := hGP e.1 u v hU.1.symm hV.1.symm hSame
  have hCoefficients : atTime ≠ 0 ∨ start-finish ≠ 0 ∨ (0 : ℝ) ≠ 0 := by
    by_contra! hZero
    have hAt : (1-t)*start+t*finish = 0 := by simpa only [atTime,side_orientation_affine_first] using hZero.1
    have hFinish : finish = start := (sub_eq_zero.mp hZero.2.1).symm
    rw [hFinish,← add_mul,sub_add_cancel,one_mul] at hAt
    exact hStart hAt
  obtain ⟨δ,hδ,hTest⟩ := firstPositive_eventually_sign hCoefficients
  refine ⟨min δ t,lt_min hδ hLo,?_⟩
  intro d hd hSmall
  let x := sideParameterPoint p q (t-d)
  have hPoint : x ∈ segment ℝ p q :=
    ⟨1-(t-d),t-d,by linarith,by linarith only [hSmall.trans_le (min_le_right δ t)],by ring,rfl⟩
  have hLine := segment_collinear hPoint
  have hDx : q.1 ≠ p.1 := fun he => hE (hX he).symm
  have hAffine : orient x (P.pt u) (P.pt v) = atTime+(start-finish)*d := by
    unfold x atTime start finish
    rw [side_orientation_affine_first,side_orientation_affine_first]
    ring
  change (movingFanComparisonBefore P e t u v).out = true ↔ visibleFanDirectionKey P e x u < visibleFanDirectionKey P e x v
  rw [inner_fan_key_lt_iff hDx hLine hU hV hUH hVH,hAffine]
  simpa [movingFanComparisonBefore,sideEndpointClass,hU.1,hU.2,hV.1,hV.2,FirstPositive,atTime,finish,start,p,q] using
    (hTest d hd (hSmall.trans_le (min_le_left δ t))).symm

end

end ConvexLean.PolygonVisibility.ParentJournal
