import ConvexLean.PolygonFunnelWindowCandidate
import ConvexLean.FiniteStability

/-! Two visible rays that meet at a proper loss event cannot have a
third vertex direction strictly between them immediately before contact. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped Topology

noncomputable section

variable {n : ℕ} {P : Input n}

private theorem ray_orientations {v a x w : Point} {s : ℝ} (hx : x = outwardRay v a s) :
    orient x v w = -(1+s)*orient v a w ∧ orient x a w = -s*orient v a w := by
  rw [hx]
  unfold outwardRay orient
  constructor
  · change (v.1-(a.1+s*(a.1-v.1)))*(w.2-(a.2+s*(a.2-v.2))) -
      (v.2-(a.2+s*(a.2-v.2)))*(w.1-(a.1+s*(a.1-v.1))) = _
    ring
  · change (a.1-(a.1+s*(a.1-v.1)))*(w.2-(a.2+s*(a.2-v.2))) -
      (a.2-(a.2+s*(a.2-v.2)))*(w.1-(a.1+s*(a.1-v.1))) = _
    ring

/-- At an outward ray event, every other original vertex locally stays
on the same strict side of both colliding directed rays. The statement
holds simultaneously for all original vertices. -/
theorem vertex_rays_do_not_interpose_near_hit (hGP : Projection.GeneralPosition P)
    {v a : Fin n} (hNe : v ≠ a) {x : Point} {s : ℝ} (hS : 0 < s)
    (hRay : x = outwardRay (P.pt v) (P.pt a) s) :
    ∀ᶠ y in 𝓝 x, ∀ w : Fin n, w ≠ v → w ≠ a →
      0 < orient y (P.pt v) (P.pt w) * orient y (P.pt a) (P.pt w) := by
  let remaining := (Finset.univ.erase v).erase a
  have hAt w (hW : w ∈ remaining) :
      0 < orient x (P.pt v) (P.pt w) * orient x (P.pt a) (P.pt w) := by
    have hKeys : w ≠ a ∧ w ≠ v ∧ w ∈ (Finset.univ : Finset (Fin n)) := by
      simpa only [remaining,Finset.mem_erase] using hW
    obtain ⟨hna,hnv,_⟩ := hKeys
    have ⟨hv,ha⟩ := ray_orientations (w := P.pt w) hRay
    have hDet := hGP v a w hNe hnv.symm hna.symm
    rw [hv,ha,show -(1+s)*orient (P.pt v) (P.pt a) (P.pt w)*
        (-s*orient (P.pt v) (P.pt a) (P.pt w)) =
        ((1+s)*s)*(orient (P.pt v) (P.pt a) (P.pt w))^2 by ring]
    exact mul_pos (mul_pos (by linarith) hS) (sq_pos_of_ne_zero hDet)
  have hAll := finite_eventually remaining
    (fun w y => 0 < orient y (P.pt v) (P.pt w) * orient y (P.pt a) (P.pt w)) (l := 𝓝 x)
    (fun w hw => by
      have hCont : Continuous (fun y => orient y (P.pt v) (P.pt w) * orient y (P.pt a) (P.pt w)) := by
        unfold orient
        fun_prop
      exact hCont.continuousAt.tendsto.eventually (Ioi_mem_nhds (hAt w hw)))
  filter_upwards [hAll] with y hy w hnv hna
  exact hy w (by simp [remaining,hnv,hna])

/-- The two colliding rays can be compared in a single open horizontal
half-plane, including at the event itself. -/
theorem vertex_rays_share_horizontal_half_near_hit (hX : Function.Injective fun u => (P.pt u).1)
    {v a : Fin n} (hNe : v ≠ a) {x : Point} {s : ℝ} (hS : 0 < s)
    (hRay : x = outwardRay (P.pt v) (P.pt a) s) :
    ∀ᶠ y in 𝓝 x, 0 < ((P.pt v).1-y.1)*((P.pt a).1-y.1) := by
  have hAt : 0 < ((P.pt v).1-x.1)*((P.pt a).1-x.1) := by
    have hDifferent : (P.pt a).1-(P.pt v).1 ≠ 0 := sub_ne_zero.mpr (fun h => hNe (hX h).symm)
    rw [hRay]
    change 0 < ((P.pt v).1-((P.pt a).1+s*((P.pt a).1-(P.pt v).1)))*
      ((P.pt a).1-((P.pt a).1+s*((P.pt a).1-(P.pt v).1)))
    convert mul_pos (mul_pos (show 0 < 1+s by linarith) hS) (sq_pos_of_ne_zero hDifferent) using 1
    ring
  have hCont : Continuous (fun y : Point => ((P.pt v).1-y.1)*((P.pt a).1-y.1)) := by fun_prop
  exact hCont.continuousAt.tendsto.eventually (Ioi_mem_nhds hAt)

end

end ConvexLean.PolygonVisibility.ParentJournal
