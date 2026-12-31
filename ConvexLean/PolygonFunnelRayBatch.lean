import ConvexLean.PolygonFunnelRayCone

/-! Simultaneous proper window intersections use disjoint directed
vertex pairs. A blocker is unique for an individual target and time. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

noncomputable section

variable {n : ℕ} {P : Input n}

private theorem orient_outward (u v p q : Point) (s : ℝ) :
    orient u v (outwardRay p q s) = (1+s)*orient u v q-s*orient u v p := by
  unfold orient outwardRay
  change (v.1-u.1)*(q.2+s*(q.2-p.2)-u.2)-(v.2-u.2)*(q.1+s*(q.1-p.1)-u.1) = _
  ring

private theorem outgoing_ray_collinear (v a : Point) (s : ℝ) : orient v a (outwardRay v a s) = 0 := by
  rw [orient_outward]
  unfold orient
  ring

/-- There is only one blocker on a proper hit of a fixed target's ray. -/
theorem blocker_unique_on_outward_hits (hGP : Projection.GeneralPosition P)
    {v a b : Fin n} (hA : v ≠ a) (hB : v ≠ b) {s t : ℝ} (hT : 0 < t)
    (hEq : outwardRay (P.pt v) (P.pt a) s = outwardRay (P.pt v) (P.pt b) t) : a = b := by
  have hZero := outgoing_ray_collinear (P.pt v) (P.pt a) s
  rw [hEq,orient_outward,show orient (P.pt v) (P.pt a) (P.pt v) = 0 by simp [orient],mul_zero,sub_zero] at hZero
  have hLine := (mul_eq_zero.mp hZero).resolve_left (by linarith : 1+t ≠ 0)
  rcases vertex_or_endpoint hGP hA hLine with h | h
  · exact (hB h.symm).elim
  · exact h.symm

/-- Two different targets cannot hit the same point through one blocker. -/
theorem target_unique_on_outward_hits (hGP : Projection.GeneralPosition P)
    {v u a : Fin n} (hA : v ≠ a) (hB : u ≠ a) {s t : ℝ} (hT : 0 < t)
    (hEq : outwardRay (P.pt v) (P.pt a) s = outwardRay (P.pt u) (P.pt a) t) : v = u := by
  have hZero := outgoing_ray_collinear (P.pt v) (P.pt a) s
  rw [hEq,orient_outward,show orient (P.pt v) (P.pt a) (P.pt a) = 0 by unfold orient; ring,
    mul_zero,zero_sub,neg_eq_zero] at hZero
  have hLine := (mul_eq_zero.mp hZero).resolve_left hT.ne'
  rcases vertex_or_endpoint hGP hA hLine with h | h
  · exact h.symm
  · exact (hB h).elim

theorem reversed_outward_hits_disjoint {v a : Point} (hX : a.1 ≠ v.1)
    {s t : ℝ} (hS : 0 < s) (hT : 0 < t)
    (hEq : outwardRay v a s = outwardRay a v t) : False := by
  have hCoordinate := congrArg Prod.fst hEq
  change a.1+s*(a.1-v.1) = v.1+t*(v.1-a.1) at hCoordinate
  have hProd : (1+s+t)*(a.1-v.1) = 0 := by linear_combination hCoordinate
  exact (mul_ne_zero (by linarith) (sub_ne_zero.mpr hX)) hProd

private theorem consecutive_outward_hits_disjoint (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun u => (P.pt u).1) {u v w : Fin n} (hU : u ≠ v) (hV : v ≠ w)
    {s t : ℝ} (hS : 0 < s) (hT : 0 < t)
    (hEq : outwardRay (P.pt u) (P.pt v) s = outwardRay (P.pt v) (P.pt w) t) : False := by
  have hZero := outgoing_ray_collinear (P.pt u) (P.pt v) s
  rw [hEq,orient_outward,show orient (P.pt u) (P.pt v) (P.pt v) = 0 by unfold orient; ring,
    mul_zero,sub_zero] at hZero
  have hLine := (mul_eq_zero.mp hZero).resolve_left (by linarith : 1+t ≠ 0)
  rcases vertex_or_endpoint hGP hU hLine with h | h
  · subst w
    exact reversed_outward_hits_disjoint (fun he => hU (hX he).symm) hS hT hEq
  · exact hV h.symm

theorem distinct_outward_hits_share_no_vertex (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun u => (P.pt u).1) {u a v b : Fin n}
    (hU : u ≠ a) (hV : v ≠ b) (hDistinct : (u,a) ≠ (v,b))
    {s t : ℝ} (hS : 0 < s) (hT : 0 < t)
    (hEq : outwardRay (P.pt u) (P.pt a) s = outwardRay (P.pt v) (P.pt b) t) :
    u ≠ v ∧ u ≠ b ∧ a ≠ v ∧ a ≠ b := by
  refine ⟨?_,?_,?_,?_⟩
  · intro he
    subst v
    exact hDistinct (Prod.ext rfl (blocker_unique_on_outward_hits hGP hU hV hT hEq))
  · intro he
    subst b
    exact consecutive_outward_hits_disjoint hGP hX hV hU hT hS hEq.symm
  · intro he
    subst v
    exact consecutive_outward_hits_disjoint hGP hX hU hV hS hT hEq
  · intro he
    subst b
    exact hDistinct (Prod.ext (target_unique_on_outward_hits hGP hU hV hT hEq) rfl)

end

end ConvexLean.PolygonVisibility.ParentJournal
