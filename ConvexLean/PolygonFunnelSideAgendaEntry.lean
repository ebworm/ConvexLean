import ConvexLean.PolygonFunnelWindowAgenda
import ConvexLean.PolygonFunnelWindowApply
import ConvexLean.PolygonFunnelRayBatch

/-! Compute the agenda entry of one visible blocker or of one adjacent
visible pair. Each entry is an actual algebraic ray intersection. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)
open MeetingTree (Tree)
open BalancedStatus (Balanced size)

noncomputable section

variable {n : ℕ} {P : Input n}

structure MovingWindowEvent (n : ℕ) where
  target : Fin n
  blocker : Fin n
  time : ℝ
  rayParameter : ℝ

def gainAgendaEntry (P : Input n) (a : Fin n) (p q : Point) (children : Tree n) :
    Counted (Option (MovingWindowEvent n)) :=
  if 0 < orient (P.pt a) p q then
    let result := firstWindowRayHit P a p q children
    ⟨result.out.map (fun hit => ⟨hit.target,a,hit.sideParameter,hit.rayParameter⟩),result.steps+16⟩
  else ⟨none,16⟩

theorem gainAgendaEntry_verified {a : Fin n} {p q : Point} {children : Tree n}
    (h : Balanced P children) (hOrder : RayChildrenOrdered P a children)
    (hX : Function.Injective fun u => (P.pt u).1) (hNoSelf : a ∉ children.lines) :
    let result := gainAgendaEntry P a p q children
    (∀ hit, result.out = some hit → hit.target ∈ children.lines ∧ hit.blocker = a ∧
      (raySideIntersection (P.pt hit.target) (P.pt a) p q).out = some (hit.time,hit.rayParameter)) ∧
    (0 < orient (P.pt a) p q → ∀ v ∈ children.lines, ∀ t s,
      (raySideIntersection (P.pt v) (P.pt a) p q).out = some (t,s) → ∃ hit, result.out = some hit ∧ hit.time ≤ t) ∧
    result.steps ≤ 352*(size children).log2+384 := by
  by_cases hSide : 0 < orient (P.pt a) p q
  · obtain ⟨hSound,hComplete,hSteps⟩ := firstWindowRayHit_verified h hOrder hX hNoSelf hSide
    simp only [gainAgendaEntry,ite_eq_left hSide]
    refine ⟨?_,?_,?_⟩
    · intro hit hHit
      obtain ⟨ray,hRay,hSame⟩ := Option.map_eq_some_iff.mp hHit
      obtain ⟨hMem,hActual⟩ := hSound ray hRay
      cases hSame
      exact ⟨hMem,rfl,hActual⟩
    · intro _ v hv t s hActual
      obtain ⟨hit,hHit,hTime⟩ := hComplete v hv t s hActual
      exact ⟨⟨hit.target,a,hit.sideParameter,hit.rayParameter⟩,by simp [hHit],hTime⟩
    · change (firstWindowRayHit P a p q children).steps+16 ≤ _
      omega
  · simp only [gainAgendaEntry,ite_eq_right hSide]
    refine ⟨?_,?_,?_⟩
    · intro _ hHit
      cases hHit
    · intro hWrong
      exact (hSide hWrong).elim
    · change 16 ≤ _
      omega

def lossAgendaEntry (P : Input n) (u v : Fin n) (p q : Point) : Counted (Option (MovingWindowEvent n)) :=
  let forward := raySideIntersection (P.pt u) (P.pt v) p q
  match forward.out with
  | some ray => ⟨some ⟨u,v,ray.1,ray.2⟩,forward.steps+16⟩
  | none =>
    let backward := raySideIntersection (P.pt v) (P.pt u) p q
    ⟨backward.out.map (fun ray => ⟨v,u,ray.1,ray.2⟩),forward.steps+backward.steps+16⟩

private theorem opposite_loss_rays_do_not_both_hit {u v p q : Point} (hX : v.1 ≠ u.1) {t s t' s' : ℝ}
    (hForward : (raySideIntersection u v p q).out = some (t,s))
    (hBackward : (raySideIntersection v u p q).out = some (t',s')) : False := by
  obtain ⟨_,hs,hRay,_⟩ := (raySideIntersection_exact hX).mp hForward
  obtain ⟨_,hs',hRay',_⟩ := (raySideIntersection_exact hX.symm).mp hBackward
  have hZero : orient u v (sideParameterPoint p q t') = 0 := by
    rw [hRay']
    unfold outwardRay orient
    change (v.1-u.1)*(u.2+s'*(u.2-v.2)-u.2)-(v.2-u.2)*(u.1+s'*(u.1-v.1)-u.1) = 0
    ring
  have hTime : t' = t := not_not.mp fun he => side_ray_transverse_at_other_parameter hX hForward he hZero
  subst t'
  exact reversed_outward_hits_disjoint hX hs hs' (hRay.symm.trans hRay')

theorem lossAgendaEntry_verified (hX : Function.Injective fun w => (P.pt w).1) {u v : Fin n}
    (hNe : u ≠ v) (p q : Point) :
    let result := lossAgendaEntry P u v p q
    (∀ hit, result.out = some hit → (hit.target = u ∧ hit.blocker = v ∨ hit.target = v ∧ hit.blocker = u) ∧
      (raySideIntersection (P.pt hit.target) (P.pt hit.blocker) p q).out = some (hit.time,hit.rayParameter)) ∧
    (∀ t s, (raySideIntersection (P.pt u) (P.pt v) p q).out = some (t,s) → result.out = some ⟨u,v,t,s⟩) ∧
    (∀ t s, (raySideIntersection (P.pt v) (P.pt u) p q).out = some (t,s) → result.out = some ⟨v,u,t,s⟩) ∧
    result.steps ≤ 112 := by
  have hDX : (P.pt v).1 ≠ (P.pt u).1 := fun h => hNe (hX h).symm
  have hCost₁ := raySideIntersection_steps (P.pt u) (P.pt v) p q
  have hCost₂ := raySideIntersection_steps (P.pt v) (P.pt u) p q
  cases hForward : (raySideIntersection (P.pt u) (P.pt v) p q).out with
  | none =>
    simp only [lossAgendaEntry,hForward]
    refine ⟨?_,?_,?_,?_⟩
    · intro hit hHit
      obtain ⟨ray,hRay,hEq⟩ := Option.map_eq_some_iff.mp hHit
      cases hEq
      exact ⟨Or.inr ⟨rfl,rfl⟩,by simpa using hRay⟩
    · intro _ _ hHit
      cases hHit
    · intro t s hBack
      simp [hBack]
    · change (raySideIntersection (P.pt u) (P.pt v) p q).steps+
        (raySideIntersection (P.pt v) (P.pt u) p q).steps+16 ≤ _
      omega
  | some ray =>
    simp only [lossAgendaEntry,hForward]
    refine ⟨?_,?_,?_,?_⟩
    · intro hit hHit
      cases hHit
      exact ⟨Or.inl ⟨rfl,rfl⟩,by simpa using hForward⟩
    · intro t s hHit
      have hPair := Option.some.inj hHit
      cases hPair
      rfl
    · intro t s hBack
      exact (opposite_loss_rays_do_not_both_hit hDX (by simpa using hForward) hBack).elim
    · change (raySideIntersection (P.pt u) (P.pt v) p q).steps+16 ≤ _
      omega

end

end ConvexLean.PolygonVisibility.ParentJournal
