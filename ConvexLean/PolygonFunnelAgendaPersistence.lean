import ConvexLean.PolygonFunnelAgendaSound

/-! A cached future entry remains valid when the start of the same side
advances, provided its blocker and its child index have not changed. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

noncomputable section

variable {n : ℕ} {P : Input n}

private theorem suffix_turn (a p q : Point) (lo : ℝ) :
    orient a (sideParameterPoint p q lo) q = (1-lo)*orient a p q := by
  unfold sideParameterPoint orient
  change ((1-lo)*p.1+lo*q.1-a.1)*(q.2-a.2)-((1-lo)*p.2+lo*q.2-a.2)*(q.1-a.1) = _
  ring

def GainAt (P : Input n) (state : MovingChildren n) (e : Fin n × Fin n) (a : Fin n) (lo : ℝ)
    (hit : MovingWindowEvent n) : Prop :=
  hit.blocker = a ∧ state.parent.get hit.target = some a ∧ lo < hit.time ∧
    (raySideIntersection (P.pt hit.target) (P.pt a) (P.pt e.1) (P.pt e.2)).out = some (hit.time,hit.rayParameter)

theorem gainSuffixEntry_absolute_verified {state : MovingChildren n} (hState : state.Valid P)
    (hX : Function.Injective fun u => (P.pt u).1) (e : Fin n × Fin n) {lo : ℝ} (hLo : 0 ≤ lo) (hHi : lo < 1)
    (a : Fin n) (hActive : state.parent.get a = none) (hTurn : 0 < orient (P.pt a) (P.pt e.1) (P.pt e.2)) :
    let entry := (gainSuffixEntry P state e lo a).out
    (∀ hit, entry = some hit → GainAt P state e a lo hit) ∧
    (∀ hit, GainAt P state e a lo hit → ∃ best, entry = some best ∧ best.time ≤ hit.time) := by
  let p := boundarySidePoint P e lo
  let q := P.pt e.2
  have hNoSelf : a ∉ (state.children.get a).lines := fun h => hState.noSelf a ((hState.membership a a).mp h)
  have hTurn' : 0 < orient (P.pt a) p q := by
    change 0 < orient (P.pt a) (sideParameterPoint (P.pt e.1) q lo) q
    rw [suffix_turn]
    exact mul_pos (sub_pos.mpr hHi) hTurn
  obtain ⟨hSound,hComplete,_⟩ := gainAgendaEntry_verified (hState.balanced a) (hState.ordered a) hX hNoSelf (p := p) (q := q)
  constructor
  · intro hit hHit
    have hMap : (gainAgendaEntry P a p q (state.children.get a)).out.map (liftWindowTime lo) = some hit := by
      simpa only [gainSuffixEntry,ite_eq_left hActive] using hHit
    obtain ⟨localHit,hLocal,hLift⟩ := Option.map_eq_some_iff.mp hMap
    obtain ⟨hMem,hBlocker,hRaw⟩ := hSound localHit hLocal
    have hDX : (P.pt a).1 ≠ (P.pt localHit.target).1 := fun h => hNoSelf ((hX h).symm ▸ hMem)
    have hFull := side_ray_hit_extend_suffix hDX hLo hHi hRaw
    obtain ⟨hT,_,_,_⟩ := (raySideIntersection_exact hDX).mp hRaw
    cases hLift
    exact ⟨hBlocker,(hState.membership a _).mp hMem,
      lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hHi) hT.1),hFull⟩
  · intro hit hHit
    obtain ⟨_,hParent,hAfter,hFull⟩ := hHit
    have hMem := (hState.membership a hit.target).mpr hParent
    have hDX : (P.pt a).1 ≠ (P.pt hit.target).1 := fun he => hNoSelf ((hX he).symm ▸ hMem)
    have hLast := (raySideIntersection_exact hDX).mp hFull |>.1.2
    have hRaw := side_ray_hit_restrict_suffix hDX hAfter hLast hFull
    obtain ⟨best,hBest,hTime⟩ := hComplete hTurn' hit.target hMem _ _ hRaw
    refine ⟨liftWindowTime lo best,?_,?_⟩
    · simp only [gainSuffixEntry,ite_eq_left hActive]
      change (gainAgendaEntry P a p q (state.children.get a)).out.map _ = _
      rw [hBest]
      rfl
    · have hConvert : lo+(1-lo)*((hit.time-lo)/(1-lo)) = hit.time := by
        rw [mul_comm (1-lo),div_mul_cancel₀ _ (sub_pos.mpr hHi).ne']
        ring
      change lo+(1-lo)*best.time ≤ hit.time
      rw [← hConvert]
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hTime (sub_pos.mpr hHi).le)

private theorem gainAt_unique_time {state : MovingChildren n} (hState : state.Valid P)
    (hX : Function.Injective fun u => (P.pt u).1) (hGP : Projection.GeneralPosition P)
    {e : Fin n × Fin n} {a : Fin n} {lo lo' : ℝ} {x y : MovingWindowEvent n}
    (hx : GainAt P state e a lo x) (hy : GainAt P state e a lo' y) (hTime : x.time = y.time) : x = y := by
  have hNeX : x.target ≠ a := fun he => hState.noSelf a (he ▸ hx.2.1)
  have hNeY : y.target ≠ a := fun he => hState.noSelf a (he ▸ hy.2.1)
  have hXX : (P.pt a).1 ≠ (P.pt x.target).1 := fun he => hNeX (hX he).symm
  have hYX : (P.pt a).1 ≠ (P.pt y.target).1 := fun he => hNeY (hX he).symm
  obtain ⟨_,_,hRayX,_⟩ := (raySideIntersection_exact hXX).mp hx.2.2.2
  obtain ⟨_,hS,hRayY,_⟩ := (raySideIntersection_exact hYX).mp hy.2.2.2
  rw [hTime] at hRayX
  have hTarget := target_unique_on_outward_hits hGP hNeX hNeY hS (hRayX.symm.trans hRayY)
  have hBlocker : x.blocker = y.blocker := hx.1.trans hy.1.symm
  have hFoundX := hx.2.2.2
  have hFoundY := hy.2.2.2
  rw [hTarget,hTime] at hFoundX
  have hParam : x.rayParameter = y.rayParameter := congrArg Prod.snd (Option.some.inj (hFoundX.symm.trans hFoundY))
  cases x
  cases y
  congr

/-- If a blocker retains the same children, a cached candidate later
than the new source position remains its first candidate. -/
theorem future_gain_entry_persists {state : MovingChildren n} (hState : state.Valid P)
    (hX : Function.Injective fun u => (P.pt u).1) (hGP : Projection.GeneralPosition P)
    (e : Fin n × Fin n) (a : Fin n) (hActive : state.parent.get a = none)
    {before after : ℝ} (hLo : 0 ≤ before) (hOrder : before ≤ after) (hHi : after < 1)
    (hTurn : 0 < orient (P.pt a) (P.pt e.1) (P.pt e.2))
    (hFuture : ∀ hit, (gainSuffixEntry P state e before a).out = some hit → after < hit.time) :
    (gainSuffixEntry P state e after a).out = (gainSuffixEntry P state e before a).out := by
  let earlier := (gainSuffixEntry P state e before a).out
  let later := (gainSuffixEntry P state e after a).out
  obtain ⟨hOldSound,hOldBound⟩ := gainSuffixEntry_absolute_verified hState hX e hLo (hOrder.trans_lt hHi) a hActive hTurn
  obtain ⟨hNewSound,hNewBound⟩ := gainSuffixEntry_absolute_verified hState hX e (hLo.trans hOrder) hHi a hActive hTurn
  change later = earlier
  cases hOld : earlier with
  | none =>
    cases hNew : later with
    | none => rfl
    | some hit =>
      obtain ⟨hA,hParent,hTime,hRay⟩ := hNewSound hit hNew
      obtain ⟨old,hOldHit,_⟩ := hOldBound hit ⟨hA,hParent,hOrder.trans_lt hTime,hRay⟩
      change earlier = some old at hOldHit
      rw [hOld] at hOldHit
      cases hOldHit
  | some hit =>
    obtain ⟨hA,hParent,_,hRay⟩ := hOldSound hit hOld
    obtain ⟨new,hNew,hNoLater⟩ := hNewBound hit ⟨hA,hParent,hFuture hit hOld,hRay⟩
    obtain ⟨hA',hParent',hAfter,hRay'⟩ := hNewSound new hNew
    obtain ⟨old,hOld',hNoEarlier⟩ := hOldBound new ⟨hA',hParent',hOrder.trans_lt hAfter,hRay'⟩
    change earlier = some old at hOld'
    rw [hOld] at hOld'
    cases hOld'
    have hEq := gainAt_unique_time hState hX hGP (hNewSound new hNew) (hOldSound hit hOld)
      (le_antisymm hNoLater hNoEarlier)
    exact hNew.trans (congrArg some hEq)

theorem gainSuffixEntry_empty_outside_half (P : Input n) (state : MovingChildren n) (e : Fin n × Fin n)
    {lo : ℝ} (hLo : lo < 1) (a : Fin n) (hTurn : orient (P.pt a) (P.pt e.1) (P.pt e.2) ≤ 0) :
    (gainSuffixEntry P state e lo a).out = none := by
  have hOther : orient (P.pt a) (boundarySidePoint P e lo) (P.pt e.2) ≤ 0 := by
    change orient (P.pt a) (sideParameterPoint (P.pt e.1) (P.pt e.2) lo) (P.pt e.2) ≤ 0
    rw [suffix_turn]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hLo).le hTurn
  by_cases hActive : state.parent.get a = none
  · simp [gainSuffixEntry,hActive,gainAgendaEntry,hOther.not_gt]
  · simp [gainSuffixEntry,hActive]

theorem gainSuffixEntry_same_index (P : Input n) (e : Fin n × Fin n) (lo : ℝ) (a : Fin n)
    {old new : MovingChildren n} (hParent : old.parent.get a = new.parent.get a)
    (hChildren : old.children.get a = new.children.get a) :
    gainSuffixEntry P old e lo a = gainSuffixEntry P new e lo a := by
  simp [gainSuffixEntry,hParent,hChildren]

def LossAt (P : Input n) (u v : Fin n) (e : Fin n × Fin n) (lo : ℝ) (hit : MovingWindowEvent n) : Prop :=
  (hit.target = u ∧ hit.blocker = v ∨ hit.target = v ∧ hit.blocker = u) ∧ lo < hit.time ∧
    (raySideIntersection (P.pt hit.target) (P.pt hit.blocker) (P.pt e.1) (P.pt e.2)).out =
      some (hit.time,hit.rayParameter)

theorem lossSuffixEntry_absolute_verified (hX : Function.Injective fun w => (P.pt w).1)
    {u v : Fin n} (hNe : u ≠ v) (e : Fin n × Fin n) {lo : ℝ} (hLo : 0 ≤ lo) (hHi : lo < 1) :
    let entry := (lossSuffixEntry P e lo u (some v)).out
    (∀ hit, entry = some hit → LossAt P u v e lo hit) ∧
    (∀ hit, LossAt P u v e lo hit → entry = some hit) := by
  let p := boundarySidePoint P e lo
  let q := P.pt e.2
  obtain ⟨hSound,hForward,hBackward,_⟩ := lossAgendaEntry_verified hX hNe p q
  constructor
  · intro hit hHit
    change (lossAgendaEntry P u v p q).out.map (liftWindowTime lo) = some hit at hHit
    obtain ⟨localHit,hLocal,hLift⟩ := Option.map_eq_some_iff.mp hHit
    obtain ⟨hRole,hRaw⟩ := hSound localHit hLocal
    have hDX : (P.pt localHit.blocker).1 ≠ (P.pt localHit.target).1 := by
      rcases hRole with ⟨hTarget,hBlocker⟩ | ⟨hTarget,hBlocker⟩
      · rw [hTarget,hBlocker]; exact fun he => hNe (hX he).symm
      · rw [hTarget,hBlocker]; exact fun he => hNe (hX he)
    obtain ⟨hT,_,_,_⟩ := (raySideIntersection_exact hDX).mp hRaw
    have hFull := side_ray_hit_extend_suffix hDX hLo hHi hRaw
    cases hLift
    exact ⟨hRole,lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hHi) hT.1),hFull⟩
  · intro hit hHit
    obtain ⟨hRole,hAfter,hFull⟩ := hHit
    have hDX : (P.pt hit.blocker).1 ≠ (P.pt hit.target).1 := by
      rcases hRole with ⟨hTarget,hBlocker⟩ | ⟨hTarget,hBlocker⟩
      · rw [hTarget,hBlocker]; exact fun he => hNe (hX he).symm
      · rw [hTarget,hBlocker]; exact fun he => hNe (hX he)
    have hLast := (raySideIntersection_exact hDX).mp hFull |>.1.2
    have hRaw := side_ray_hit_restrict_suffix hDX hAfter hLast hFull
    have hLift : lo+(1-lo)*((hit.time-lo)/(1-lo)) = hit.time := by
      rw [mul_comm (1-lo),div_mul_cancel₀ _ (sub_pos.mpr hHi).ne']
      ring
    change (lossAgendaEntry P u v p q).out.map (liftWindowTime lo) = some hit
    rcases hRole with ⟨hTarget,hBlocker⟩ | ⟨hTarget,hBlocker⟩
    · rw [hTarget,hBlocker] at hRaw
      rw [hForward _ _ hRaw]
      cases hit with
      | mk target blocker time ray =>
        dsimp only at hTarget hBlocker hLift
        subst target
        subst blocker
        simp only [liftWindowTime,Option.map_some,hLift]
    · rw [hTarget,hBlocker] at hRaw
      rw [hBackward _ _ hRaw]
      cases hit with
      | mk target blocker time ray =>
        dsimp only at hTarget hBlocker hLift
        subst target
        subst blocker
        simp only [liftWindowTime,Option.map_some,hLift]

/-- An unchanged neighboring pair needs no refresh while its cached
intersection is still in front of the moving source. -/
theorem future_loss_entry_persists (hX : Function.Injective fun w => (P.pt w).1) {u v : Fin n} (hNe : u ≠ v)
    (e : Fin n × Fin n) {before after : ℝ} (hLo : 0 ≤ before) (hOrder : before ≤ after) (hHi : after < 1)
    (hFuture : ∀ hit, (lossSuffixEntry P e before u (some v)).out = some hit → after < hit.time) :
    (lossSuffixEntry P e after u (some v)).out = (lossSuffixEntry P e before u (some v)).out := by
  let earlier := (lossSuffixEntry P e before u (some v)).out
  let later := (lossSuffixEntry P e after u (some v)).out
  obtain ⟨hOldSound,hOldComplete⟩ := lossSuffixEntry_absolute_verified hX hNe e hLo (hOrder.trans_lt hHi)
  obtain ⟨hNewSound,hNewComplete⟩ := lossSuffixEntry_absolute_verified hX hNe e (hLo.trans hOrder) hHi
  change later = earlier
  cases hOld : earlier with
  | none =>
    cases hNew : later with
    | none => rfl
    | some hit =>
      obtain ⟨hRole,hTime,hRay⟩ := hNewSound hit hNew
      have hImpossible : earlier = some hit := hOldComplete hit ⟨hRole,hOrder.trans_lt hTime,hRay⟩
      rw [hOld] at hImpossible
      cases hImpossible
  | some hit =>
    obtain ⟨hRole,_,hRay⟩ := hOldSound hit hOld
    exact hNewComplete hit ⟨hRole,hFuture hit hOld,hRay⟩

end

end ConvexLean.PolygonVisibility.ParentJournal
