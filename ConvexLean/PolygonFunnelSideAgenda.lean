import ConvexLean.PolygonFunnelSideAgendaEntry

/-! Refresh gain and loss entries in one indexed side agenda. Event
keys use the original side parameter even when querying a suffix. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)
open BalancedStatus (size)

noncomputable section

variable {n : ℕ} {P : Input n}

def sideAgendaDepth (n : ℕ) : ℕ := n.log2+2

abbrev SideAgenda (n : ℕ) := WindowAgenda.Tree (MovingWindowEvent n) (sideAgendaDepth n)

def emptySideAgenda (n : ℕ) : SideAgenda n := .empty _

private theorem twice_n_below_side_capacity (n : ℕ) : 2*n < 2^(sideAgendaDepth n) := by
  have h := Nat.lt_log2_self (n := n)
  change 2*n < 2^(n.log2+2)
  rw [Nat.pow_succ]
  omega

theorem gain_slot_has_capacity (u : Fin n) : u.val < 2^(sideAgendaDepth n) := by
  have h := twice_n_below_side_capacity n
  have hu := u.isLt
  omega

theorem loss_slot_has_capacity (u : Fin n) : n+u.val < 2^(sideAgendaDepth n) := by
  have h := twice_n_below_side_capacity n
  have hu := u.isLt
  omega

def liftWindowTime (lo : ℝ) (event : MovingWindowEvent n) : MovingWindowEvent n :=
  {event with time := lo+(1-lo)*event.time}

theorem suffix_side_parameter (p q : Point) (lo t : ℝ) :
    sideParameterPoint (sideParameterPoint p q lo) q t = sideParameterPoint p q (lo+(1-lo)*t) := by
  apply Prod.ext
  · change (1-t)*((1-lo)*p.1+lo*q.1)+t*q.1 = (1-(lo+(1-lo)*t))*p.1+(lo+(1-lo)*t)*q.1
    ring
  · change (1-t)*((1-lo)*p.2+lo*q.2)+t*q.2 = (1-(lo+(1-lo)*t))*p.2+(lo+(1-lo)*t)*q.2
    ring

theorem side_ray_hit_restrict_suffix {v a p q : Point} (hX : a.1 ≠ v.1)
    {lo t s : ℝ} (hLo : lo < t) (hHi : t < 1)
    (hHit : (raySideIntersection v a p q).out = some (t,s)) :
    (raySideIntersection v a (sideParameterPoint p q lo) q).out = some ((t-lo)/(1-lo),s) := by
  obtain ⟨_,hS,hRay,hOff⟩ := (raySideIntersection_exact hX).mp hHit
  let localTime := (t-lo)/(1-lo)
  have hOne : 0 < 1-lo := sub_pos.mpr (hLo.trans hHi)
  have hLocal : localTime ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr hLo) hOne,(div_lt_one hOne).mpr (by linarith)⟩
  have hGlobal : lo+(1-lo)*localTime = t := by
    dsimp only [localTime]
    rw [mul_comm (1-lo),div_mul_cancel₀ _ hOne.ne']
    ring
  have hRay' : sideParameterPoint (sideParameterPoint p q lo) q localTime = outwardRay v a s := by
    rwa [suffix_side_parameter,hGlobal]
  have hOff' : ¬ (orient v a (sideParameterPoint p q lo) = 0 ∧ orient v a q = 0) := by
    rintro ⟨hStart,hEnd⟩
    unfold sideParameterPoint at hStart
    rw [orientation_combination _ _ _ _ (by ring),hEnd,mul_zero,add_zero] at hStart
    exact hOff ⟨(mul_eq_zero.mp hStart).resolve_left hOne.ne',hEnd⟩
  exact (raySideIntersection_exact hX).mpr ⟨hLocal,hS,hRay',hOff'⟩

theorem side_ray_hit_extend_suffix {v a p q : Point} (hX : a.1 ≠ v.1) {lo t s : ℝ}
    (hLo : 0 ≤ lo) (hHi : lo < 1)
    (hHit : (raySideIntersection v a (sideParameterPoint p q lo) q).out = some (t,s)) :
    (raySideIntersection v a p q).out = some (lo+(1-lo)*t,s) := by
  obtain ⟨hT,hS,hRay,hOff⟩ := (raySideIntersection_exact hX).mp hHit
  have hOne := sub_pos.mpr hHi
  have hGlobal : lo+(1-lo)*t ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨add_pos_of_nonneg_of_pos hLo (mul_pos hOne hT.1),by nlinarith only [mul_pos hOne (sub_pos.mpr hT.2)]⟩
  have hOff' : ¬ (orient v a p = 0 ∧ orient v a q = 0) := by
    rintro ⟨hStart,hEnd⟩
    apply hOff
    refine ⟨?_,hEnd⟩
    unfold sideParameterPoint
    rw [orientation_combination _ _ _ _ (by ring),hStart,hEnd,mul_zero,mul_zero,add_zero]
  rw [suffix_side_parameter] at hRay
  exact (raySideIntersection_exact hX).mpr ⟨hGlobal,hS,hRay,hOff'⟩

def gainSuffixEntry (P : Input n) (state : MovingChildren n) (e : Fin n × Fin n) (lo : ℝ) (a : Fin n) :
    Counted (Option (MovingWindowEvent n)) :=
  if state.parent.get a = none then
    let queried := gainAgendaEntry P a (boundarySidePoint P e lo) (P.pt e.2) (state.children.get a)
    ⟨queried.out.map (liftWindowTime lo),queried.steps+16⟩
  else ⟨none,16⟩

def lossSuffixEntry (P : Input n) (e : Fin n × Fin n) (lo : ℝ) (u : Fin n) (next : Option (Fin n)) :
    Counted (Option (MovingWindowEvent n)) :=
  match next with
  | none => ⟨none,16⟩
  | some v =>
    let queried := lossAgendaEntry P u v (boundarySidePoint P e lo) (P.pt e.2)
    ⟨queried.out.map (liftWindowTime lo),queried.steps+16⟩

def refreshGainSlot (P : Input n) (state : MovingChildren n) (e : Fin n × Fin n) (lo : ℝ) (a : Fin n)
    (agenda : SideAgenda n) : Counted (SideAgenda n) :=
  let entry := gainSuffixEntry P state e lo a
  let changed := WindowAgenda.putIndex MovingWindowEvent.time agenda a.val entry.out
  ⟨changed.out,entry.steps+changed.steps+8⟩

def refreshLossSlot (P : Input n) (e : Fin n × Fin n) (lo : ℝ) (u : Fin n) (next : Option (Fin n))
    (agenda : SideAgenda n) : Counted (SideAgenda n) :=
  let entry := lossSuffixEntry P e lo u next
  let changed := WindowAgenda.putIndex MovingWindowEvent.time agenda (n+u.val) entry.out
  ⟨changed.out,entry.steps+changed.steps+8⟩

private theorem log2_monotone {a b : ℕ} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases ha : a = 0
  · simp [ha]
  · exact (Nat.le_log2 ((Nat.pos_of_ne_zero ha).trans_le h).ne').mpr ((Nat.log2_self_le ha).trans h)

theorem refreshGainSlot_verified {state : MovingChildren n} (hState : state.Valid P)
    (hX : Function.Injective fun u => (P.pt u).1) (e : Fin n × Fin n) (lo : ℝ) (a : Fin n)
    {agenda : SideAgenda n} (h : WindowAgenda.Valid MovingWindowEvent.time agenda) :
    let result := refreshGainSlot P state e lo a agenda
    WindowAgenda.Valid MovingWindowEvent.time result.out ∧ WindowAgenda.Earliest MovingWindowEvent.time result.out result.out.minimum ∧
    (∀ j < 2^(sideAgendaDepth n), result.out.get (WindowAgenda.slotAt (sideAgendaDepth n) j).out =
      if j = a.val then (gainSuffixEntry P state e lo a).out else agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) j).out) ∧
    result.steps ≤ 392*n.log2+516 := by
  let entry := gainSuffixEntry P state e lo a
  let changed := WindowAgenda.putIndex MovingWindowEvent.time agenda a.val entry.out
  obtain ⟨hValid,hMinimum,hRead,hSteps⟩ := WindowAgenda.putIndex_verified h (gain_slot_has_capacity a) entry.out
  have hNoSelf : a ∉ (state.children.get a).lines := fun ha => hState.noSelf a ((hState.membership a a).mp ha)
  have hEntry : entry.steps ≤ 352*n.log2+400 := by
    have hBound := Nat.mul_le_mul_left 352 (log2_monotone (hState.childSize_le a))
    have hQuery := (gainAgendaEntry_verified (hState.balanced a) (hState.ordered a) hX hNoSelf
      (p := boundarySidePoint P e lo) (q := P.pt e.2)).2.2
    change (gainSuffixEntry P state e lo a).steps ≤ _
    by_cases hActive : state.parent.get a = none
    · simp only [gainSuffixEntry,ite_eq_left hActive]
      change (gainAgendaEntry P a (boundarySidePoint P e lo) (P.pt e.2) (state.children.get a)).steps+16 ≤ _
      omega
    · simp only [gainSuffixEntry,ite_eq_right hActive]
      change 16 ≤ _
      omega
  refine ⟨hValid,hMinimum,hRead,?_⟩
  change entry.steps+changed.steps+8 ≤ _
  change changed.steps = 40*(sideAgendaDepth n)+28 at hSteps
  unfold sideAgendaDepth at hSteps
  omega

theorem refreshLossSlot_verified (hX : Function.Injective fun w => (P.pt w).1)
    (e : Fin n × Fin n) (lo : ℝ) (u : Fin n) (next : Option (Fin n)) (hDifferent : ∀ v, next = some v → u ≠ v)
    {agenda : SideAgenda n} (h : WindowAgenda.Valid MovingWindowEvent.time agenda) :
    let result := refreshLossSlot P e lo u next agenda
    WindowAgenda.Valid MovingWindowEvent.time result.out ∧ WindowAgenda.Earliest MovingWindowEvent.time result.out result.out.minimum ∧
    (∀ j < 2^(sideAgendaDepth n), result.out.get (WindowAgenda.slotAt (sideAgendaDepth n) j).out =
      if j = n+u.val then (lossSuffixEntry P e lo u next).out else agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) j).out) ∧
    result.steps ≤ 40*n.log2+244 := by
  let entry := lossSuffixEntry P e lo u next
  let changed := WindowAgenda.putIndex MovingWindowEvent.time agenda (n+u.val) entry.out
  obtain ⟨hValid,hMinimum,hRead,hSteps⟩ := WindowAgenda.putIndex_verified h (loss_slot_has_capacity u) entry.out
  have hEntry : entry.steps ≤ 128 := by
    cases hNext : next with
    | none => simpa only [entry,hNext,lossSuffixEntry] using (by decide : 16 ≤ 128)
    | some v =>
      have hQuery := (lossAgendaEntry_verified hX (hDifferent v hNext) (boundarySidePoint P e lo) (P.pt e.2)).2.2.2
      simp only [entry,hNext,lossSuffixEntry]
      change (lossAgendaEntry P u v (boundarySidePoint P e lo) (P.pt e.2)).steps+16 ≤ _
      omega
  refine ⟨hValid,hMinimum,hRead,?_⟩
  change entry.steps+changed.steps+8 ≤ _
  change changed.steps = 40*(sideAgendaDepth n)+28 at hSteps
  unfold sideAgendaDepth at hSteps
  omega

end

end ConvexLean.PolygonVisibility.ParentJournal
