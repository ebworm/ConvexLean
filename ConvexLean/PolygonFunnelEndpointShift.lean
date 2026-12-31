import ConvexLean.PolygonFunnelEndpointReport

/-! Moving across a side endpoint only changes parents of targets
visible at that endpoint. Their new parent is determined by one turn. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)

noncomputable section

variable {n : ℕ} {P : Input n}

def rebaseMovingTarget (P : Input n) (state : MovingChildren n) (r q v : Fin n) : Counted (MovingChildren n) :=
  let visible := 0 ≤ orient (P.pt r) (P.pt q) (P.pt v)
  let direct := state.parent.get v = none
  if visible then
    if direct then ⟨state,32⟩ else
      let result := gainMovingVisibility P state v r
      ⟨result.out,result.steps+32⟩
  else
    if direct then
      let result := loseMovingVisibility P state v r
      ⟨result.out,result.steps+32⟩
    else ⟨state,32⟩

theorem rebaseMovingTarget_verified {state : MovingChildren n} (h : state.Valid P)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun v => (P.pt v).1) (r q v : Fin n)
    (hOld : state.parent.get v = none ∨ state.parent.get v = some r) :
    let result := rebaseMovingTarget P state r q v
    result.out.Valid P ∧ (∀ u, result.out.parent.get u = if u = v then
      (if 0 ≤ orient (P.pt r) (P.pt q) (P.pt v) then none else some r) else state.parent.get u) ∧
      result.steps ≤ 640*n.log2+460 := by
  by_cases hTurn : 0 ≤ orient (P.pt r) (P.pt q) (P.pt v)
  · rcases hOld with hVisible | hWindow
    · simp only [rebaseMovingTarget,ite_eq_left hTurn,ite_eq_left hVisible]
      refine ⟨h,?_,?_⟩
      · intro u
        by_cases hu : u = v <;> simp [hu,hVisible]
      · change 32 ≤ _
        omega
    · have hInvisible : state.parent.get v ≠ none := by simp [hWindow]
      obtain ⟨hValid,hParent,hSteps⟩ := gainMovingVisibility_verified h hWindow
      refine ⟨?_,?_,?_⟩
      · simpa only [rebaseMovingTarget,ite_eq_left hTurn,ite_eq_right hInvisible] using hValid
      · simpa only [rebaseMovingTarget,ite_eq_left hTurn,ite_eq_right hInvisible] using hParent
      · simp only [rebaseMovingTarget,ite_eq_left hTurn,ite_eq_right hInvisible]
        change (gainMovingVisibility P state v r).steps+32 ≤ _
        omega
  · rcases hOld with hVisible | hWindow
    · have hNe : v ≠ r := by intro he; subst v; exact hTurn (by simp [orient])
      obtain ⟨hValid,hParent,hSteps⟩ := loseMovingVisibility_verified h hGP hX hNe hVisible
      refine ⟨?_,?_,?_⟩
      · simpa only [rebaseMovingTarget,ite_eq_right hTurn,ite_eq_left hVisible] using hValid
      · simpa only [rebaseMovingTarget,ite_eq_right hTurn,ite_eq_left hVisible] using hParent
      · simp only [rebaseMovingTarget,ite_eq_right hTurn,ite_eq_left hVisible]
        change (loseMovingVisibility P state v r).steps+32 ≤ _
        omega
    · have hInvisible : state.parent.get v ≠ none := by simp [hWindow]
      simp only [rebaseMovingTarget,ite_eq_right hTurn,ite_eq_right hInvisible]
      refine ⟨h,?_,?_⟩
      · intro u
        by_cases hu : u = v <;> simp [hu,hWindow]
      · change 32 ≤ _
        omega

def rebaseMovingTargets (P : Input n) (r q : Fin n) : List (Fin n) → MovingChildren n → Counted (MovingChildren n)
  | [], state => ⟨state,8⟩
  | v :: tail, state =>
    let result := rebaseMovingTarget P state r q v
    let rest := rebaseMovingTargets P r q tail result.out
    ⟨rest.out,result.steps+rest.steps+8⟩

theorem rebaseMovingTargets_verified {state : MovingChildren n} (h : state.Valid P)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun v => (P.pt v).1) (r q : Fin n)
    {targets : List (Fin n)} (hNodup : targets.Nodup)
    (hOld : ∀ v ∈ targets, state.parent.get v = none ∨ state.parent.get v = some r) :
    let result := rebaseMovingTargets P r q targets state
    result.out.Valid P ∧ (∀ u, result.out.parent.get u = if u ∈ targets then
      (if 0 ≤ orient (P.pt r) (P.pt q) (P.pt u) then none else some r) else state.parent.get u) ∧
    result.steps ≤ (640*n.log2+468)*targets.length+8 := by
  induction targets generalizing state with
  | nil => simp [rebaseMovingTargets,h]
  | cons v tail ih =>
    obtain ⟨hFresh,hTail⟩ := List.nodup_cons.mp hNodup
    let result := rebaseMovingTarget P state r q v
    let rest := rebaseMovingTargets P r q tail result.out
    obtain ⟨hNext,hUpdate,hUpdateSteps⟩ := rebaseMovingTarget_verified h hGP hX r q v (hOld v List.mem_cons_self)
    have hTailOld (u : Fin n) (hu : u ∈ tail) : result.out.parent.get u = none ∨ result.out.parent.get u = some r := by
      have hNe : u ≠ v := fun he => hFresh (he ▸ hu)
      have hRead := hUpdate u
      change result.out.parent.get u = _ at hRead
      rw [hRead,ite_eq_right hNe]
      exact hOld u (List.mem_cons_of_mem _ hu)
    obtain ⟨hRest,hRestUpdate,hRestSteps⟩ := ih hNext hTail hTailOld
    refine ⟨hRest,?_,?_⟩
    · intro u
      change rest.out.parent.get u = _
      rw [hRestUpdate u]
      by_cases hu : u ∈ tail
      · simp [hu]
      · rw [ite_eq_right hu,hUpdate u]
        by_cases hEqual : u = v <;> simp [hu,hEqual]
    · change result.steps+rest.steps+8 ≤ (640*n.log2+468)*(tail.length+1)+8
      change result.steps ≤ _ at hUpdateSteps
      change rest.steps ≤ _ at hRestSteps
      rw [Nat.mul_succ]
      omega

end

end ConvexLean.PolygonVisibility.ParentJournal
