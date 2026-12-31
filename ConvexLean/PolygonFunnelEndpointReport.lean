import ConvexLean.PolygonFunnelVertexEntry
import ConvexLean.PolygonFunnelMovingChildren

/-! At a visited boundary vertex, report its visibility edges by
enumerating the live rays and its own child bucket. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open BalancedStatus (Balanced size)
open Cost (Counted)
open MeetingTree (Tree join)

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

def collectMovingChildren : Tree n → List (Fin n) → Counted (List (Fin n))
  | .nil, tail => ⟨tail,8⟩
  | .leaf u, tail => ⟨u :: tail,12⟩
  | .branch l r _, tail =>
    let suffix := collectMovingChildren r tail
    let frontPart := collectMovingChildren l suffix.out
    ⟨frontPart.out,suffix.steps+frontPart.steps+16⟩

theorem collectMovingChildren_verified {tree : Tree n} (h : Balanced P tree) (tail : List (Fin n)) :
    (collectMovingChildren tree tail).out = tree.lines ++ tail ∧
      (collectMovingChildren tree tail).steps ≤ 28*size tree+8 ∧
      (0 < BalancedStatus.height tree → (collectMovingChildren tree tail).steps+16 ≤ 28*size tree) := by
  induction h generalizing tail with
  | nil => simp [collectMovingChildren,MeetingTree.Tree.lines]
  | leaf v => simp [collectMovingChildren,MeetingTree.Tree.lines]
  | @join l r hL hR hPosL hPosR _ _ ihL ihR =>
    let suffix := collectMovingChildren r tail
    let frontPart := collectMovingChildren l suffix.out
    obtain ⟨hRS,_,hRSteps⟩ := ihR tail
    obtain ⟨hLS,_,hLSteps⟩ := ihL suffix.out
    have hLBound : frontPart.steps+16 ≤ 28*size l := hLSteps hPosL
    have hRBound : suffix.steps+16 ≤ 28*size r := hRSteps hPosR
    refine ⟨?_,?_,?_⟩
    · change frontPart.out = (l.lines++r.lines)++tail
      exact hLS.trans (by rw [show suffix.out = r.lines++tail from hRS,List.append_assoc])
    · change suffix.steps+frontPart.steps+16 ≤ 28*(size l+size r)+8
      omega
    · intro _
      change suffix.steps+frontPart.steps+16+16 ≤ 28*(size l+size r)
      omega

structure EndpointReport (n : ℕ) where
  edges : List (Fin n × Fin n)
  nextActive : List (Fin n)

def scanEndpointTargets (P : Input n) (r q : Fin n) : List (Fin n) → Counted (EndpointReport n)
  | [] => ⟨⟨[],[]⟩,8⟩
  | v :: tail =>
    let result := scanEndpointTargets P r q tail
    let edges := if (P.pt r).1 < (P.pt v).1 then (r,v) :: result.out.edges else result.out.edges
    let active := if 0 ≤ orient (P.pt r) (P.pt q) (P.pt v) then v :: result.out.nextActive else result.out.nextActive
    ⟨⟨edges,active⟩,result.steps+64⟩

theorem scanEndpointTargets_verified (P : Input n) (r q : Fin n) (targets : List (Fin n)) :
    let result := scanEndpointTargets P r q targets
    result.out.edges = (targets.filter (fun v => decide ((P.pt r).1 < (P.pt v).1))).map (fun v => (r,v)) ∧
    result.out.nextActive = targets.filter (fun v => decide (0 ≤ orient (P.pt r) (P.pt q) (P.pt v))) ∧
    result.steps = 64*targets.length+8 := by
  induction targets with
  | nil => simp [scanEndpointTargets]
  | cons v tail ih =>
    obtain ⟨hEdges,hActive,hSteps⟩ := ih
    by_cases hX : (P.pt r).1 < (P.pt v).1 <;>
      by_cases hSide : 0 ≤ orient (P.pt r) (P.pt q) (P.pt v) <;>
      simp [scanEndpointTargets,hX,hSide,hEdges,hActive,hSteps,Nat.mul_succ,Nat.add_right_comm]

def reportMovingEndpoint (P : Input n) (state : MovingChildren n) (active : Tree n) (r q : Fin n) :
    Counted (EndpointReport n) :=
  let live := collectMovingChildren active []
  let total := collectMovingChildren (state.children.get r) live.out
  let scanned := scanEndpointTargets P r q total.out
  ⟨scanned.out,live.steps+total.steps+scanned.steps⟩

theorem reportMovingEndpoint_verified {state : MovingChildren n} (hState : state.Valid P) {active : Tree n}
    (hActive : Balanced P active) {r q : Fin n}
    (hLive : ∀ v, v ∈ active.lines ↔ state.parent.get v = none)
    (hEndpoint : ∀ v, Sees R (P.pt v) (P.pt r) ↔ state.parent.get v = none ∨ state.parent.get v = some r) :
    let result := reportMovingEndpoint P state active r q
    (∀ v, (r,v) ∈ result.out.edges ↔ (P.pt r).1 < (P.pt v).1 ∧ Sees R (P.pt v) (P.pt r)) ∧
    (∀ v, v ∈ result.out.nextActive ↔ Sees R (P.pt v) (P.pt r) ∧ 0 ≤ orient (P.pt r) (P.pt q) (P.pt v)) ∧
    result.steps ≤ 92*(size active+size (state.children.get r))+24 := by
  let live := collectMovingChildren active []
  let total := collectMovingChildren (state.children.get r) live.out
  let scanned := scanEndpointTargets P r q total.out
  obtain ⟨hLiveOut,hLiveSteps,_⟩ := collectMovingChildren_verified hActive []
  obtain ⟨hTotalOut,hTotalSteps,_⟩ := collectMovingChildren_verified (hState.balanced r) live.out
  obtain ⟨hEdges,hNext,hSteps⟩ := scanEndpointTargets_verified P r q total.out
  have hLiveOut' : live.out = active.lines := by simpa [live] using hLiveOut
  have hTotalOut' : total.out = (state.children.get r).lines++active.lines := by
    change total.out = _ at hTotalOut
    rw [hTotalOut,hLiveOut']
  have hTotalMember (v : Fin n) : v ∈ total.out ↔ Sees R (P.pt v) (P.pt r) := by
    rw [hTotalOut',List.mem_append,hState.membership,hLive,hEndpoint,or_comm]
  refine ⟨?_,?_,?_⟩
  · intro v
    change (r,v) ∈ scanned.out.edges ↔ _
    rw [hEdges,List.mem_map]
    constructor
    · rintro ⟨u,hu,hEq⟩
      have hId : u = v := congrArg Prod.snd hEq
      subst u
      obtain ⟨hMember,hOrient⟩ := List.mem_filter.mp hu
      exact ⟨of_decide_eq_true hOrient,(hTotalMember v).mp hMember⟩
    · rintro ⟨hOrient,hSeen⟩
      exact ⟨v,List.mem_filter.mpr ⟨(hTotalMember v).mpr hSeen,decide_eq_true hOrient⟩,rfl⟩
  · intro v
    change v ∈ scanned.out.nextActive ↔ _
    rw [hNext,List.mem_filter,hTotalMember]
    simp
  · have hLen : total.out.length = size active+size (state.children.get r) := by
      rw [hTotalOut',List.length_append,hActive.size_eq.symm,(hState.balanced r).size_eq.symm,Nat.add_comm]
    change live.steps+total.steps+scanned.steps ≤ _
    change scanned.steps = _ at hSteps
    change live.steps ≤ _ at hLiveSteps
    change total.steps ≤ _ at hTotalSteps
    rw [hLen] at hSteps
    omega

/-- Even when a boundary-vertex pass visits all its live targets and
its entire child bucket, the mass over distinct vertices is at most n + 2m. -/
theorem endpointVisibilityScanBudget (hX : Function.Injective fun w => (P.pt w).1)
    (roots : List (Fin n)) (hRoots : roots.Nodup) (targets : Fin n → List (Fin n))
    (hTargets : ∀ r ∈ roots, (targets r).Nodup)
    (hSeen : ∀ r ∈ roots, ∀ v ∈ targets r, Sees R (P.pt v) (P.pt r)) :
    (roots.flatMap fun r => (targets r).map fun v => (r,v)).length ≤ n+2*(visibleEdges P R).card := by
  classical
  let entries := roots.flatMap fun r => (targets r).map fun v => (r,v)
  let labels : List (Fin n × Fin n) := ((List.finRange n).map fun v => (v,v)) ++
    (visibleEdges P R).toList.flatMap (fun e => [e,(e.2,e.1)])
  have hNodup : entries.Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun r hr => (hTargets r hr).map (fun _ _ h => congrArg Prod.snd h),?_⟩
    apply hRoots.imp
    intro r r' hNe pair hL hR
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hL
    obtain ⟨w,_,hEq⟩ := List.mem_map.mp hR
    exact hNe (congrArg Prod.fst hEq).symm
  have hSubset : entries.toFinset ⊆ labels.toFinset := by
    intro e he
    obtain ⟨r,hr,he⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp he)
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
    apply List.mem_toFinset.mpr
    by_cases hSelf : r = v
    · subst v
      exact List.mem_append_left _ (List.mem_map.mpr ⟨r,List.mem_finRange _,rfl⟩)
    · have hVisible := hSeen r hr v hv
      apply List.mem_append_right _
      rcases lt_or_gt_of_ne (fun he => hSelf (hX he)) with hlt | hgt
      · have hReverse : Sees R (P.pt r) (P.pt v) := by rwa [Sees,segment_symm]
        have hEdge : (r,v) ∈ visibleEdges P R := by
          simp only [visibleEdges,Finset.mem_filter,Finset.mem_univ,true_and]
          exact ⟨hlt,hReverse⟩
        exact List.mem_flatMap.mpr ⟨_,Finset.mem_toList.mpr hEdge,by simp⟩
      · have hEdge : (v,r) ∈ visibleEdges P R := by
          simp only [visibleEdges,Finset.mem_filter,Finset.mem_univ,true_and]
          exact ⟨hgt,hVisible⟩
        exact List.mem_flatMap.mpr ⟨_,Finset.mem_toList.mpr hEdge,by simp⟩
  have hLen : labels.length = n+2*(visibleEdges P R).card := by
    simp [labels,List.length_flatMap,List.map_const',Nat.mul_comm]
  change entries.length ≤ _
  rw [← List.toFinset_card_of_nodup hNodup,← hLen]
  exact (Finset.card_le_card hSubset).trans (List.toFinset_card_le _)

end

end ConvexLean.PolygonVisibility.ParentJournal
