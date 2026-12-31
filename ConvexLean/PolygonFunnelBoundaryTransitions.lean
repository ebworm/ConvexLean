import ConvexLean.PolygonFunnelSideScanProof
import ConvexLean.PolygonFunnelPreparedMotion
import ConvexLean.PolygonFunnelEndpointSemantics

/-! A side scan returns the exact data required to start its successor
from only the active rays and one child subtree. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

noncomputable section

open scoped Classical

variable {n : ℕ} {P : Input n} {R : Set Point}

structure ExactVertexSlice (trees : ∀ v : Fin n, RootPaths P R v) (r : Fin n) (parents : MovingChildren n)
    (targets : List (Fin n)) : Prop where
  valid : parents.Valid P
  nodup : targets.Nodup
  visible : ∀ v, v ∈ targets ↔ Sees R (P.pt v) (P.pt r)
  onSlice : ∀ v ∈ targets, parents.parent.get v = none ∨ parents.parent.get v = some r
  offSlice : ∀ v ∉ targets, parents.parent.get v = rootParents trees r v

def endpointVisibleCount (P : Input n) (R : Set Point) (r : Fin n) : ℕ :=
  (Finset.univ.filter fun v => Sees R (P.pt v) (P.pt r)).card

theorem ExactVertexSlice.length_eq {trees : ∀ v : Fin n, RootPaths P R v} {r : Fin n} {parents : MovingChildren n}
    {targets : List (Fin n)} (h : ExactVertexSlice trees r parents targets) : targets.length = endpointVisibleCount P R r := by
  rw [← List.toFinset_card_of_nodup h.nodup]
  unfold endpointVisibleCount
  congr 1
  ext v
  simp [h.visible]

theorem movingStartFromExactRoot_slice {S : PolygonSides P R} (trees : ∀ v : Fin n, RootPaths P R v)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun v => (P.pt v).1)
    (r : Fin n) (parents : Vector (Option (Fin n)) n) (hRow : parents.get = rootParents trees r) :
    let result := movingStartFromParentRow P r parents
    ExactVertexSlice trees r result.out.children result.out.visible ∧ result.steps ≤ (640*n.log2+456)*n+24 := by
  obtain ⟨hValid,hNodup,hParent,hSeen,hCost⟩ := movingStartFromExactRoot_verified (S := S) trees hGP hX r parents hRow
  refine ⟨⟨hValid,hNodup,hSeen,?_,?_⟩,hCost⟩
  · intro v hv
    exact Or.inl ((hParent v).trans ((normalizeMovingStartParent_none_iff (S := S) trees hGP r v).mpr ((hSeen v).mp hv)))
  · intro v hv
    rw [hParent]
    cases hRoot : rootParents trees r v with
    | none => rfl
    | some a =>
      have hDifferent : a ≠ r := by
        intro he
        apply hv
        apply (hSeen v).mpr
        apply (normalizeMovingStartParent_none_iff (S := S) trees hGP r v).mp
        simp [normalizeMovingStartParent,hRoot,he]
      simp [normalizeMovingStartParent,hDifferent]

theorem prepareMovingSide_ready {S : PolygonSides P R} (trees : ∀ v : Fin n, RootPaths P R v)
    (hLeft : S.LeftNeighborhood) (B : S.CyclicBoundary) (hCompact : IsCompact R)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun v => (P.pt v).1)
    (r : Fin n) {parents : MovingChildren n} {targets : List (Fin n)} (h : ExactVertexSlice trees r parents targets) :
    let e := (r,B.next r)
    let prepared := prepareMovingSide P e parents targets
    SideReady trees e 0 prepared.out.state ∧
    (∀ u v, (u,v) ∈ prepared.out.edges ↔ u = r ∧ (P.pt u).1 < (P.pt v).1 ∧ Sees R (P.pt u) (P.pt v)) ∧
    prepared.out.edges.Nodup ∧ prepared.out.edges.length ≤ endpointVisibleCount P R r ∧
    prepared.steps ≤ (1872*n.log2+1848)*endpointVisibleCount P R r+56 := by
  let e := (r,B.next r)
  let prepared := prepareMovingSide P e parents targets
  obtain ⟨hParents,hFan,_,_,hAgenda,hEdges,_,hCost⟩ := prepareMovingSide_verified hGP hX
    (S.distinctEndpoints e (B.outgoing r)) h.valid h.nodup h.onSlice
  refine ⟨⟨hAgenda,?_⟩,?_,?_,?_,?_⟩
  · intro upper hUpper hBound
    obtain ⟨start,hStart,hVisible,hRoot,hHop,hOrder⟩ := prepared_moving_side_has_semantic_start trees S hLeft B hCompact
      hGP hX r h.valid h.nodup h.visible h.onSlice h.offSlice hUpper hBound
    refine ⟨start,hStart,⟨hParents,hFan,hOrder,hVisible,fun u => ⟨hRoot u,?_⟩,hHop⟩⟩
    intro hNone
    obtain ⟨w,hw,hHead⟩ := hHop u
    have hRootNone : rootParents trees w u = none := hHead.trans hNone
    have he := (rootParents_none_iff trees w u).mp hRootNone
    exact (hVisible u).mpr (he ▸ hw.1)
  · intro u v
    by_cases hu : u = r
    · subst u
      rw [hEdges v,h.visible v,Sees,segment_symm]
      simp [e,Sees]
    · have hNone : (u,v) ∉ prepared.out.edges := by
        obtain ⟨hRow,_,_⟩ := scanEndpointTargets_verified P r (B.next r) targets
        change (u,v) ∉ (scanEndpointTargets P r (B.next r) targets).out.edges
        rw [hRow]
        intro hh
        obtain ⟨w,_,he⟩ := List.mem_map.mp hh
        exact hu (congrArg Prod.fst he).symm
      change (u,v) ∈ prepared.out.edges ↔ _
      simp [hNone,hu]
  · obtain ⟨hRow,_,_⟩ := scanEndpointTargets_verified P r (B.next r) targets
    change (scanEndpointTargets P r (B.next r) targets).out.edges.Nodup
    rw [hRow]
    exact (h.nodup.filter _).map (fun _ _ he => congrArg Prod.snd he)
  · obtain ⟨hRow,_,_⟩ := scanEndpointTargets_verified P r (B.next r) targets
    change (scanEndpointTargets P r (B.next r) targets).out.edges.length ≤ _
    rw [hRow,List.length_map,← h.length_eq]
    exact List.length_filter_le _ _
  · simpa only [h.length_eq] using hCost

structure MovingBoundaryArrival (trees : ∀ v : Fin n, RootPaths P R v) (r : Fin n) (state : SideSweepState n) : Prop where
  fan : BalancedStatus.Balanced P state.active
  slice : ExactVertexSlice trees r state.parents ((state.parents.children.get r).lines++state.active.lines)

theorem SideScanComplete.arrive_at_endpoint {S : PolygonSides P R} (trees : ∀ v : Fin n, RootPaths P R v)
    (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R) (hOutside : IsPreconnected Rᶜ)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun u => (P.pt u).1)
    {e : Fin n × Fin n} (he : e ∈ S.sides) {out : MovingSideRun n} (hDone : SideScanComplete trees e 0 out) :
    MovingBoundaryArrival trees e.2 out.state := by
  obtain ⟨lo,hLo,_,⟨sample,hSample,hState⟩,hNo⟩ := hDone.finalPhase
  obtain ⟨hNodup,hSeen,hOn,hOff⟩ := moving_side_endpoint_semantics trees S hLeft hCompact hOutside hGP hX he hLo
    hSample hState.parents hState.nodup hState.visible (fun u hu => (hState.liveParent u).mp hu) hState.hop hNo
  exact ⟨hState.fan,⟨hState.parents,hNodup,hSeen,hOn,hOff⟩⟩

theorem MovingBoundaryArrival.collect_verified {trees : ∀ v : Fin n, RootPaths P R v} {r : Fin n} {state : SideSweepState n}
    (h : MovingBoundaryArrival trees r state) :
    let live := collectMovingChildren state.active []
    let targets := collectMovingChildren (state.parents.children.get r) live.out
    ExactVertexSlice trees r state.parents targets.out ∧ live.steps+targets.steps ≤ 28*endpointVisibleCount P R r+16 := by
  let live := collectMovingChildren state.active []
  let targets := collectMovingChildren (state.parents.children.get r) live.out
  obtain ⟨hLive,hLiveCost,_⟩ := collectMovingChildren_verified h.fan []
  obtain ⟨hTargets,hTargetCost,_⟩ := collectMovingChildren_verified (h.slice.valid.balanced r) live.out
  change live.out = state.active.lines++[] at hLive
  rw [List.append_nil] at hLive
  change targets.out = (state.parents.children.get r).lines++live.out at hTargets
  rw [hLive] at hTargets
  refine ⟨hTargets.symm ▸ h.slice,?_⟩
  have hSize : BalancedStatus.size state.active+BalancedStatus.size (state.parents.children.get r) = endpointVisibleCount P R r := by
    rw [h.fan.size_eq,(h.slice.valid.balanced r).size_eq,Nat.add_comm,← List.length_append,h.slice.length_eq]
  change live.steps ≤ _ at hLiveCost
  change targets.steps ≤ _ at hTargetCost
  change live.steps+targets.steps ≤ _
  rw [← hSize,Nat.mul_add]
  omega

end

end ConvexLean.PolygonVisibility.ParentJournal
