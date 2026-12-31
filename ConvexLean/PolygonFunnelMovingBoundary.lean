import ConvexLean.PolygonFunnelSideRun
import ConvexLean.PolygonFunnelEndpointShift
import ConvexLean.PolygonFunnelFanStartKey

/-! Drive the boundary walk from an indexed shortest-path tree. Each
subsequent side starts with the sparse endpoint reconstruction. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)

noncomputable section

variable {n : ℕ} {R : Set Point}

structure MovingStart (n : ℕ) where
  children : MovingChildren n
  visible : List (Fin n)

private def emptyMovingChildren (n : ℕ) : MovingChildren n :=
  ⟨Vector.replicate n none,Vector.replicate n .nil⟩

def normalizeMovingStartParent (r : Fin n) : Option (Fin n) → Option (Fin n)
  | none => none
  | some a => if a = r then none else some a

private def markMovingStart (P : Input n) (v : Fin n) (parent : Option (Fin n)) (state : MovingStart n) :
    Counted (MovingStart n) :=
  match parent with
  | none => ⟨{state with visible := v :: state.visible},16⟩
  | some a =>
    let child := loseMovingVisibility P state.children v a
    ⟨{state with children := child.out},child.steps+16⟩

private def initializeMovingStart (P : Input n) (r : Fin n) (parents : Vector (Option (Fin n)) n) :
    List (Fin n) → MovingStart n → Counted (MovingStart n)
  | [], state => ⟨state,8⟩
  | v :: rest, state =>
    let marked := markMovingStart P v (normalizeMovingStartParent r (parents.get v)) state
    let next := initializeMovingStart P r parents rest marked.out
    ⟨next.out,marked.steps+next.steps⟩

def movingStartFromParentRow (P : Input n) (r : Fin n) (parents : Vector (Option (Fin n)) n) : Counted (MovingStart n) :=
  let result := initializeMovingStart P r parents (List.finRange n) ⟨emptyMovingChildren n,[]⟩
  ⟨result.out,result.steps+12*n+16⟩

private theorem markMovingStart_verified {P : Input n} (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun v => (P.pt v).1) {state : MovingStart n} (h : state.children.Valid P)
    (hNodup : state.visible.Nodup) (v : Fin n) (parent : Option (Fin n)) (hNoSelf : parent ≠ some v)
    (hFreshParent : state.children.parent.get v = none) (hFreshVisible : v ∉ state.visible) :
    let result := markMovingStart P v parent state
    result.out.children.Valid P ∧ result.out.visible.Nodup ∧
    (∀ u, result.out.children.parent.get u = if u = v then parent else state.children.parent.get u) ∧
    (∀ u, u ∈ result.out.visible ↔ (u = v ∧ parent = none) ∨ u ∈ state.visible) ∧
    result.steps ≤ 640*n.log2+444 := by
  cases parent with
  | none =>
    refine ⟨h,List.nodup_cons.mpr ⟨hFreshVisible,hNodup⟩,?_,?_,?_⟩
    · intro u
      by_cases hu : u = v <;> simp [markMovingStart,hu,hFreshParent]
    · intro u
      simp [markMovingStart]
    · change 16 ≤ _
      omega
  | some a =>
    have hNe : v ≠ a := fun he => hNoSelf (congrArg some he.symm)
    obtain ⟨hChild,hParent,hSteps⟩ := loseMovingVisibility_verified h hGP hX hNe hFreshParent
    refine ⟨hChild,hNodup,hParent,?_,?_⟩
    · intro u
      simp [markMovingStart]
    · change (loseMovingVisibility P state.children v a).steps+16 ≤ _
      omega

private theorem initializeMovingStart_verified {P : Input n} (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun v => (P.pt v).1) (r : Fin n) (parents : Vector (Option (Fin n)) n)
    (hNoSelf : ∀ v, parents.get v ≠ some v) {pending : List (Fin n)} (hPending : pending.Nodup)
    {state : MovingStart n} (h : state.children.Valid P) (hNodup : state.visible.Nodup)
    (hFreshParent : ∀ v ∈ pending, state.children.parent.get v = none)
    (hFreshVisible : ∀ v ∈ pending, v ∉ state.visible) :
    let result := initializeMovingStart P r parents pending state
    result.out.children.Valid P ∧ result.out.visible.Nodup ∧
    (∀ u, result.out.children.parent.get u = if u ∈ pending then normalizeMovingStartParent r (parents.get u)
      else state.children.parent.get u) ∧
    (∀ u, u ∈ result.out.visible ↔ (u ∈ pending ∧ normalizeMovingStartParent r (parents.get u) = none) ∨
      u ∈ state.visible) ∧ result.steps ≤ (640*n.log2+444)*pending.length+8 := by
  induction pending generalizing state with
  | nil => simp [initializeMovingStart,h,hNodup]
  | cons v tail ih =>
    obtain ⟨hFresh,hTail⟩ := List.nodup_cons.mp hPending
    let normalized := normalizeMovingStartParent r (parents.get v)
    let marked := markMovingStart P v normalized state
    let next := initializeMovingStart P r parents tail marked.out
    have hNoSelf' : normalized ≠ some v := by
      unfold normalized normalizeMovingStartParent
      cases hOrig : parents.get v with
      | none => simp
      | some a =>
        have ha : a ≠ v := fun he => hNoSelf v (hOrig.trans (congrArg some he))
        by_cases hr : a = r <;> simp [hr,ha]
    obtain ⟨hMarked,hMarkedNodup,hParent,hVisible,hMarkSteps⟩ := markMovingStart_verified hGP hX h hNodup v normalized
      hNoSelf' (hFreshParent v List.mem_cons_self) (hFreshVisible v List.mem_cons_self)
    have hTailParent (u : Fin n) (hu : u ∈ tail) : marked.out.children.parent.get u = none := by
      have hNe : u ≠ v := fun he => hFresh (he ▸ hu)
      rw [hParent u,ite_eq_right hNe]
      exact hFreshParent u (List.mem_cons_of_mem _ hu)
    have hTailVisible (u : Fin n) (hu : u ∈ tail) : u ∉ marked.out.visible := by
      rw [hVisible u]
      rintro (⟨he,_⟩ | huOld)
      · exact hFresh (he ▸ hu)
      · exact hFreshVisible u (List.mem_cons_of_mem _ hu) huOld
    obtain ⟨hNext,hNextNodup,hNextParent,hNextVisible,hNextSteps⟩ := ih hTail hMarked hMarkedNodup hTailParent hTailVisible
    refine ⟨hNext,hNextNodup,?_,?_,?_⟩
    · intro u
      change next.out.children.parent.get u = _
      rw [hNextParent u,hParent u]
      by_cases he : u = v
      · subst u
        simp [hFresh,normalized]
      · by_cases hu : u ∈ tail <;> simp [he,hu]
    · intro u
      change u ∈ next.out.visible ↔ _
      rw [hNextVisible u,hVisible u]
      by_cases he : u = v
      · subst u
        simp [hFresh,normalized]
      · by_cases hu : u ∈ tail <;> simp [he,hu]
    · change marked.steps+next.steps ≤ (640*n.log2+444)*(tail.length+1)+8
      change marked.steps ≤ _ at hMarkSteps
      change next.steps ≤ _ at hNextSteps
      rw [Nat.mul_succ]
      omega

theorem movingStartFromParentRow_verified {P : Input n} (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun v => (P.pt v).1) (r : Fin n) (parents : Vector (Option (Fin n)) n)
    (hNoSelf : ∀ v, parents.get v ≠ some v) :
    let result := movingStartFromParentRow P r parents
    result.out.children.Valid P ∧ result.out.visible.Nodup ∧
    (∀ v, result.out.children.parent.get v = normalizeMovingStartParent r (parents.get v)) ∧
    (∀ v, v ∈ result.out.visible ↔ normalizeMovingStartParent r (parents.get v) = none) ∧
    result.steps ≤ (640*n.log2+456)*n+24 := by
  let empty : MovingStart n := ⟨emptyMovingChildren n,[]⟩
  have hEmpty : empty.children.Valid P := by
    refine ⟨?_,?_,?_,?_⟩
    · intro u
      simp [empty,emptyMovingChildren,Vector.get]
    · intro u
      simpa [empty,emptyMovingChildren,Vector.get] using
        (BalancedStatus.Balanced.nil : BalancedStatus.Balanced P (.nil : MeetingTree.Tree n))
    · intro u
      simp [empty,emptyMovingChildren,Vector.get,RayChildrenOrdered,MeetingTree.Tree.lines]
    · intro a u
      simp [empty,emptyMovingChildren,Vector.get,MeetingTree.Tree.lines]
  obtain ⟨hNew,hNodup,hParent,hVisible,hSteps⟩ := initializeMovingStart_verified hGP hX r parents hNoSelf
    (List.nodup_finRange n) hEmpty (by simp [empty]) (by simp [empty,emptyMovingChildren,Vector.get]) (by simp [empty])
  refine ⟨hNew,hNodup,?_,?_,?_⟩
  · intro v
    simpa [movingStartFromParentRow] using hParent v
  · intro v
    simpa [movingStartFromParentRow,empty] using hVisible v
  · change (initializeMovingStart P r parents (List.finRange n) empty).steps+12*n+16 ≤ _
    change (initializeMovingStart P r parents (List.finRange n) empty).steps ≤ _ at hSteps
    simp only [List.length_finRange,Nat.add_mul] at hSteps ⊢
    omega

theorem normalizeMovingStartParent_none_iff {P : Input n} {S : PolygonSides P R}
    (trees : ∀ v : Fin n, RootPaths P R v) (hGP : Projection.GeneralPosition P) (r v : Fin n) :
    normalizeMovingStartParent r (rootParents trees r v) = none ↔ Sees R (P.pt v) (P.pt r) := by
  by_cases hEq : r = v
  · subst v
    have hRoot := (rootParents_none_iff trees r r).mpr rfl
    have hIn : P.pt r ∈ R := by simpa only [S.closed.closure_eq] using frontier_subset_closure (S.vertices r)
    simp [hRoot,normalizeMovingStartParent,Sees,hIn]
  · have hDirect := rootParents_oneHop trees hGP hEq
    cases hParent : rootParents trees r v with
    | none => exact (hEq ((rootParents_none_iff trees r v).mp hParent)).elim
    | some a =>
      have h : a = r ↔ Sees R (P.pt v) (P.pt r) := by
        rw [Sees,segment_symm ℝ (P.pt v) (P.pt r)]
        simpa only [hParent,Option.some.injEq,Sees] using hDirect
      by_cases he : a = r
      · simp [normalizeMovingStartParent,he,h.mp he]
      · have hNot : ¬ Sees R (P.pt v) (P.pt r) := fun hSeen => he (h.mpr hSeen)
        simp [normalizeMovingStartParent,he,hNot]

theorem movingStartFromExactRoot_verified {P : Input n} {S : PolygonSides P R}
    (trees : ∀ v : Fin n, RootPaths P R v) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun v => (P.pt v).1) (r : Fin n) (parents : Vector (Option (Fin n)) n)
    (hRow : parents.get = rootParents trees r) :
    let result := movingStartFromParentRow P r parents
    result.out.children.Valid P ∧ result.out.visible.Nodup ∧
    (∀ v, result.out.children.parent.get v = normalizeMovingStartParent r (rootParents trees r v)) ∧
    (∀ v, v ∈ result.out.visible ↔ Sees R (P.pt v) (P.pt r)) ∧
    result.steps ≤ (640*n.log2+456)*n+24 := by
  have hNoSelf (v : Fin n) : parents.get v ≠ some v := by
    rw [hRow]
    exact fun h => (rootParents_visible trees h).1 rfl
  obtain ⟨hValid,hNodup,hState,hVisible,hSteps⟩ := movingStartFromParentRow_verified hGP hX r parents hNoSelf
  refine ⟨hValid,hNodup,?_,?_,hSteps⟩
  · simpa only [hRow] using hState
  · intro v
    rw [hVisible,hRow,normalizeMovingStartParent_none_iff (S := S) trees hGP r v]

structure MovingBoundaryReport (n : ℕ) where
  edges : List (Fin n × Fin n)
  processed : ℕ

structure PreparedMovingSide (n : ℕ) where
  edges : List (Fin n × Fin n)
  state : SideSweepState n

def prepareMovingSide (P : Input n) (e : Fin n × Fin n) (state : MovingChildren n)
    (atVertex : List (Fin n)) : Counted (PreparedMovingSide n) :=
  let scanned := scanEndpointTargets P e.1 e.2 atVertex
  let parents := rebaseMovingTargets P e.1 e.2 atVertex state
  let active := buildMovingFan P e scanned.out.nextActive
  let ordered := collectMovingChildren active.out []
  let agenda := buildSideAgenda P parents.out e 0 ordered.out
  ⟨⟨scanned.out.edges,⟨parents.out,active.out,agenda.out⟩⟩,
    scanned.steps+parents.steps+active.steps+ordered.steps+agenda.steps+16⟩

theorem prepareMovingSide_verified {P : Input n} (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun v => (P.pt v).1) {e : Fin n × Fin n} (hE : e.1 ≠ e.2)
    {state : MovingChildren n} (hState : state.Valid P) {atVertex : List (Fin n)} (hDistinct : atVertex.Nodup)
    (hOld : ∀ v ∈ atVertex, state.parent.get v = none ∨ state.parent.get v = some e.1) :
    let result := prepareMovingSide P e state atVertex
    result.out.state.parents.Valid P ∧ BalancedStatus.Balanced P result.out.state.active ∧
    result.out.state.active.lines.Pairwise (fun u v => visibleFanDirectionKey P e (P.pt e.1) u <
      visibleFanDirectionKey P e (P.pt e.1) v) ∧
    (∀ u, u ∈ result.out.state.active.lines ↔ u ∈ atVertex ∧ 0 ≤ orient (P.pt e.1) (P.pt e.2) (P.pt u)) ∧
    SideAgenda.Matches P result.out.state.parents e 0 result.out.state.active.lines result.out.state.agenda ∧
    (∀ v, (e.1,v) ∈ result.out.edges ↔ (P.pt e.1).1 < (P.pt v).1 ∧ v ∈ atVertex) ∧
    (∀ u, result.out.state.parents.parent.get u = if u ∈ atVertex then
        (if 0 ≤ orient (P.pt e.1) (P.pt e.2) (P.pt u) then none else some e.1) else state.parent.get u) ∧
    result.steps ≤ (1872*n.log2+1848)*atVertex.length+56 := by
  let scanned := scanEndpointTargets P e.1 e.2 atVertex
  let parents := rebaseMovingTargets P e.1 e.2 atVertex state
  let active := buildMovingFan P e scanned.out.nextActive
  let ordered := collectMovingChildren active.out []
  let agenda := buildSideAgenda P parents.out e 0 ordered.out
  obtain ⟨hEdges,hNext,hScanSteps⟩ := scanEndpointTargets_verified P e.1 e.2 atVertex
  obtain ⟨hParents,hParentEq,hParentSteps⟩ := rebaseMovingTargets_verified hState hGP hX e.1 e.2 hDistinct hOld
  have hNodup : scanned.out.nextActive.Nodup := by
    change scanned.out.nextActive = _ at hNext
    rw [hNext]
    exact hDistinct.filter _
  have hListed (v : Fin n) : v ∈ scanned.out.nextActive ↔
      v ∈ atVertex ∧ 0 ≤ orient (P.pt e.1) (P.pt e.2) (P.pt v) := by
    rw [hNext,List.mem_filter]
    simp
  let key := visibleFanDirectionKey P e (P.pt e.1)
  obtain ⟨hBalanced,hOrder,hMem,hFanLength,hFanSteps⟩ := buildMovingFan_verified P e scanned.out.nextActive hNodup key
    (fun u hu v hv => movingFanComparison_at_start_verified hGP hX hE ((hListed u).mp hu).2 ((hListed v).mp hv).2)
    (fun u hu v hv hNe => visibleFanDirectionKey_at_start_ne hGP hX hE ((hListed u).mp hu).2 ((hListed v).mp hv).2 hNe)
  have hActiveNodup : active.out.lines.Nodup := List.nodup_iff_pairwise_ne.mpr
    (hOrder.imp (fun h => fun he => lt_irrefl _ (he ▸ h)))
  obtain ⟨hOrdered,hOrderedSteps,_⟩ := collectMovingChildren_verified hBalanced []
  change ordered.out = active.out.lines ++ [] at hOrdered
  rw [List.append_nil] at hOrdered
  obtain ⟨hAgenda,hAgendaSteps⟩ := buildSideAgenda_verified hParents hX e 0 (hOrdered ▸ hActiveNodup)
  change SideAgenda.Matches P parents.out e 0 ordered.out agenda.out at hAgenda
  refine ⟨hParents,hBalanced,hOrder,fun u => (hMem u).trans (hListed u),hOrdered ▸ hAgenda,?_,hParentEq,?_⟩
  · intro v
    change (e.1,v) ∈ scanned.out.edges ↔ _
    rw [hEdges,List.mem_map]
    constructor
    · rintro ⟨u,hu,hEq⟩
      have he : u = v := congrArg Prod.snd hEq
      subst u
      obtain ⟨hMem,hX⟩ := List.mem_filter.mp hu
      exact ⟨of_decide_eq_true hX,hMem⟩
    · rintro ⟨hX,hMem⟩
      exact ⟨v,List.mem_filter.mpr ⟨hMem,decide_eq_true hX⟩,rfl⟩
  · have hLen : scanned.out.nextActive.length ≤ atVertex.length := by
      rw [hNext]
      exact List.length_filter_le _ _
    change active.out.lines.length = scanned.out.nextActive.length at hFanLength
    change ordered.steps ≤ 28*BalancedStatus.size active.out+8 at hOrderedSteps
    rw [hBalanced.size_eq,hFanLength] at hOrderedSteps
    change agenda.steps ≤ (432*n.log2+768)*ordered.out.length+8 at hAgendaSteps
    rw [hOrdered,hFanLength] at hAgendaSteps
    change scanned.steps+parents.steps+active.steps+ordered.steps+agenda.steps+16 ≤ _
    calc
      _ ≤ (64*atVertex.length+8)+((640*n.log2+468)*atVertex.length+8)+
          ((800*n.log2+520)*atVertex.length+8)+(28*atVertex.length+8)+
          ((432*n.log2+768)*atVertex.length+8)+16 := by
        have hFanCost := hFanSteps.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hLen) 8)
        have hOrderCost := hOrderedSteps.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hLen) 8)
        have hAgendaCost := hAgendaSteps.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hLen) 8)
        exact Nat.add_le_add_right
          (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hScanSteps.le hParentSteps)
            hFanCost) hOrderCost) hAgendaCost) 16
      _ = _ := by ring

def prependMovingReport {n : ℕ} (head : List (Fin n × Fin n)) (processed : ℕ)
    (tail : MovingBoundaryReport n) : MovingBoundaryReport n :=
  ⟨head++tail.edges,processed+tail.processed⟩

def continueMovingBoundary (P : Input n) {S : PolygonSides P R} (B : S.CyclicBoundary) :
    List (Fin n × Fin n) → SideSweepState n → Counted (Option (MovingBoundaryReport n))
  | [], _ => ⟨some ⟨[],0⟩,8⟩
  | e :: edges, old =>
    let live := collectMovingChildren old.active []
    let atVertex := collectMovingChildren (old.parents.children.get e.1) live.out
    let prepared := prepareMovingSide P e old.parents atVertex.out
    let passed := runMovingSide P B e prepared.out.state
    match passed.out with
    | none => ⟨none,live.steps+atVertex.steps+prepared.steps+passed.steps+16⟩
    | some result =>
      let tail := continueMovingBoundary P B edges result.state
      ⟨tail.out.map (prependMovingReport prepared.out.edges result.processed),
        live.steps+atVertex.steps+prepared.steps+passed.steps+tail.steps+16*prepared.out.edges.length+24⟩

/-- Reuse the exact one-root parent array, then sweep the supplied
directed side cycle. A failed side scan is exposed as an empty option. -/
def reportMovingBoundaryFromParentRow (P : Input n) {S : PolygonSides P R} (B : S.CyclicBoundary)
    (parents : Vector (Option (Fin n)) n) : List (Fin n × Fin n) → Counted (Option (MovingBoundaryReport n))
  | [] => ⟨some ⟨[],0⟩,8⟩
  | e :: edges =>
    let initial := movingStartFromParentRow P e.1 parents
    let prepared := prepareMovingSide P e initial.out.children initial.out.visible
    let passed := runMovingSide P B e prepared.out.state
    match passed.out with
    | none => ⟨none,initial.steps+prepared.steps+passed.steps+16⟩
    | some result =>
      let tail := continueMovingBoundary P B edges result.state
      ⟨tail.out.map (prependMovingReport prepared.out.edges result.processed),
        initial.steps+prepared.steps+passed.steps+tail.steps+16*prepared.out.edges.length+24⟩

end

end ConvexLean.PolygonVisibility.ParentJournal
