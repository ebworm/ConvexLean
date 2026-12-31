import ConvexLean.PolygonTautCorner
import ConvexLean.PolygonLocallyTautWalk
import ConvexLean.PolygonFunnelParentOnlyPlan
import ConvexLean.PolygonFunnelChosenCorner

/-! Select a funnel predecessor using only orientation predicates. -/
namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence

open Cost (Counted)
open BalancedStatus (atRank atRank_spec atRank_steps_log size)
open FunnelTraversal (FrameParentPicker chosenVertexParent chosenVertexParent_exists chosenVertexParent_of_append
  chosenVertexParent_eq_some_iff_path append_path_of_chosen_corner)
open scoped List

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {root t : Fin n}

private def acceptsTautChoice (P : Input n) (boundary : Equiv.Perm (Fin n)) (target : Fin n)
    (parents : Fin n → Option (Fin n)) (row : FunnelChoice n) : Bool :=
  match parents row.vertex with
  | none => true
  | some previous => turnBlocksShortcutTest P boundary previous row.vertex target

private def firstTautChoice (accepts : FunnelChoice n → Bool) :
    List (FunnelChoice n) → Counted (Option (FunnelChoice n))
  | [] => ⟨none,8⟩
  | first :: rest =>
    if accepts first then ⟨some first,96⟩
    else let saved := firstTautChoice accepts rest
         ⟨saved.out,saved.steps+88⟩

private def TautChoiceResult (accepts : FunnelChoice n → Bool) (rows : List (FunnelChoice n)) :
    Option (FunnelChoice n) → Prop
  | none => ∀ row ∈ rows, accepts row = false
  | some row => row ∈ rows ∧ accepts row = true

private theorem firstTautChoice_verified (accepts : FunnelChoice n → Bool) (rows : List (FunnelChoice n)) :
    let result := firstTautChoice accepts rows
    TautChoiceResult accepts rows result.out ∧ result.steps ≤ 88*rows.length+8 := by
  induction rows with
  | nil => simp [firstTautChoice,TautChoiceResult]
  | cons first rest ih =>
    by_cases h : accepts first = true
    · simp only [firstTautChoice,h,ite_true,TautChoiceResult,List.mem_cons_self,true_and,List.length_cons]
      omega
    · have hFalse : accepts first = false := Bool.eq_false_iff.mpr h
      obtain ⟨hChoice,hCost⟩ := ih
      simp only [firstTautChoice,ite_eq_right h,List.length_cons]
      refine ⟨?_,by omega⟩
      cases hRest : (firstTautChoice accepts rest).out with
      | none =>
        simp only [hRest,TautChoiceResult] at hChoice ⊢
        intro row hRow
        rcases List.mem_cons.mp hRow with rfl | hRow
        · exact hFalse
        · exact hChoice row hRow
      | some row =>
        simp only [hRest,TautChoiceResult] at hChoice ⊢
        exact ⟨List.mem_cons_of_mem _ hChoice.1,hChoice.2⟩

def selectTautFrameParent (P : Input n) (boundary : Equiv.Perm (Fin n)) : FrameParentPicker n :=
  fun frame target parents =>
    let a := atRank frame.leftArm 1
    let b := atRank frame.rightArm 1
    match a.out,b.out with
    | some u,some v =>
      let choices := twoArmCandidates P frame.cusp u v frame.leftTip frame.rightTip target frame.leftArm frame.rightArm
      let picked := firstTautChoice (acceptsTautChoice P boundary target parents) choices.out
      ⟨picked.out,a.steps+b.steps+choices.steps+picked.steps+20⟩
    | _,_ => ⟨some (.cusp frame.cusp),a.steps+b.steps+12⟩

private theorem selectTautFrameParent_steps {frame : FunnelFrame n} {F : RootPaths P R root}
    (h : frame.Paths F) (boundary : Equiv.Perm (Fin n)) (target : Fin n) (parents : Fin n → Option (Fin n)) :
    (selectTautFrameParent P boundary frame target parents).steps ≤ 704*n.log2+1100 := by
  obtain ⟨hLL,hRL⟩ := h.log_bounds
  have hA := atRank_steps_log h.left_balanced 1
  have hB := atRank_steps_log h.right_balanced 1
  unfold selectTautFrameParent
  cases eU : (atRank frame.leftArm 1).out <;> cases eV : (atRank frame.rightArm 1).out
  <;> simp only [eU,eV] <;> try omega
  case some.some u v =>
    let choices := twoArmCandidates P frame.cusp u v frame.leftTip frame.rightTip target frame.leftArm frame.rightArm
    let picked := firstTautChoice (acceptsTautChoice P boundary target parents) choices.out
    have hChoices := twoArmCandidates_steps h.left_balanced h.right_balanced
      frame.cusp u v frame.leftTip frame.rightTip target
    have hLen := twoArmCandidates_length P frame.cusp u v frame.leftTip frame.rightTip target frame.leftArm frame.rightArm
    have hPick : picked.steps ≤ 88*choices.out.length+8 := (firstTautChoice_verified _ _).2
    change choices.steps ≤ _ at hChoices
    change choices.out.length ≤ _ at hLen
    change (atRank frame.leftArm 1).steps+(atRank frame.rightArm 1).steps+choices.steps+picked.steps+20 ≤ _
    omega

private theorem walk_last {a b : Fin n} {xs : List (Fin n)} (h : VertexWalk P R a b xs) :
    (a :: xs).getLast? = some b := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simpa only [List.getLast?_cons_cons] using ih

private theorem accepted_iff_path (model : LoopRegion P R) (hGP : Projection.GeneralPosition P)
    (F : RootPaths P R root) (parents : Fin n → Option (Fin n)) (row : FunnelChoice n)
    (hRead : parents row.vertex = chosenVertexParent F row.vertex)
    (hFresh : t ∉ root :: F.paths row.vertex) (hSee : Sees R (P.pt row.vertex) (P.pt t)) :
    acceptsTautChoice P model.boundary.next t parents row = true ↔ F.paths t = F.paths row.vertex ++ [t] := by
  let v := row.vertex
  constructor
  · intro hAccept
    apply append_path_of_chosen_corner F model.sides model.left model.compact model.exterior hGP hFresh hSee
    intro a hParent hTurn u hu w hw
    have hBefore := chosenVertexParent_eq_some_iff_path.mp hParent
    have hLeg := F.treeEdge_visible (F.tree_edge_from_last_parent hBefore)
    have hTest : turnBlocksShortcutTest P model.boundary.next a v t = true := by
      simpa only [acceptsTautChoice,hRead,hParent] using hAccept
    exact (turnBlocksShortcut_iff model hGP hTurn hLeg hSee).mp
      ((turnBlocksShortcutTest_spec _ _ _ _ _).mp hTest) u hu w hw
  · intro hPath
    unfold acceptsTautChoice
    rw [hRead]
    split
    · rfl
    · rename_i a hParent
      have hBefore := chosenVertexParent_eq_some_iff_path.mp hParent
      have hLeg := F.treeEdge_visible (F.tree_edge_from_last_parent hBefore)
      obtain ⟨before,hLast⟩ := List.getLast?_eq_some_iff.mp (walk_last (F.feasible a))
      have hTriple : [a,v,t] <:+: root :: F.paths t := by
        rw [hPath,hBefore,← List.cons_append,← List.cons_append,hLast,List.append_assoc,List.append_assoc]
        exact List.infix_append_right
      have hSimple := (F.nodup t).sublist hTriple.sublist
      have ⟨ha,hb,hc⟩ : a ≠ v ∧ a ≠ t ∧ v ≠ t := by
        simpa [List.nodup_cons,not_or,and_assoc] using hSimple
      have hTurn := hGP a v t ha hb hc
      have hTaut : NoVertexShortcut P R (root :: F.paths t) :=
        minimumVertexWalk_no_shortcut model.sides model.left model.compact (F.feasible t) (F.shortest t)
      exact (turnBlocksShortcutTest_spec _ _ _ _ _).mpr
        ((turnBlocksShortcut_iff model hGP hTurn hLeg hSee).mpr (fun _ hu _ hw => hTaut hTriple hTurn hu hw))

private theorem vertex_mem_support {s v : Fin n} {path : List (Fin n)} (h : v ∈ s :: path) :
    P.pt v ∈ vertexWalkSupport P s path := by
  induction path generalizing s with
  | nil => exact show P.pt v = P.pt s from congrArg P.pt (List.mem_singleton.mp h)
  | cons b rest ih =>
    rcases List.mem_cons.mp h with rfl | hTail
    · exact Or.inl (left_mem_segment ℝ _ _)
    · exact Or.inr (ih hTail)

private theorem firstTautTwoArms_verified (model : LoopRegion P R) {frame : FunnelFrame n}
    {F : RootPaths P R root} (track : frame.Paths F)
    (G : FunnelFace P R root frame.leftTip frame.rightTip t) (B : FunnelBoundary F frame.leftTip frame.rightTip)
    (hl : frame.leftArm.lines = B.leftArm) (hr : frame.rightArm.lines = B.rightArm) (hc : frame.cusp = B.cusp)
    (parents : Fin n → Option (Fin n)) (hRead : ∀ x, frame.Uses x → parents x = chosenVertexParent F x)
    {v : Fin n} (hNe : v ≠ t) (hPath : F.paths t = F.paths v ++ [t]) :
    let rows := twoArmCandidates P B.cusp B.u B.v frame.leftTip frame.rightTip t frame.leftArm frame.rightArm
    let picked := firstTautChoice (acceptsTautChoice P model.boundary.next t parents) rows.out
    ∃ choice, picked.out = some choice ∧ choice.vertex = v ∧ choice.Located frame.leftArm frame.rightArm frame.cusp := by
  let rows := twoArmCandidates P B.cusp B.u B.v frame.leftTip frame.rightTip t frame.leftArm frame.rightArm
  let accept := acceptsTautChoice P model.boundary.next t parents
  let picked := firstTautChoice accept rows.out
  have hCandidate (choice : FunnelChoice n) (hRow : choice ∈ rows.out) :
      choice.Located frame.leftArm frame.rightArm frame.cusp ∧
      (accept choice = true ↔ F.paths t = F.paths choice.vertex ++ [t]) := by
    obtain ⟨hLocated,hCycle,hSee⟩ := twoArmCandidates_sound G B track.left_balanced track.right_balanced hl hr hRow
    have hLocation : choice.Located frame.leftArm frame.rightArm frame.cusp := hc.symm ▸ hLocated
    have hNear := B.trace_stays_near G.sides G.leftNeighborhood G.compact G.split G.rootNear
      (B.trace_support_of_mem_cycle hCycle)
    have hPathNear := F.support_stays_near G.sides G.leftNeighborhood G.compact G.split G.rootNear hNear
    have hFresh : t ∉ root :: F.paths choice.vertex := fun h => G.target_not_near (hPathNear (vertex_mem_support h))
    exact ⟨hLocation,accepted_iff_path model G.generalPosition F parents choice
      (hRead _ (hLocation.used track)) hFresh hSee⟩
  obtain ⟨actual,hActual,hActualVertex⟩ :=
    twoArmCandidates_complete G B track.left_balanced track.right_balanced hl hr hNe hPath
  have hAccept : accept actual = true := (hCandidate actual hActual).2.mpr (hActualVertex.symm ▸ hPath)
  have hSelected : TautChoiceResult accept rows.out picked.out := (firstTautChoice_verified accept rows.out).1
  change ∃ choice, picked.out = some choice ∧ _
  cases hOut : picked.out with
  | none =>
    simp only [hOut,TautChoiceResult] at hSelected
    have hFalse := hSelected actual hActual
    rw [hAccept] at hFalse
    cases hFalse
  | some choice =>
    simp only [hOut,TautChoiceResult] at hSelected
    obtain ⟨hLocated,hExact⟩ := hCandidate choice hSelected.1
    have hComputed := chosenVertexParent_of_append (hExact.mp hSelected.2)
    have hTrue := chosenVertexParent_of_append hPath
    exact ⟨choice,rfl,Option.some.inj (hComputed.symm.trans hTrue),hLocated⟩

theorem selectTautFrameParent_verified (model : LoopRegion P R) {F : RootPaths P R root} :
    FrameParentPicker.Verified (selectTautFrameParent P model.boundary.next) F (704*n.log2+1100) := by
  intro frame target track G parents hRead parent hNe hPath
  have hCost := selectTautFrameParent_steps track model.boundary.next target parents
  have hLeftRead : (atRank frame.leftArm 1).out = track.leftTail.head? := by
    rw [atRank_spec track.left_balanced,track.left_lines,List.getElem?_cons_succ,List.head?_eq_getElem?]
  have hRightRead : (atRank frame.rightArm 1).out = track.rightTail.head? := by
    rw [atRank_spec track.right_balanced,track.right_lines,List.getElem?_cons_succ,List.head?_eq_getElem?]
  cases hLeftTail : track.leftTail with
  | nil =>
    have hCusp := track.cusp_is_parent_of_empty_arm G (Or.inl hLeftTail) hNe hPath
    exact ⟨.cusp frame.cusp,by simp [selectTautFrameParent,hLeftRead,hLeftTail],hCusp.symm,rfl,hCost⟩
  | cons u left =>
    cases hRightTail : track.rightTail with
    | nil =>
      have hCusp := track.cusp_is_parent_of_empty_arm G (Or.inr hRightTail) hNe hPath
      exact ⟨.cusp frame.cusp,by simp [selectTautFrameParent,hLeftRead,hRightRead,hLeftTail,hRightTail],
        hCusp.symm,rfl,hCost⟩
    | cons v right =>
      let B := track.boundary hLeftTail hRightTail G.split.edge_visible
      have hl : frame.leftArm.lines = B.leftArm :=
        track.left_lines.trans (congrArg (frame.cusp :: ·) hLeftTail)
      have hr : frame.rightArm.lines = B.rightArm :=
        track.right_lines.trans (congrArg (frame.cusp :: ·) hRightTail)
      obtain ⟨choice,hChoice,hVertex,hLocated⟩ :=
        firstTautTwoArms_verified model track G B hl hr rfl parents hRead hNe hPath
      refine ⟨choice,?_,hVertex,hLocated,hCost⟩
      simpa only [B,FunnelFrame.Paths.boundary,selectTautFrameParent,hLeftRead,hRightRead,hLeftTail,hRightTail,
        List.head?_cons] using hChoice

end
end ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence
