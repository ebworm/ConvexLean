import ConvexLean.PolygonMeshIndexedReporter

/-! A boundary-rooted funnel traversal storing only indexed parents. The
geometric selector receives the parents already assigned on its two arms. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal

open Cost (Counted)
open FunnelSequence
noncomputable section

variable {n faces : ℕ} {P : Input n} {R : Set Point} {root : Fin n}

abbrev FrameParentPicker (n : ℕ) :=
  FunnelFrame n → Fin n → (Fin n → Option (Fin n)) → Counted (Option (FunnelChoice n))

def FrameParentPicker.Verified (pick : FrameParentPicker n) (F : RootPaths P R root) (budget : ℕ) : Prop :=
  ∀ (frame : FunnelFrame n) (target : Fin n), frame.Paths F →
    FunnelFace P R root frame.leftTip frame.rightTip target → ∀ parents : Fin n → Option (Fin n),
    (∀ x, frame.Uses x → parents x = chosenVertexParent F x) → ∀ v, v ≠ target →
    F.paths target = F.paths v ++ [target] →
    ∃ choice, (pick frame target parents).out = some choice ∧ choice.vertex = v ∧
      choice.Located frame.leftArm frame.rightArm frame.cusp ∧ (pick frame target parents).steps ≤ budget

def runParentFramePlan (P : Input n) (pick : FrameParentPicker n) :
    Plan n → FunnelFrame n → Vector (Option (Fin n)) n → Counted (Option (Vector (Option (Fin n)) n))
  | .done, _, parents => ⟨some parents,8⟩
  | .triangle next left right, frame, parents =>
    let choice := pick frame next parents.get
    match choice.out with
    | none => ⟨none,choice.steps+64⟩
    | some chosen =>
      let advance := advanceFunnelFrame P frame next chosen
      match advance.out with
      | none => ⟨none,choice.steps+advance.steps+64⟩
      | some rows =>
        let recorded := parents.set next.val (some rows.parent) next.isLt
        let visitedLeft := runParentFramePlan P pick left rows.left recorded
        match visitedLeft.out with
        | none => ⟨none,choice.steps+advance.steps+visitedLeft.steps+76⟩
        | some middle =>
          let visitedRight := runParentFramePlan P pick right rows.right middle
          ⟨visitedRight.out,choice.steps+advance.steps+visitedLeft.steps+visitedRight.steps+76⟩

private theorem setParent_correct {F : RootPaths P R root} {parents : Vector (Option (Fin n)) n} {known : List (Fin n)}
    (hExact : ∀ x ∈ known, parents.get x = chosenVertexParent F x) {v t : Fin n}
    (hParent : F.paths t = F.paths v ++ [t]) :
    ∀ x ∈ t :: known, (parents.set t.val (some v) t.isLt).get x = chosenVertexParent F x := by
  intro x hx
  by_cases hEq : x = t
  · subst x
    change (parents.set t.val (some v) t.isLt)[t.val] = chosenVertexParent F t
    rw [Vector.getElem_set_self,chosenVertexParent_of_append hParent]
  · change (parents.set t.val (some v) t.isLt)[x.val] = chosenVertexParent F x
    rw [Vector.getElem_set_ne t.isLt x.isLt (fun he => hEq (Fin.ext he).symm)]
    exact hExact x ((List.mem_cons.mp hx).resolve_left hEq)

theorem runParentFramePlan_verified {F : RootPaths P R root} {pick : FrameParentPicker n} {budget : ℕ}
    (hPick : FrameParentPicker.Verified pick F budget) {p q : Fin n} {plan : Plan n}
    (hGeo : FrameGeometry P R root p q plan) {frame : FunnelFrame n}
    (hTrack : frame.Paths F) (hP : frame.leftTip = p) (hQ : frame.rightTip = q)
    {parents : Vector (Option (Fin n)) n} {known : List (Fin n)}
    (hExact : ∀ x ∈ known, parents.get x = chosenVertexParent F x) (hUsed : ∀ x, frame.Uses x → x ∈ known) :
    ∃ final, (runParentFramePlan P pick plan frame parents).out = some final ∧
      (runParentFramePlan P pick plan frame parents).steps ≤ (budget+3072*n.log2+2724)*plan.size+8 ∧
      ∀ x ∈ plan.labels ++ known, final.get x = chosenVertexParent F x := by
  induction hGeo generalizing frame parents known with
  | done p q => exact ⟨parents,rfl,by simp [runParentFramePlan,Plan.size],by simpa [Plan.labels] using hExact⟩
  | @triangle p q t left right face _ _ ihLeft ihRight =>
    have G : FunnelFace P R root frame.leftTip frame.rightTip t := by rwa [hP,hQ]
    have hNotRoot : root ≠ t := by
      intro he
      exact G.target_not_near ((congrArg P.pt he) ▸ G.rootNear)
    obtain ⟨v,hNe,hParent⟩ := chosenVertexParent_exists (F := F) hNotRoot
    obtain ⟨choice,hChoice,hVertex,hLocated,hSteps⟩ := hPick frame t hTrack G parents.get
      (fun x hx => hExact x (hUsed x hx)) v hNe hParent
    obtain ⟨rows,hRows,hVia,⟨tracksLeft⟩,⟨tracksRight⟩⟩ :=
      advanceFunnelFrame_tracks hTrack G hLocated (hVertex.symm ▸ hParent)
    obtain ⟨hLP,hLT,hRT,hRQ⟩ := advanceFunnelFrame_child_portals P frame t hRows
    have hCost := (advanceFunnelFrame_verified P frame t hTrack.left_balanced hTrack.right_balanced hLocated).2
    have hLog := hTrack.log_bounds
    have hMax := max_le hLog.1 hLog.2
    have hSupport := advanceFunnelFrame_support hTrack hLocated hRows
    let recorded := parents.set t.val (some rows.parent) t.isLt
    have hRecorded : ∀ x ∈ t :: known, recorded.get x = chosenVertexParent F x :=
      setParent_correct hExact ((hVia.trans hVertex).symm ▸ hParent)
    have hUsedL (x : Fin n) (hx : rows.left.Uses x) : x ∈ t :: known := by
      rcases hSupport x (Or.inl hx) with hOld | rfl
      · exact List.mem_cons_of_mem _ (hUsed x hOld)
      · exact List.mem_cons_self
    have hUsedR (x : Fin n) (hx : rows.right.Uses x) : x ∈ left.labels ++ t :: known := by
      apply List.mem_append_right
      rcases hSupport x (Or.inr hx) with hOld | rfl
      · exact List.mem_cons_of_mem _ (hUsed x hOld)
      · exact List.mem_cons_self
    obtain ⟨middle,hRunL,hCostL,hKnownL⟩ := ihLeft tracksLeft (hLP.trans hP) hLT hRecorded hUsedL
    obtain ⟨final,hRunR,hCostR,hKnownR⟩ := ihRight tracksRight hRT (hRQ.trans hQ) hKnownL hUsedR
    refine ⟨final,?_,?_,?_⟩
    · simpa only [runParentFramePlan,hChoice,hRows,← show recorded = parents.set t.val (some rows.parent) t.isLt from rfl,hRunL]
        using hRunR
    · simp only [runParentFramePlan,hChoice,hRows,← show recorded = parents.set t.val (some rows.parent) t.isLt from rfl,hRunL,Plan.size]
      simp only [Nat.mul_add] at hCostL hCostR ⊢
      omega
    · intro x hx
      apply hKnownR x
      simp only [Plan.labels,List.cons_append,List.mem_append,List.mem_cons] at hx ⊢
      tauto

end
end ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal
