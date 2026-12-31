import ConvexLean.PolygonFunnelFrameSupport
import ConvexLean.PolygonFunnelRawTraversal

/-! Traverse the actual two-arm frames with the raw triangle directory's
existing plan and indexed parent/distance state. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal

open Cost (Counted)
open FunnelSequence
open PathRepresentation (Walk)

noncomputable section

variable {n faces : ℕ} {P : Input n} {R : Set Point} {root : Fin n}

def Plan.labels : Plan n → List (Fin n)
  | .done => []
  | .triangle next left right => next :: (left.labels ++ right.labels)

theorem Plan.labels_length (plan : Plan n) : plan.labels.length = plan.size := by
  induction plan with
  | done => rfl
  | triangle next left right hl hr =>
    simp [Plan.labels,Plan.size,hl,hr,Nat.add_comm]

/-- Every visited face supplies a correctly oriented portal split and
the two portals used by its children. -/
inductive FrameGeometry (P : Input n) (R : Set Point) (root : Fin n) :
    Fin n → Fin n → Plan n → Prop
  | done (p q : Fin n) : FrameGeometry P R root p q .done
  | triangle {p q t : Fin n} {left right : Plan n} (face : FunnelFace P R root p q t)
      (hLeft : FrameGeometry P R root p t left) (hRight : FrameGeometry P R root t q right) :
      FrameGeometry P R root p q (.triangle t left right)

def runFramePlan (P : Input n) : Plan n → FunnelFrame n → State n → Counted (Option (State n))
  | .done, _, state => ⟨some state,8⟩
  | .triangle next left right, frame, state =>
    let selected := stepFunnelFrame P frame next state.distance.get
    match selected.out with
    | none => ⟨none,selected.steps+64⟩
    | some row =>
      let visitedLeft := runFramePlan P left row.left (state.recordParent P next row.parent)
      match visitedLeft.out with
      | none => ⟨none,selected.steps+visitedLeft.steps+64⟩
      | some middle =>
        let visitedRight := runFramePlan P right row.right middle
        ⟨visitedRight.out,selected.steps+visitedLeft.steps+visitedRight.steps+64⟩

/-- The predecessor encoded in a chosen vertex path, with no predecessor
at the root. -/
def chosenVertexParent (F : RootPaths P R root) (v : Fin n) : Option (Fin n) :=
  (root :: F.paths v).dropLast.getLast?

private theorem path_last {a b : Fin n} {xs : List (Fin n)} (h : VertexWalk P R a b xs) :
    (a :: xs).getLast? = some b := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simpa only [List.getLast?_cons_cons] using ih

private theorem dropLast_snoc {A : Type*} (xs : List A) (v : A) :
    (xs ++ [v]).dropLast = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.dropLast_cons_of_ne_nil,ih]

theorem chosenVertexParent_of_append {F : RootPaths P R root} {v t : Fin n}
    (h : F.paths t = F.paths v ++ [t]) : chosenVertexParent F t = some v := by
  rw [chosenVertexParent,h,← List.cons_append,dropLast_snoc]
  exact path_last (F.feasible v)

theorem chosenVertexParent_exists {F : RootPaths P R root} {t : Fin n} (ht : root ≠ t) :
    ∃ v, v ≠ t ∧ F.paths t = F.paths v ++ [t] := by
  obtain ⟨pre,hPre⟩ := List.getLast?_eq_some_iff.mp (path_last (F.feasible t))
  have hNonempty : pre ≠ [] := by
    intro he
    exact ht ((List.cons.inj (show root :: F.paths t = t :: [] by simpa [he] using hPre)).1)
  obtain ⟨before,v,hSplit⟩ : ∃ before v, pre = before ++ [v] := by
    cases hRev : pre.reverse with
    | nil =>
      have hNil : pre = [] := by
        simpa only [List.reverse_reverse,List.reverse_nil] using congrArg List.reverse hRev
      exact (hNonempty hNil).elim
    | cons v rev =>
      exact ⟨rev.reverse,v,by simpa only [List.reverse_reverse,List.reverse_cons] using congrArg List.reverse hRev⟩
  have hPair : [v,t] <:+: root :: F.paths t := by
    rw [hPre,hSplit,List.append_assoc]
    exact List.infix_append_right
  have hNodup := (F.nodup t).sublist hPair.sublist
  exact ⟨v,fun h => (List.nodup_cons.mp hNodup).1 (by simp [h]),F.predecessor_of_infix hPair⟩

def DistancesCorrect (F : RootPaths P R root) (state : State n) (known : List (Fin n)) : Prop :=
  ∀ x ∈ known, state.distance.get x = walkDistance P root (F.paths x)

def RowsCorrect (F : RootPaths P R root) (state : State n) : Prop :=
  ∀ row ∈ state.writes, chosenVertexParent F row.1 = some row.2

theorem recordParent_distances {F : RootPaths P R root} {state : State n} {known : List (Fin n)}
    (hCorrect : DistancesCorrect F state known) {parent t : Fin n} (hKnown : parent ∈ known)
    (hParent : F.paths t = F.paths parent ++ [t]) :
    DistancesCorrect F (state.recordParent P t parent) (t :: known) := by
  intro x hx
  by_cases hEq : x = t
  · subst x
    have hEntry : (state.recordParent P t parent).distance.get t =
        state.distance.get parent+euclideanDistance (P.pt parent) (P.pt t) := by
      change (state.distance.set t.val
        (state.distance.get parent+euclideanDistance (P.pt parent) (P.pt t)) t.isLt)[t.val]'t.isLt = _
      rw [Vector.getElem_set_self]
    rw [hEntry,hCorrect parent hKnown,hParent,walkDistance_append (F.feasible parent)]
    simp [walkDistance]
  · have hEntry : (state.recordParent P t parent).distance.get x = state.distance.get x := by
      have hIndex : t.val ≠ x.val := fun h => hEq (Fin.ext h.symm)
      change (state.distance.set t.val
        (state.distance.get parent+euclideanDistance (P.pt parent) (P.pt t)) t.isLt)[x.val]'x.isLt = _
      rw [Vector.getElem_set_ne t.isLt x.isLt hIndex]
      rfl
    exact hEntry.trans (hCorrect x ((List.mem_cons.mp hx).resolve_left hEq))

theorem recordParent_rows {F : RootPaths P R root} {state : State n} (hCorrect : RowsCorrect F state)
    {parent t : Fin n} (hParent : F.paths t = F.paths parent ++ [t]) :
    RowsCorrect F (state.recordParent P t parent) := by
  intro row hRow
  rcases List.mem_cons.mp hRow with rfl | hOld
  · exact chosenVertexParent_of_append hParent
  · exact hCorrect row hOld

/-- A geometric triangle plan is traversed with real computed parents.
Its correctness includes the indexed distance table, ordered parent
writes, and the absolute cost of every face step. -/
theorem runFramePlan_verified {F : RootPaths P R root} {p q : Fin n} {plan : Plan n}
    (hGeo : FrameGeometry P R root p q plan) {frame : FunnelFrame n}
    (hTrack : frame.Paths F) (hP : frame.leftTip = p) (hQ : frame.rightTip = q)
    {state : State n} {known : List (Fin n)} (hDistances : DistancesCorrect F state known)
    (hRows : RowsCorrect F state) (hUsed : ∀ x, frame.Uses x → x ∈ known)
    (hFresh : ∀ x ∈ plan.labels, x ∉ known) (hDistinct : plan.labels.Nodup) :
    ∃ final, (runFramePlan P plan frame state).out = some final ∧
      (runFramePlan P plan frame state).steps ≤ (3776*n.log2+3624)*plan.size+8 ∧
      DistancesCorrect F final (plan.labels ++ known) ∧ RowsCorrect F final ∧
      final.writes.map Prod.fst = plan.labels.reverse ++ state.writes.map Prod.fst := by
  induction hGeo generalizing frame state known with
  | done p q =>
    exact ⟨state,rfl,by simp [runFramePlan,Plan.size],by simpa [Plan.labels] using hDistances,hRows,
      by simp [Plan.labels]⟩
  | @triangle p q t left right face _ _ ihLeft ihRight =>
    have G : FunnelFace P R root frame.leftTip frame.rightTip t := by rwa [hP,hQ]
    have hNotRoot : root ≠ t := by
      intro he
      apply G.target_not_near
      rw [← congrArg P.pt he]
      exact G.rootNear
    obtain ⟨parent,hNe,hParent⟩ := chosenVertexParent_exists (F := F) hNotRoot
    have hDistanceOnFrame (x : Fin n) (hx : frame.Uses x) :
        state.distance.get x = walkDistance P root (F.paths x) :=
      hDistances x (hUsed x hx)
    obtain ⟨⟨rows,hSelect,hVia,hLP,hLT,hRT,hRQ,⟨tracksLeft⟩,⟨tracksRight⟩⟩,hSelectCost⟩ :=
      stepFunnelFrame_verified hTrack G state.distance.get hDistanceOnFrame hNe hParent
    obtain ⟨choice,_,hChoice,hLocation⟩ :=
      selectFrameParent_verified hTrack G state.distance.get hDistanceOnFrame hNe hParent
    have hParentKnown : parent ∈ known := hChoice ▸ hUsed _ (hLocation.used hTrack)
    let after := state.recordParent P t rows.parent
    have hAfterDist : DistancesCorrect F after (t :: known) := by
      dsimp only [after]
      rw [hVia]
      exact recordParent_distances hDistances hParentKnown hParent
    have hAfterRows : RowsCorrect F after := by
      dsimp only [after]
      rw [hVia]
      exact recordParent_rows hRows hParent
    have hSupport := stepFunnelFrame_support hTrack G state.distance.get hDistanceOnFrame hNe hParent hSelect
    have hUsedL (x : Fin n) (hx : rows.left.Uses x) : x ∈ t :: known := by
      rcases hSupport x (Or.inl hx) with hOld | rfl
      · exact List.mem_cons_of_mem _ (hUsed x hOld)
      · exact List.mem_cons_self
    have hUsedR (x : Fin n) (hx : rows.right.Uses x) : x ∈ left.labels ++ t :: known := by
      apply List.mem_append_right
      rcases hSupport x (Or.inr hx) with hOld | rfl
      · exact List.mem_cons_of_mem _ (hUsed x hOld)
      · exact List.mem_cons_self
    have hNodup : (t :: (left.labels ++ right.labels)).Nodup := hDistinct
    obtain ⟨hNoT,hTogether⟩ := List.nodup_cons.mp hNodup
    obtain ⟨hDistinctL,hDistinctR,hDisjoint⟩ := List.nodup_append.mp hTogether
    have hFreshL (x : Fin n) (hx : x ∈ left.labels) : x ∉ t :: known := by
      intro he
      rcases List.mem_cons.mp he with rfl | hOld
      · exact hNoT (List.mem_append_left _ hx)
      · exact hFresh x (List.mem_cons_of_mem _ (List.mem_append_left _ hx)) hOld
    have hFreshR (x : Fin n) (hx : x ∈ right.labels) : x ∉ left.labels ++ t :: known := by
      intro he
      rcases List.mem_append.mp he with hLeft | hTail
      · exact hDisjoint x hLeft x hx rfl
      · rcases List.mem_cons.mp hTail with rfl | hOld
        · exact hNoT (List.mem_append_right _ hx)
        · exact hFresh x (List.mem_cons_of_mem _ (List.mem_append_right _ hx)) hOld
    obtain ⟨middle,hRunL,hCostL,hDistL,hRowsL,hWritesL⟩ :=
      ihLeft tracksLeft (hLP.trans hP) hLT hAfterDist hAfterRows hUsedL hFreshL hDistinctL
    obtain ⟨final,hRunR,hCostR,hDistR,hRowsR,hWritesR⟩ :=
      ihRight tracksRight hRT (hRQ.trans hQ) hDistL hRowsL hUsedR hFreshR hDistinctR
    refine ⟨final,?_,?_,?_,hRowsR,?_⟩
    · simpa only [runFramePlan,hSelect,← show after = state.recordParent P t rows.parent from rfl,hRunL]
        using hRunR
    · simp only [runFramePlan,hSelect,← show after = state.recordParent P t rows.parent from rfl,hRunL,Plan.size]
      simp only [Nat.mul_add] at hCostL hCostR ⊢
      omega
    · intro x hx
      apply hDistR x
      simp only [Plan.labels,List.cons_append,List.mem_append,List.mem_cons] at hx ⊢
      tauto
    · rw [hWritesR,hWritesL]
      simp only [after,State.recordParent,List.map_cons,Plan.labels,List.reverse_cons,List.reverse_append,
        List.append_assoc,List.cons_append,List.nil_append]

end

end ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal
