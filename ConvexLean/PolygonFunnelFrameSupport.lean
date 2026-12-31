import ConvexLean.PolygonFunnelFrameStep

/-! Child arms contain only already tracked vertices and the vertex just
introduced. This is the distance-table invariant for the traversal. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence

open BalancedStatus (Balanced)
open MeetingTree (Tree)

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {root t : Fin n}

def FunnelFrame.Uses (frame : FunnelFrame n) (v : Fin n) : Prop :=
    v ∈ frame.leftArm.lines ∨ v ∈ frame.rightArm.lines

theorem FunnelChoice.Located.used {frame : FunnelFrame n} {F : RootPaths P R root}
    (h : frame.Paths F) {choice : FunnelChoice n}
    (hLocation : choice.Located frame.leftArm frame.rightArm frame.cusp) : frame.Uses choice.vertex := by
  cases choice with
  | left _ _ => exact Or.inl (List.mem_of_getElem? hLocation)
  | right _ _ => exact Or.inr (List.mem_of_getElem? hLocation)
  | cusp v =>
    change v = frame.cusp at hLocation
    exact Or.inl (by change v ∈ frame.leftArm.lines; rw [h.left_lines,hLocation]; exact List.mem_cons_self)

private theorem extension_support {arm : Tree n} (hArm : Balanced P arm) {rank : ℕ}
    {via : Fin n} (hAt : arm.lines[rank]? = some via) {row : ArmExtension n}
    (hRow : (extendArmAt P arm rank t).out = some row) :
    row.parent = via ∧ (∀ v ∈ row.extended.lines, v ∈ arm.lines ∨ v = t) ∧
      ∀ v ∈ row.remaining.lines, v ∈ arm.lines := by
  obtain ⟨⟨other,hOther,hVia,_,_,hExtended,hRemaining⟩,_⟩ := extendArmAt_verified P hArm hAt t
  have hSame := Option.some.inj (hRow.symm.trans hOther)
  subst other
  have hViaMem := List.mem_of_getElem? hAt
  refine ⟨hVia,?_,?_⟩
  · intro v hv
    rw [hExtended] at hv
    rcases List.mem_append.mp hv with hOld | hEdge
    · exact Or.inl (List.mem_of_mem_take hOld)
    · rcases (show v = via ∨ v = t by simpa using hEdge) with rfl | rfl
      · exact Or.inl hViaMem
      · exact Or.inr rfl
  · intro v hv
    rw [hRemaining] at hv
    exact List.mem_of_mem_drop hv

private theorem two_vertex_support {a v : Fin n} (h : v ∈ (twoVertexArm P a t).lines) :
    v = a ∨ v = t := by
  change v ∈ [a,t] at h
  simpa using h

theorem advanceFunnelFrame_support {frame : FunnelFrame n} {F : RootPaths P R root} (h : frame.Paths F)
    {choice : FunnelChoice n} (hLocation : choice.Located frame.leftArm frame.rightArm frame.cusp)
    {rows : ChildFrames n} (hRows : (advanceFunnelFrame P frame t choice).out = some rows) :
    ∀ v, (rows.left.Uses v ∨ rows.right.Uses v) → frame.Uses v ∨ v = t := by
  cases choice with
  | cusp v =>
    change v = frame.cusp at hLocation
    subst v
    have hEq : some _ = some rows := hRows
    cases Option.some.inj hEq
    intro w hw
    have hEdge (he : w ∈ (twoVertexArm P frame.cusp t).lines) : frame.Uses w ∨ w = t := by
      rcases two_vertex_support he with rfl | rfl
      · exact Or.inl (Or.inl (by rw [h.left_lines]; exact List.mem_cons_self))
      · exact Or.inr rfl
    rcases hw with (hL | hL) | (hR | hR)
    · exact Or.inl (Or.inl hL)
    · exact hEdge hL
    · exact hEdge hR
    · exact Or.inl (Or.inr hR)
  | left rank via =>
    have hAt : frame.leftArm.lines[rank]? = some via := hLocation
    unfold advanceFunnelFrame at hRows
    cases hCut : (extendArmAt P frame.leftArm rank t).out with
    | none => simp only [hCut] at hRows; cases hRows
    | some row =>
      obtain ⟨hVia,hExt,hTail⟩ := extension_support h.left_balanced hAt hCut
      simp only [hCut] at hRows
      cases Option.some.inj hRows
      intro w hw
      rcases hw with (hL | hL) | (hR | hR)
      · exact Or.inl (Or.inl (hTail w hL))
      · rcases two_vertex_support hL with rfl | rfl
        · exact Or.inl (Or.inl (hVia.symm ▸ List.mem_of_getElem? hAt))
        · exact Or.inr rfl
      · exact (hExt w hR).elim (fun he => Or.inl (Or.inl he)) Or.inr
      · exact Or.inl (Or.inr hR)
  | right rank via =>
    have hAt : frame.rightArm.lines[rank]? = some via := hLocation
    unfold advanceFunnelFrame at hRows
    cases hCut : (extendArmAt P frame.rightArm rank t).out with
    | none => simp only [hCut] at hRows; cases hRows
    | some row =>
      obtain ⟨hVia,hExt,hTail⟩ := extension_support h.right_balanced hAt hCut
      simp only [hCut] at hRows
      cases Option.some.inj hRows
      intro w hw
      rcases hw with (hL | hL) | (hR | hR)
      · exact Or.inl (Or.inl hL)
      · exact (hExt w hL).elim (fun he => Or.inl (Or.inr he)) Or.inr
      · rcases two_vertex_support hR with rfl | rfl
        · exact Or.inl (Or.inr (hVia.symm ▸ List.mem_of_getElem? hAt))
        · exact Or.inr rfl
      · exact Or.inl (Or.inr (hTail w hR))

theorem stepFunnelFrame_support {frame : FunnelFrame n} {F : RootPaths P R root}
    (h : frame.Paths F) (G : FunnelFace P R root frame.leftTip frame.rightTip t)
    (distance : Fin n → ℝ) (hDistance : ∀ x, frame.Uses x → distance x = walkDistance P root (F.paths x))
    {parent : Fin n} (hNe : parent ≠ t) (hParent : F.paths t = F.paths parent ++ [t])
    {rows : ChildFrames n} (hRows : (stepFunnelFrame P frame t distance).out = some rows) :
    ∀ v, (rows.left.Uses v ∨ rows.right.Uses v) → frame.Uses v ∨ v = t := by
  obtain ⟨choice,hPick,_,hLocation⟩ := selectFrameParent_verified h G distance hDistance hNe hParent
  have hAdvance : (advanceFunnelFrame P frame t choice).out = some rows := by
    simpa only [stepFunnelFrame,hPick] using hRows
  exact advanceFunnelFrame_support h hLocation hAdvance

end

end ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence
