import ConvexLean.PolygonFunnelFrameUpdate

/-! One counted frame step computes the real parent for either a proper
fork or a degenerate portal and preserves both child frames. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence

open scoped List
open BalancedStatus (size atRank atRank_spec atRank_steps_log)
open Cost (Counted)

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {root t : Fin n}

def selectFrameParent (P : Input n) (frame : FunnelFrame n) (target : Fin n)
    (distance : Fin n → ℝ) : Counted (Option (FunnelChoice n)) :=
  let a := atRank frame.leftArm 1
  let b := atRank frame.rightArm 1
  match a.out,b.out with
  | some u,some v =>
    let chosen := selectTwoArmParent P frame.cusp u v frame.leftTip frame.rightTip target
      frame.leftArm frame.rightArm distance
    ⟨chosen.out,a.steps+b.steps+chosen.steps+12⟩
  | _,_ => ⟨some (.cusp frame.cusp),a.steps+b.steps+12⟩

theorem FunnelFrame.Paths.log_bounds {frame : FunnelFrame n} {F : RootPaths P R root} (h : frame.Paths F) :
    (size frame.leftArm).log2 ≤ n.log2 ∧ (size frame.rightArm).log2 ≤ n.log2 := by
  have fact {k : ℕ} (hPos : 0 < k) (hLe : k ≤ n) : k.log2 ≤ n.log2 :=
    (Nat.le_log2 (hPos.trans_le hLe).ne').mpr ((Nat.log2_self_le hPos.ne').trans hLe)
  exact ⟨fact (by rw [h.left_balanced.size_eq,h.left_lines]; simp)
    (size_le_of_nodup h.left_balanced h.left_nodup),
    fact (by rw [h.right_balanced.size_eq,h.right_lines]; simp)
      (size_le_of_nodup h.right_balanced h.right_nodup)⟩

theorem selectFrameParent_steps {frame : FunnelFrame n} {F : RootPaths P R root}
    (h : frame.Paths F) (t : Fin n) (distance : Fin n → ℝ) :
    (selectFrameParent P frame t distance).steps ≤ 704*n.log2+900 := by
  obtain ⟨hLL,hRL⟩ := h.log_bounds
  have ha := atRank_steps_log h.left_balanced 1
  have hb := atRank_steps_log h.right_balanced 1
  unfold selectFrameParent
  cases eu : (atRank frame.leftArm 1).out <;> cases ev : (atRank frame.rightArm 1).out
  <;> simp only [eu,ev] <;> try omega
  case some.some u v =>
    have hChoose := selectTwoArmParent_steps h.left_balanced h.right_balanced
      frame.cusp u v frame.leftTip frame.rightTip t distance
    change (atRank frame.leftArm 1).steps+(atRank frame.rightArm 1).steps+
      (selectTwoArmParent P frame.cusp u v frame.leftTip frame.rightTip t frame.leftArm frame.rightArm distance).steps+12 ≤ _
    omega

/-- Runtime endpoint detection needs two indexed reads. Either the
nondegenerate tangent selector or the degenerate cusp choice is exact. -/
theorem selectFrameParent_verified {frame : FunnelFrame n} {F : RootPaths P R root}
    (h : frame.Paths F) (G : FunnelFace P R root frame.leftTip frame.rightTip t)
    (distance : Fin n → ℝ) (hDistance : ∀ x, (x ∈ frame.leftArm.lines ∨ x ∈ frame.rightArm.lines) →
      distance x = walkDistance P root (F.paths x))
    {parent : Fin n} (hNe : parent ≠ t) (hParent : F.paths t = F.paths parent ++ [t]) :
    ∃ row, (selectFrameParent P frame t distance).out = some row ∧ row.vertex = parent ∧
      row.Located frame.leftArm frame.rightArm frame.cusp := by
  have hLeftRead : (atRank frame.leftArm 1).out = h.leftTail.head? := by
    rw [atRank_spec h.left_balanced,h.left_lines,List.getElem?_cons_succ,List.head?_eq_getElem?]
  have hRightRead : (atRank frame.rightArm 1).out = h.rightTail.head? := by
    rw [atRank_spec h.right_balanced,h.right_lines,List.getElem?_cons_succ,List.head?_eq_getElem?]
  cases hLeftTail : h.leftTail with
  | nil =>
    have hCusp := h.cusp_is_parent_of_empty_arm G (Or.inl hLeftTail) hNe hParent
    exact ⟨.cusp frame.cusp,by simp [selectFrameParent,hLeftRead,hLeftTail],hCusp.symm,rfl⟩
  | cons u left =>
    cases hRightTail : h.rightTail with
    | nil =>
      have hCusp := h.cusp_is_parent_of_empty_arm G (Or.inr hRightTail) hNe hParent
      exact ⟨.cusp frame.cusp,by simp [selectFrameParent,hLeftRead,hRightRead,hLeftTail,hRightTail],
        hCusp.symm,rfl⟩
    | cons v right =>
      let B := h.boundary hLeftTail hRightTail G.split.edge_visible
      have hl : frame.leftArm.lines = B.leftArm :=
        h.left_lines.trans (congrArg (frame.cusp :: ·) hLeftTail)
      have hr : frame.rightArm.lines = B.rightArm :=
        h.right_lines.trans (congrArg (frame.cusp :: ·) hRightTail)
      have hDist (x : Fin n) (hx : x ∈ B.cycleVertices) : distance x = walkDistance P root (F.paths x) := by
        apply hDistance
        rcases List.mem_append.mp hx with hL | hR
        · exact Or.inl (hl.symm ▸ (show x ∈ B.leftArm from hL))
        · exact Or.inr (hr.symm ▸
            (show x ∈ B.rightArm from List.mem_cons_of_mem _ (List.mem_reverse.mp hR)))
      obtain ⟨⟨row,hSelected,hVertex,hLocation⟩,_⟩ :=
        selectTwoArmParent_verified G B h.left_balanced h.right_balanced hl hr distance hDist hNe hParent
      refine ⟨row,?_,hVertex,hLocation⟩
      simpa only [B,FunnelFrame.Paths.boundary,selectFrameParent,hLeftRead,hRightRead,hLeftTail,hRightTail,
        List.head?_cons] using hSelected

def stepFunnelFrame (P : Input n) (frame : FunnelFrame n) (target : Fin n)
    (distance : Fin n → ℝ) : Counted (Option (ChildFrames n)) :=
  let choice := selectFrameParent P frame target distance
  match choice.out with
  | none => ⟨none,choice.steps+12⟩
  | some row =>
    let advanced := advanceFunnelFrame P frame target row
    ⟨advanced.out,choice.steps+advanced.steps+12⟩

theorem advanceFunnelFrame_child_portals (P : Input n) (frame : FunnelFrame n) (t : Fin n)
    {choice : FunnelChoice n} {rows : ChildFrames n}
    (h : (advanceFunnelFrame P frame t choice).out = some rows) :
    rows.left.leftTip = frame.leftTip ∧ rows.left.rightTip = t ∧
      rows.right.leftTip = t ∧ rows.right.rightTip = frame.rightTip := by
  cases choice with
  | cusp v =>
    have he : some _ = some rows := h
    cases Option.some.inj he
    exact ⟨rfl,rfl,rfl,rfl⟩
  | left k v =>
    unfold advanceFunnelFrame at h
    cases hCut : (extendArmAt P frame.leftArm k t).out <;> simp only [hCut] at h
    · cases h
    · cases Option.some.inj h
      exact ⟨rfl,rfl,rfl,rfl⟩
  | right k v =>
    unfold advanceFunnelFrame at h
    cases hCut : (extendArmAt P frame.rightArm k t).out <;> simp only [hCut] at h
    · cases h
    · cases Option.some.inj h
      exact ⟨rfl,rfl,rfl,rfl⟩

/-- Correctness and the absolute logarithmic cost of a complete face
transition, including generation of its two persistent child frames. -/
theorem stepFunnelFrame_verified {frame : FunnelFrame n} {F : RootPaths P R root}
    (h : frame.Paths F) (G : FunnelFace P R root frame.leftTip frame.rightTip t)
    (distance : Fin n → ℝ) (hDistance : ∀ x, (x ∈ frame.leftArm.lines ∨ x ∈ frame.rightArm.lines) →
      distance x = walkDistance P root (F.paths x)) {parent : Fin n}
    (hNe : parent ≠ t) (hParent : F.paths t = F.paths parent ++ [t]) :
    let result := stepFunnelFrame P frame t distance
    (∃ rows, result.out = some rows ∧ rows.parent = parent ∧
      rows.left.leftTip = frame.leftTip ∧ rows.left.rightTip = t ∧
      rows.right.leftTip = t ∧ rows.right.rightTip = frame.rightTip ∧
      Nonempty (rows.left.Paths F) ∧ Nonempty (rows.right.Paths F)) ∧
    result.steps ≤ 3776*n.log2+3552 := by
  obtain ⟨choice,hChoice,hVertex,hLocation⟩ := selectFrameParent_verified h G distance hDistance hNe hParent
  have hStepParent : F.paths t = F.paths choice.vertex ++ [t] := hVertex.symm ▸ hParent
  obtain ⟨rows,hRows,hVia,hLeft,hRight⟩ := advanceFunnelFrame_tracks h G hLocation hStepParent
  have hSelect := selectFrameParent_steps h t distance
  have hAdvance := (advanceFunnelFrame_verified P frame t h.left_balanced h.right_balanced hLocation).2
  obtain ⟨hLL,hRL⟩ := h.log_bounds
  have hMax := max_le hLL hRL
  obtain ⟨hLP,hLT,hRT,hRQ⟩ := advanceFunnelFrame_child_portals P frame t hRows
  simp only [stepFunnelFrame,hChoice]
  exact ⟨⟨rows,hRows,hVia.trans hVertex,hLP,hLT,hRT,hRQ,hLeft,hRight⟩,by omega⟩

end

end ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence
