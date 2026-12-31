import ConvexLean.PolygonFunnelBoundaryTree

/-! If adjacent roots share the cusp at an entering portal, the arm
suffixes can be shared verbatim and all scores shift by one constant. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence

open scoped List
open BalancedStatus (atRank atRank_spec)
open PathRepresentation (Walk)

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

private theorem end_vertex {a b : Fin n} {xs : List (Fin n)} (h : VertexWalk P R a b xs) :
    (a :: xs).getLast? = some b := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simpa only [List.getLast?_cons_cons] using ih

/-- A suffix of a chosen root path is exactly the chosen path of its
own source. -/
theorem root_path_suffix_unique (trees : ∀ r : Fin n, RootPaths P R r) {r c x : Fin n}
    {tail : List (Fin n)} (hPath : (trees r).paths x = (trees r).paths c ++ tail) :
    tail = (trees c).paths x := by
  let F := trees r
  let G := trees c
  have hWalk := F.suffix_from_cusp hPath
  have hOptimal := F.shortest x
  rw [hPath] at hOptimal
  obtain ⟨pre,hPre⟩ := List.getLast?_eq_some_iff.mp (end_vertex (F.feasible c))
  have hIn : c :: tail <:+: r :: F.paths x := by
    rw [hPath,← List.cons_append,hPre,List.append_assoc]
    exact List.infix_append_right
  exact G.unique x tail hWalk ((F.nodup x).sublist hIn.sublist)
    (minimum_walk_suffix (F.feasible c) hOptimal)

/-- Matching cusps suffice to reuse the exact persistent frame, regardless
of how its old and new root prefixes reach the cusp. -/
def FunnelFrame.Paths.reuse_at_common_cusp (trees : ∀ r : Fin n, RootPaths P R r)
    {frame : FunnelFrame n} {old new : Fin n} (hOld : frame.Paths (trees old))
    {newLeft newRight : List (Fin n)}
    (hLeft : (trees new).paths frame.leftTip = (trees new).paths frame.cusp ++ newLeft)
    (hRight : (trees new).paths frame.rightTip = (trees new).paths frame.cusp ++ newRight) :
    frame.Paths (trees new) where
  leftTail := hOld.leftTail
  rightTail := hOld.rightTail
  left_balanced := hOld.left_balanced
  right_balanced := hOld.right_balanced
  left_lines := hOld.left_lines
  right_lines := hOld.right_lines
  left_path := hLeft.trans (congrArg ((trees new).paths frame.cusp ++ ·)
    ((root_path_suffix_unique trees hLeft).trans (root_path_suffix_unique trees hOld.left_path).symm))
  right_path := hRight.trans (congrArg ((trees new).paths frame.cusp ++ ·)
    ((root_path_suffix_unique trees hRight).trans (root_path_suffix_unique trees hOld.right_path).symm))
  separate := hOld.separate

theorem FunnelFrame.Paths.distance_splits_at_cusp (trees : ∀ r : Fin n, RootPaths P R r)
    {frame : FunnelFrame n} {r x : Fin n} (h : frame.Paths (trees r)) (hx : frame.Uses x) :
    walkDistance P r ((trees r).paths x) =
      walkDistance P r ((trees r).paths frame.cusp) + walkDistance P frame.cusp ((trees frame.cusp).paths x) := by
  have hSuffix : ∃ xs, (trees r).paths x = (trees r).paths frame.cusp ++ xs := by
    rcases hx with hL | hR
    · obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hL
      have hAt : frame.leftArm.lines[i]? = some x := List.getElem?_eq_some_iff.mpr ⟨hi,he⟩
      obtain ⟨xs,_,_,_,_,hPath,_⟩ := split_tracked_arm h.left_lines h.left_path hAt
      exact ⟨xs,hPath⟩
    · obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hR
      have hAt : frame.rightArm.lines[i]? = some x := List.getElem?_eq_some_iff.mpr ⟨hi,he⟩
      obtain ⟨xs,_,_,_,_,hPath,_⟩ := split_tracked_arm h.right_lines h.right_path hAt
      exact ⟨xs,hPath⟩
  obtain ⟨xs,hPath⟩ := hSuffix
  rw [hPath,walkDistance_append ((trees r).feasible frame.cusp),root_path_suffix_unique trees hPath]

private theorem minimumFunnelChoice_congr_comparisons (first second : Fin n → ℝ)
    (choices : List (FunnelChoice n))
    (hCompare : ∀ a ∈ choices, ∀ b ∈ choices, first a.vertex ≤ first b.vertex ↔ second a.vertex ≤ second b.vertex) :
    (minimumFunnelChoice first choices).out = (minimumFunnelChoice second choices).out := by
  induction choices with
  | nil => rfl
  | cons a choices ih =>
    have hLast := ih (fun x hx y hy => hCompare x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
    have hMem := (minimumFunnelChoice_verified first choices).1
    change some (match (minimumFunnelChoice first choices).out with
      | none => a
      | some b => if first a.vertex ≤ first b.vertex then a else b) =
      some (match (minimumFunnelChoice second choices).out with
      | none => a
      | some b => if second a.vertex ≤ second b.vertex then a else b)
    rw [← hLast]
    cases he : (minimumFunnelChoice first choices).out with
    | none => rfl
    | some b =>
      have hb : b ∈ choices := (show MinimumFunnelChoice first choices (some b) by
        simpa only [he] using hMem).1
      change some (if first a.vertex ≤ first b.vertex then a else b) =
        some (if second a.vertex ≤ second b.vertex then a else b)
      have hTest := hCompare a List.mem_cons_self b (List.mem_cons_of_mem _ hb)
      by_cases hFirst : first a.vertex ≤ first b.vertex
      · rw [ite_eq_left hFirst,ite_eq_left (hTest.mp hFirst)]
      · rw [ite_eq_right hFirst,ite_eq_right (fun hSecond => hFirst (hTest.mpr hSecond))]

/-- No query results change when all scores on the arms are translated
by a common constant. -/
theorem selectFrameParent_translate {r t : Fin n} {F : RootPaths P R r} {frame : FunnelFrame n}
    (h : frame.Paths F) (G : FunnelFace P R r frame.leftTip frame.rightTip t)
    (first second : Fin n → ℝ) (offset : ℝ)
    (hShift : ∀ x, frame.Uses x → second x = first x+offset) :
    (selectFrameParent P frame t first).out = (selectFrameParent P frame t second).out := by
  have hL : (atRank frame.leftArm 1).out = h.leftTail.head? := by
    rw [atRank_spec h.left_balanced,h.left_lines,List.getElem?_cons_succ,List.head?_eq_getElem?]
  have hR : (atRank frame.rightArm 1).out = h.rightTail.head? := by
    rw [atRank_spec h.right_balanced,h.right_lines,List.getElem?_cons_succ,List.head?_eq_getElem?]
  cases hLeft : h.leftTail with
  | nil => simp [selectFrameParent,hL,hLeft]
  | cons u left =>
    cases hRight : h.rightTail with
    | nil => simp [selectFrameParent,hL,hR,hLeft,hRight]
    | cons v right =>
      simp only [selectFrameParent,hL,hR,hLeft,hRight,List.head?_cons,selectTwoArmParent]
      apply minimumFunnelChoice_congr_comparisons
      let B := h.boundary hLeft hRight G.split.edge_visible
      have hl : frame.leftArm.lines = B.leftArm := h.left_lines.trans (congrArg (frame.cusp :: ·) hLeft)
      have hr : frame.rightArm.lines = B.rightArm := h.right_lines.trans (congrArg (frame.cusp :: ·) hRight)
      have used (row : FunnelChoice n)
          (hRow : row ∈ (twoArmCandidates P frame.cusp u v frame.leftTip frame.rightTip t frame.leftArm frame.rightArm).out) :
          frame.Uses row.vertex :=
        (twoArmCandidates_sound G B h.left_balanced h.right_balanced hl hr hRow).1.used h
      intro a ha b hb
      have hA := hShift a.vertex (used a ha)
      have hB := hShift b.vertex (used b hb)
      rw [hA,hB]
      constructor <;> intro hh <;> linarith only [hh]

/-- Roots with one shared certified frame make the same exact parent
and position selection. -/
theorem selectFrameParent_shared (trees : ∀ r : Fin n, RootPaths P R r)
    {old new t : Fin n} {frame : FunnelFrame n} (hOld : frame.Paths (trees old))
    (hNew : frame.Paths (trees new)) (G : FunnelFace P R old frame.leftTip frame.rightTip t) :
    (selectFrameParent P frame t (fun x => walkDistance P old ((trees old).paths x))).out =
      (selectFrameParent P frame t (fun x => walkDistance P new ((trees new).paths x))).out := by
  let delta := walkDistance P new ((trees new).paths frame.cusp)-walkDistance P old ((trees old).paths frame.cusp)
  apply selectFrameParent_translate hOld G _ _ delta
  intro x hx
  have hA := hOld.distance_splits_at_cusp trees hx
  have hB := hNew.distance_splits_at_cusp trees hx
  dsimp only [delta]
  linarith only [hA,hB]

end

end ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence
