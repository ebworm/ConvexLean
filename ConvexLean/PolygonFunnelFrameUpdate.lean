import ConvexLean.PolygonFunnelFramePaths

/-! The persistent frame update preserves both actual chosen root paths
and separation of the two tails in every child. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence

open scoped List
open BalancedStatus (Balanced)

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {root t : Fin n}

private theorem point_in_walk {a v : Fin n} {path : List (Fin n)} (hi : v ∈ a :: path) :
    P.pt v ∈ vertexWalkSupport P a path := by
  induction path generalizing a with
  | nil => exact show P.pt v = P.pt a from congrArg P.pt (List.mem_singleton.mp hi)
  | cons b rest ih =>
    rcases List.mem_cons.mp hi with rfl | hTail
    · exact Or.inl (left_mem_segment ℝ _ _)
    · exact Or.inr (ih hTail)

theorem FunnelFrame.Paths.target_fresh_in_tails {frame : FunnelFrame n} {F : RootPaths P R root}
    (h : frame.Paths F) (G : FunnelFace P R root frame.leftTip frame.rightTip t) :
    t ∉ h.leftTail ∧ t ∉ h.rightTail := by
  have hClosedPortal : segment ℝ (P.pt frame.leftTip) (P.pt frame.rightTip) ⊆ G.split.near := by
    rw [← G.split.shared]
    exact Set.inter_subset_left
  have hL := F.support_stays_near G.sides G.leftNeighborhood G.compact G.split G.rootNear
    (hClosedPortal (left_mem_segment ℝ _ _))
  have hR := F.support_stays_near G.sides G.leftNeighborhood G.compact G.split G.rootNear
    (hClosedPortal (right_mem_segment ℝ _ _))
  constructor
  · intro ht
    have hList : t ∈ root :: F.paths frame.leftTip := by
      rw [h.left_path]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ ht)
    exact G.target_not_near (hL (point_in_walk hList))
  · intro ht
    have hList : t ∈ root :: F.paths frame.rightTip := by
      rw [h.right_path]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ ht)
    exact G.target_not_near (hR (point_in_walk hList))

private theorem append_edge {V : Type*} {old front : List V} {c v t : V}
    (h : old ++ [v] = c :: front) :
    old ++ [v,t] = c :: (front ++ [t]) := by
  change old ++ ([v] ++ [t]) = _
  rw [← List.append_assoc,h]
  rfl

private theorem singleton_disjoint_left {V : Type*} {t : V} {xs : List V} (h : t ∉ xs) :
    ∀ x ∈ [t], x ∉ xs := by
  intro x hx
  rwa [List.mem_singleton.mp hx]

private theorem singleton_disjoint_right {V : Type*} {t : V} {xs : List V} (h : t ∉ xs) :
    ∀ x ∈ xs, x ∉ [t] := by
  intro x hx hx'
  exact h (List.mem_singleton.mp hx' ▸ hx)

/-- Both child frames from a verified local choice again track exactly
the chosen geodesic arms. -/
theorem advanceFunnelFrame_tracks {frame : FunnelFrame n} {F : RootPaths P R root}
    (h : frame.Paths F) (G : FunnelFace P R root frame.leftTip frame.rightTip t)
    {choice : FunnelChoice n} (hLocation : choice.Located frame.leftArm frame.rightArm frame.cusp)
    (hParent : F.paths t = F.paths choice.vertex ++ [t]) :
    ∃ rows, (advanceFunnelFrame P frame t choice).out = some rows ∧ rows.parent = choice.vertex ∧
      Nonempty (rows.left.Paths F) ∧ Nonempty (rows.right.Paths F) := by
  obtain ⟨hFreshL,hFreshR⟩ := h.target_fresh_in_tails G
  cases choice with
  | cusp via =>
    change via = frame.cusp at hLocation
    subst via
    refine ⟨_,rfl,rfl,⟨?_⟩,⟨?_⟩⟩
    · exact ⟨h.leftTail,[t],h.left_balanced,twoVertexArm_balanced P frame.cusp t,
        h.left_lines,rfl,h.left_path,hParent,singleton_disjoint_right hFreshL⟩
    · exact ⟨[t],h.rightTail,twoVertexArm_balanced P frame.cusp t,h.right_balanced,
        rfl,h.right_lines,hParent,h.right_path,singleton_disjoint_left hFreshR⟩
  | left rank via =>
    have hAt : frame.leftArm.lines[rank]? = some via := hLocation
    obtain ⟨front,suffix,hTake,hDrop,hTail,hAtV,hAtTip⟩ := split_tracked_arm h.left_lines h.left_path hAt
    obtain ⟨⟨row,hOut,hVia,hExtended,hRemaining,hExt,hRest⟩,_⟩ := extendArmAt_verified P h.left_balanced hAt t
    have hSome := show (advanceFunnelFrame P frame t (.left rank via)).out =
        some ⟨row.parent,⟨row.parent,frame.leftTip,t,row.remaining,twoVertexArm P row.parent t⟩,
          ⟨frame.cusp,t,frame.rightTip,row.extended,frame.rightArm⟩⟩ by
      simp only [advanceFunnelFrame,hOut]
    have hVParent : F.paths t = F.paths via ++ [t] := hParent
    refine ⟨_,hSome,hVia,⟨?_⟩,⟨?_⟩⟩
    · refine ⟨suffix,[t],hRemaining,twoVertexArm_balanced P row.parent t,
        ?_,rfl,?_,?_,singleton_disjoint_right ?_⟩
      · rw [hRest,hDrop,hVia]
      · rw [hVia]
        exact hAtTip
      · rw [hVia]
        exact hVParent
      · intro ht
        exact hFreshL (hTail.symm ▸ List.mem_append_right front ht)
    · refine ⟨front ++ [t],h.rightTail,hExtended,h.right_balanced,?_,h.right_lines,?_,h.right_path,?_⟩
      · exact hExt.trans (append_edge hTake)
      · rw [hVParent,hAtV,List.append_assoc]
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact h.separate x (hTail.symm ▸ List.mem_append_left suffix hx)
        · exact singleton_disjoint_left hFreshR x hx
  | right rank via =>
    have hAt : frame.rightArm.lines[rank]? = some via := hLocation
    obtain ⟨front,suffix,hTake,hDrop,hTail,hAtV,hAtTip⟩ := split_tracked_arm h.right_lines h.right_path hAt
    obtain ⟨⟨row,hOut,hVia,hExtended,hRemaining,hExt,hRest⟩,_⟩ := extendArmAt_verified P h.right_balanced hAt t
    have hSome := show (advanceFunnelFrame P frame t (.right rank via)).out =
        some ⟨row.parent,⟨frame.cusp,frame.leftTip,t,frame.leftArm,row.extended⟩,
          ⟨row.parent,t,frame.rightTip,twoVertexArm P row.parent t,row.remaining⟩⟩ by
      simp only [advanceFunnelFrame,hOut]
    have hVParent : F.paths t = F.paths via ++ [t] := hParent
    refine ⟨_,hSome,hVia,⟨?_⟩,⟨?_⟩⟩
    · refine ⟨h.leftTail,front ++ [t],h.left_balanced,hExtended,h.left_lines,?_,h.left_path,?_,?_⟩
      · exact hExt.trans (append_edge hTake)
      · rw [hVParent,hAtV,List.append_assoc]
      · intro x hx hIn
        rcases List.mem_append.mp hIn with hIn | hIn
        · exact h.separate x hx (hTail.symm ▸ List.mem_append_left suffix hIn)
        · exact singleton_disjoint_right hFreshL x hx hIn
    · refine ⟨[t],suffix,twoVertexArm_balanced P row.parent t,hRemaining,rfl,?_,?_,?_,
        singleton_disjoint_left ?_⟩
      · rw [hRest,hDrop,hVia]
      · rw [hVia]
        exact hVParent
      · rw [hVia]
        exact hAtTip
      · intro ht
        exact hFreshR (hTail.symm ▸ List.mem_append_right front ht)

end

end ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence
