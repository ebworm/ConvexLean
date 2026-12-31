import ConvexLean.PolygonFunnelFrameReuse

/-! The entire far subtree can be reused when changing roots leaves its
entering frame shared. No descendant can gain a different parent there. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal

open FunnelSequence

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

theorem sharedFramePlan_parents_agree (trees : ∀ r : Fin n, RootPaths P R r)
    {old new p q : Fin n} {plan : Plan n}
    (hOldGeo : FrameGeometry P R old p q plan) (hNewGeo : FrameGeometry P R new p q plan)
    {frame : FunnelFrame n} (hP : frame.leftTip = p) (hQ : frame.rightTip = q)
    (hOld : frame.Paths (trees old)) (hNew : frame.Paths (trees new)) :
    ∀ x ∈ plan.labels, chosenVertexParent (trees old) x = chosenVertexParent (trees new) x := by
  induction hOldGeo generalizing frame with
  | done p q => simp [Plan.labels]
  | @triangle p q t left right faceOld _ _ ihL ihR =>
    cases hNewGeo with
    | triangle faceNew gLNew gRNew =>
      have G : FunnelFace P R old frame.leftTip frame.rightTip t := by rwa [hP,hQ]
      have H : FunnelFace P R new frame.leftTip frame.rightTip t := by rwa [hP,hQ]
      have hOldNe : old ≠ t := by
        intro h
        apply G.target_not_near
        rw [← congrArg P.pt h]
        exact G.rootNear
      have hNewNe : new ≠ t := by
        intro h
        apply H.target_not_near
        rw [← congrArg P.pt h]
        exact H.rootNear
      obtain ⟨oldParent,hOldParentNe,hOldPath⟩ := chosenVertexParent_exists (F := trees old) hOldNe
      obtain ⟨newParent,hNewParentNe,hNewPath⟩ := chosenVertexParent_exists (F := trees new) hNewNe
      obtain ⟨a,hA,hAParent,hALocation⟩ := selectFrameParent_verified hOld G
        (fun x => walkDistance P old ((trees old).paths x)) (fun _ _ => rfl) hOldParentNe hOldPath
      obtain ⟨b,hB,hBParent,hBLocation⟩ := selectFrameParent_verified hNew H
        (fun x => walkDistance P new ((trees new).paths x)) (fun _ _ => rfl) hNewParentNe hNewPath
      have hAB : a = b := Option.some.inj (hA.symm.trans ((selectFrameParent_shared trees hOld hNew G).trans hB))
      subst b
      have hSameParent : oldParent = newParent := hAParent.symm.trans hBParent
      have hOldPathTo : (trees old).paths t = (trees old).paths a.vertex ++ [t] :=
        hAParent.symm ▸ hOldPath
      have hNewPathTo : (trees new).paths t = (trees new).paths a.vertex ++ [t] :=
        hBParent.symm ▸ hNewPath
      obtain ⟨oldRows,hRowsOld,_,⟨hOldL⟩,⟨hOldR⟩⟩ :=
        advanceFunnelFrame_tracks hOld G hALocation hOldPathTo
      obtain ⟨newRows,hRowsNew,_,⟨hNewL⟩,⟨hNewR⟩⟩ :=
        advanceFunnelFrame_tracks hNew H hBLocation hNewPathTo
      have hSameRows : oldRows = newRows := Option.some.inj (hRowsOld.symm.trans hRowsNew)
      subst newRows
      obtain ⟨hp,ht,ht',hq⟩ := advanceFunnelFrame_child_portals P frame t hRowsOld
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hAfter
      · rw [chosenVertexParent_of_append hOldPath,chosenVertexParent_of_append hNewPath,hSameParent]
      · rcases List.mem_append.mp hAfter with hLeft | hRight
        · exact ihL gLNew (hp.trans hP) ht hOldL hNewL x hLeft
        · exact ihR gRNew ht' (hq.trans hQ) hOldR hNewR x hRight

end

end ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal
