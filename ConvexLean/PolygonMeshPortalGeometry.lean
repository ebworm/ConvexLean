import ConvexLean.PolygonDualCuts
import ConvexLean.PolygonFunnelFarSide
import ConvexLean.PolygonFunnelLocalSight

/-! Geometric funnel entries supplied by the actual edges of a clockwise mesh. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal

open scoped Topology
noncomputable section

variable {n faces : ℕ} {P : Input n} {R : Set Point}

theorem RawTriangles.shared_contact_off_segment (T : RawTriangles n faces)
    (hGP : Projection.GeneralPosition P) (hClockwise : ∀ i, T.faceTurn P i < 0)
    (hMesh : T.Conforming P) {a b : Fin n} (hAB : a ≠ b) {g h : Entry faces}
    (hNe : g.face ≠ h.face) (hShared : T.sharedEdge g h)
    (hOther : ((T.occurrence g).first ≠ a ∨ (T.occurrence g).second ≠ b) ∧
      ((T.occurrence g).first ≠ b ∨ (T.occurrence g).second ≠ a)) :
    ((T.faceRegion P g.face ∩ T.faceRegion P h.face) \ segment ℝ (P.pt a) (P.pt b)).Nonempty := by
  rw [T.shared_edge_intersection hClockwise hMesh hNe hShared]
  by_contra hEmpty
  have hSub : segment ℝ (P.pt (T.occurrence g).first) (P.pt (T.occurrence g).second) ⊆
      segment ℝ (P.pt a) (P.pt b) := by
    intro x hx
    by_contra ho
    exact hEmpty ⟨x, hx, ho⟩
  have hFirst := vertex_or_endpoint hGP hAB (segment_collinear (hSub (left_mem_segment ℝ _ _)))
  have hSecond := vertex_or_endpoint hGP hAB (segment_collinear (hSub (right_mem_segment ℝ _ _)))
  have hEndpoints := T.occurrence_endpoints_ne hClockwise g
  rcases hFirst with hf | hf <;> rcases hSecond with hs | hs
  · exact hEndpoints (hf.trans hs.symm)
  · exact hOther.1.elim (fun ho => ho hf) (fun ho => ho hs)
  · exact hOther.2.elim (fun ho => ho hf) (fun ho => ho hs)
  · exact hEndpoints (hf.trans hs.symm)

theorem RawTriangles.contact_other_than_portal (T : RawTriangles n faces)
    (hGP : Projection.GeneralPosition P) (hClockwise : ∀ i, T.faceTurn P i < 0)
    (hMesh : T.Conforming P) {e f : Entry faces} (hEF : e.face ≠ f.face) (hShared : T.sharedEdge e f)
    (C : DirectedDualCut T.dualAdjacent f.face e.face) (i j : {i // C.side i = true})
    (hAdj : T.dualAdjacent i.val j.val) :
    ((T.faceRegion P i.val ∩ T.faceRegion P j.val) \
      segment ℝ (P.pt (T.occurrence e).first) (P.pt (T.occurrence e).second)).Nonempty := by
  obtain ⟨hij, k, l, hkl⟩ := hAdj
  let g : Entry faces := ⟨i.val, k⟩
  let h : Entry faces := ⟨j.val, l⟩
  apply T.shared_contact_off_segment hGP hClockwise hMesh (T.occurrence_endpoints_ne hClockwise e)
    (g := g) (h := h) hij hkl
  have hNot : ¬ T.sharedEdge e g := by
    intro hEG
    have hOnly := T.edge_only_two hMesh (fun he => hEF (congrArg Entry.face he)) hShared
    rcases hOnly g hEG with hg | hg
    · have hEH : T.sharedEdge e h := hEG.trans hkl
      rcases hOnly h hEH with hh | hh
      · exact hij ((congrArg Entry.face hg).trans (congrArg Entry.face hh).symm)
      · exact Bool.false_ne_true (C.source_near.symm.trans ((congrArg (C.side ∘ Entry.face) hh).symm.trans j.property))
    · exact Bool.false_ne_true (C.source_near.symm.trans ((congrArg (C.side ∘ Entry.face) hg).symm.trans i.property))
  constructor
  · by_contra! hp
    exact hNot ((EdgeOccurrence.key_eq_iff _ _).mpr (Or.inl (Prod.ext hp.1.symm hp.2.symm)))
  · by_contra! hp
    exact hNot ((EdgeOccurrence.key_eq_iff _ _).mpr (Or.inr (Prod.ext hp.2.symm hp.1.symm)))

def RawTriangles.portalSplit (T : RawTriangles n faces)
    (S : PolygonSides P R) (B : S.CyclicBoundary) (hLeft : S.LeftNeighborhood)
    (hGP : Projection.GeneralPosition P) (hClockwise : ∀ i, T.faceTurn P i < 0)
    (hMesh : T.Conforming P) (hCover : (⋃ i, T.faceRegion P i) = R)
    {e f : Entry faces} (hNe : e.face ≠ f.face) (hShared : T.sharedEdge e f)
    (C : DirectedDualCut T.dualAdjacent f.face e.face) :
    PortalSplit R (P.pt (T.occurrence e).first) (P.pt (T.occurrence e).second) := by
  have hContact := T.shared_edge_intersection hClockwise hMesh hNe hShared
  refine PortalSplit.ofPolygonDualBridge S B hLeft hGP (T.faceRegion P) C.side T.dualAdjacent
    (T.face_closed P) (T.face_convex P) (T.face_nontrivial hMesh) hCover
    (fun _ _ hN hMeet => T.dualAdjacent_of_nontrivial hGP hClockwise hMesh hN hMeet) ?_
    C.source_near C.target_far ?_
  · intro i j ha hd
    rcases C.crossing i j ha hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [Set.inter_comm, hContact]
    · rw [hContact]
  · rw [Set.inter_comm, hContact]

def RawTriangles.internalFunnelFace (T : RawTriangles n faces)
    (S : PolygonSides P R) (B : S.CyclicBoundary) (hLeft : S.LeftNeighborhood)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hCompact : IsCompact R) (hExterior : IsPreconnected Rᶜ)
    (hClockwise : ∀ i, T.faceTurn P i < 0) (hMesh : T.Conforming P)
    (hCover : (⋃ i, T.faceRegion P i) = R)
    (hConnected : ∀ i j, Relation.ReflTransGen T.dualAdjacent i j)
    {e f : Entry faces} (hNe : e.face ≠ f.face) (hShared : T.sharedEdge e f)
    (C : DirectedDualCut T.dualAdjacent f.face e.face) {root : Fin n} {initial : Fin faces}
    (hRootSide : C.side initial = false) (hRoot : P.pt root ∈ T.faceRegion P initial) :
    FunnelFace P R root (T.occurrence e).first (T.occurrence e).second (T.opposite e) := by
  let p := P.pt (T.occurrence e).first
  let q := P.pt (T.occurrence e).second
  let split := T.portalSplit S B hLeft hGP hClockwise hMesh hCover hNe hShared C
  refine ⟨S, hLeft, hGP, hX, hCompact, hExterior, S.farLeft_of_compact hCompact, split,
    Set.mem_iUnion.mpr ⟨⟨initial, hRootSide⟩, hRoot⟩, ?_, ?_,
    (T.occurrence_turn P e).trans_lt (hClockwise e.face)⟩
  · let nearPatch := interior (T.faceRegion P f.face)
    have hNear : nearPatch ⊆ split.near \ segment ℝ p q := by
      intro z hz
      exact ⟨Set.mem_iUnion.mpr ⟨⟨f.face, C.source_near⟩, interior_subset hz⟩,
        fun hOn => Set.disjoint_left.mp (T.face_interior_off_shared S hClockwise hMesh hCover hNe hShared _) hz hOn⟩
    have hApproach : segment ℝ p q ⊆ closure nearPatch := by
      change segment ℝ p q ⊆ closure (interior (T.faceRegion P f.face))
      rw [T.face_interior_closure hClockwise]
      intro z hz
      have hBoth : z ∈ T.faceRegion P e.face ∩ T.faceRegion P f.face := by
        rwa [T.shared_edge_intersection hClockwise hMesh hNe hShared]
      exact hBoth.2
    exact split.far_without_portal_preconnected (fun (i : {i // C.side i = true}) => T.faceRegion P i.val)
      (fun i j => T.dualAdjacent i.val j.val) rfl (fun i => T.face_convex P i.val)
      (fun i => T.face_interior_nonempty hClockwise i.val)
      (T.contact_other_than_portal hGP hClockwise hMesh hNe hShared C)
      (C.far_connected hConnected) hNear hApproach
  · rw [T.occurrence_region P e]
    exact fun _ hz => Set.mem_iUnion.mpr ⟨⟨e.face, C.target_far⟩, hz⟩

end
end ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal
