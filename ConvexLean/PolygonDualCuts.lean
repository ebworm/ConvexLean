import ConvexLean.PolygonMeshDualConnected
import ConvexLean.PolygonTriangulationDualBridge

/-! Connected components of a graph separated by a single edge. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal

noncomputable section

structure DirectedDualCut {ι : Type*} (adjacent : ι → ι → Prop) (source target : ι) where
  side : ι → Bool
  source_near : side source = false
  target_far : side target = true
  crossing : ∀ i j, adjacent i j → side i ≠ side j →
    (i = source ∧ j = target) ∨ (i = target ∧ j = source)

namespace DirectedDualCut

variable {ι : Type*} {adjacent : ι → ι → Prop} {s t : ι}

def reverse (C : DirectedDualCut adjacent s t) : DirectedDualCut adjacent t s where
  side i := !(C.side i)
  source_near := by simp only [C.target_far, Bool.not_true]
  target_far := by simp only [C.source_near, Bool.not_false]
  crossing i j ha hd := (C.crossing i j ha (fun he => hd (congrArg Bool.not he))).symm

theorem far_connected (C : DirectedDualCut adjacent s t)
    (hConnected : ∀ i j, Relation.ReflTransGen adjacent i j)
    (i j : {i // C.side i = true}) :
    Relation.ReflTransGen (fun (u v : {i // C.side i = true}) => adjacent u.val v.val) i j := by
  let clip (u : ι) : {i // C.side i = true} :=
    if h : C.side u = true then ⟨u, h⟩ else ⟨t, C.target_far⟩
  have hStep {u v : ι} (ha : adjacent u v) :
      Relation.ReflTransGen (fun (u v : {i // C.side i = true}) => adjacent u.val v.val) (clip u) (clip v) := by
    by_cases hu : C.side u = true <;> by_cases hv : C.side v = true
    · have hLink : adjacent (clip u).val (clip v).val := by
        simpa only [clip, dite_eq_left hu, dite_eq_left hv] using ha
      exact .single hLink
    · rcases C.crossing u v ha (fun he => hv (he ▸ hu)) with ⟨he,_⟩ | ⟨he,_⟩
      · exact (Bool.false_ne_true (C.source_near.symm.trans ((congrArg C.side he).symm.trans hu))).elim
      · simp only [clip, dite_eq_right hv, he, dite_eq_left C.target_far]
        exact .refl
    · rcases C.crossing u v ha (fun he => hu (he.symm ▸ hv)) with ⟨_,he⟩ | ⟨_,he⟩
      · simp only [clip, dite_eq_right hu, he, dite_eq_left C.target_far]
        exact .refl
      · exact (Bool.false_ne_true (C.source_near.symm.trans ((congrArg C.side he).symm.trans hv))).elim
    · simp only [clip, dite_eq_right hu, dite_eq_right hv]
      exact .refl
  have hWalk {u v : ι} (hPath : Relation.ReflTransGen adjacent u v) :
      Relation.ReflTransGen (fun (u v : {i // C.side i = true}) => adjacent u.val v.val) (clip u) (clip v) := by
    induction hPath with
    | refl => exact .refl
    | tail _ ha ih => exact ih.trans (hStep ha)
  simpa only [clip, dite_eq_left i.property, dite_eq_left j.property] using hWalk (hConnected i.val j.val)

theorem far_avoids_other_branch (C : DirectedDualCut adjacent s t)
    (hConnected : ∀ i j, Relation.ReflTransGen adjacent i j)
    {v w : ι} (D : DirectedDualCut adjacent s v) (hNe : t ≠ v)
    (hST : adjacent s t) (hW : C.side w = true) : D.side w = false := by
  have hDT : D.side t = false := by
    cases ht : D.side t
    · rfl
    · rcases D.crossing s t hST (by rw [D.source_near, ht]; decide) with ⟨_,he⟩ | ⟨_,he⟩
      · exact (hNe he).elim
      · exact (Bool.false_ne_true (C.source_near.symm.trans ((congrArg C.side he).symm.trans C.target_far))).elim
  have hPreserve {a b : {i // C.side i = true}} (ha : adjacent a.val b.val) : D.side a.val = D.side b.val := by
    by_contra hn
    rcases D.crossing _ _ ha hn with ⟨he,_⟩ | ⟨_,he⟩
    · exact Bool.false_ne_true (C.source_near.symm.trans ((congrArg C.side he).symm.trans a.property))
    · exact Bool.false_ne_true (C.source_near.symm.trans ((congrArg C.side he).symm.trans b.property))
  have hWalk {a b : {i // C.side i = true}}
      (h : Relation.ReflTransGen (fun (u v : {i // C.side i = true}) => adjacent u.val v.val) a b) :
      D.side a.val = D.side b.val := by
    induction h with
    | refl => rfl
    | tail _ ha ih => exact ih.trans (hPreserve ha)
  exact (hWalk (C.far_connected hConnected ⟨t, C.target_far⟩ ⟨w, hW⟩)).symm.trans hDT

theorem reaches_through_neighbor {v : ι} (h : Relation.ReflTransGen adjacent s v) (hne : v ≠ s) :
    ∃ u, adjacent s u ∧ u ≠ s ∧
      Relation.ReflTransGen (fun a b => adjacent a b ∧ a ≠ s ∧ b ≠ s) u v := by
  induction h with
  | refl => exact (hne rfl).elim
  | @tail a b _ hLink ih =>
    by_cases he : a = s
    · exact ⟨b, he ▸ hLink, hne, .refl⟩
    · obtain ⟨u, hAdj, hu, hPath⟩ := ih he
      exact ⟨u, hAdj, hu, hPath.tail ⟨hLink, he, hne⟩⟩

theorem far_along_walk (C : DirectedDualCut adjacent s t) {u v : ι}
    (h : Relation.ReflTransGen (fun a b => adjacent a b ∧ a ≠ s ∧ b ≠ s) u v)
    (hu : C.side u = true) : C.side v = true := by
  induction h with
  | refl => exact hu
  | tail _ ha ih =>
    by_contra hv
    rcases C.crossing _ _ ha.1 (fun he => hv (he ▸ ih)) with ⟨he,_⟩ | ⟨_,he⟩
    · exact ha.2.1 he
    · exact ha.2.2 he

theorem side_eq (C D : DirectedDualCut adjacent s t)
    (hConnected : ∀ i j, Relation.ReflTransGen adjacent i j) (v : ι) : C.side v = D.side v := by
  have hFarEq (C D : DirectedDualCut adjacent s t) (hv : C.side v = true) : D.side v = true := by
    have hStay {i j : {i // C.side i = true}} (h : adjacent i.val j.val) : D.side i.val = D.side j.val := by
      by_contra hNe
      rcases D.crossing _ _ h hNe with ⟨hi,_⟩ | ⟨_,hj⟩
      · exact Bool.false_ne_true (C.source_near.symm.trans ((congrArg C.side hi).symm.trans i.property))
      · exact Bool.false_ne_true (C.source_near.symm.trans ((congrArg C.side hj).symm.trans j.property))
    have hRead {i j : {i // C.side i = true}}
        (h : Relation.ReflTransGen (fun (a b : {k // C.side k = true}) => adjacent a.val b.val) i j) :
        D.side i.val = D.side j.val := by
      induction h with
      | refl => rfl
      | tail _ hEdge ih => exact ih.trans (hStay hEdge)
    exact (hRead (C.far_connected hConnected ⟨t, C.target_far⟩ ⟨v, hv⟩)).symm.trans D.target_far
  cases hC : C.side v <;> cases hD : D.side v
  · rfl
  · exact (Bool.false_ne_true (hC.symm.trans (hFarEq D C hD))).elim
  · exact (Bool.false_ne_true (hD.symm.trans (hFarEq C D hC))).elim
  · rfl

theorem far_neighbors_cover (hConnected : ∀ i j, Relation.ReflTransGen adjacent i j)
    (cuts : ∀ u, adjacent s u → DirectedDualCut adjacent s u) {v : ι} (hNe : v ≠ s) :
    ∃ u, ∃ hu : adjacent s u, (cuts u hu).side v = true := by
  obtain ⟨u, hu, _, hPath⟩ := reaches_through_neighbor (hConnected s v) hNe
  exact ⟨u, hu, (cuts u hu).far_along_walk hPath (cuts u hu).target_far⟩

end DirectedDualCut

theorem RawTriangles.directed_dual_cut_exists {n faces : ℕ} (T : RawTriangles n faces)
    {P : Input n} {R : Set Point} {S : PolygonSides P R} (B : S.CyclicBoundary)
    (C : BoundaryOrder n) (hNext : ∀ v, C.next v = B.next v) (hLeft : S.LeftNeighborhood)
    (hCompact : IsCompact R) (hExterior : IsPreconnected Rᶜ)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hClockwise : ∀ i, T.faceTurn P i < 0) (hMesh : T.Conforming P)
    (hCover : (⋃ i, T.faceRegion P i) = R) {e f : Entry faces}
    (hNe : e.face ≠ f.face) (hShared : T.sharedEdge e f) :
    Nonempty (DirectedDualCut T.dualAdjacent e.face f.face) := by
  obtain ⟨side, hDiff, hUnique⟩ := T.shared_edge_crossing_unique B C hNext hLeft hCompact
    hExterior hGP hX hClockwise hMesh hCover hNe hShared
  have hCross (i j : Fin faces) (hAdj : T.dualAdjacent i j) (hd : side i ≠ side j) :
      (i = e.face ∧ j = f.face) ∨ (i = f.face ∧ j = e.face) := by
    obtain ⟨hij, k, l, hkl⟩ := hAdj
    rcases hUnique hij hkl hd with ⟨hk, hl⟩ | ⟨hk, hl⟩
    · exact Or.inl ⟨congrArg Entry.face hk, congrArg Entry.face hl⟩
    · exact Or.inr ⟨congrArg Entry.face hk, congrArg Entry.face hl⟩
  cases he : side e.face <;> cases hf : side f.face
  · exact (hDiff (he.trans hf.symm)).elim
  · exact ⟨⟨side, he, hf, hCross⟩⟩
  · exact ⟨(show DirectedDualCut T.dualAdjacent f.face e.face from
        ⟨side, hf, he, fun i j a d => (hCross i j a d).symm⟩).reverse⟩
  · exact (hDiff (he.trans hf.symm)).elim

end
end ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal
