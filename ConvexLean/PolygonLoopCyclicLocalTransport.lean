import ConvexLean.PolygonMonotoneEvents

/-! Transport a compact polygon model and its vertex event kinds along an
orientation-preserving change of boundary labels. -/

namespace ConvexLean.PolygonVisibility

open scoped Topology
noncomputable section

variable {k n : ℕ} {P : Input n} {Q : Input k} {R : Set Point}

private def PolygonSides.alongEquiv (S : PolygonSides P R) (labels : Fin k ≃ Fin n)
    (coords : ∀ i, Q.pt i = P.pt (labels i)) : PolygonSides Q R where
  sides := Finset.univ.filter fun e => (labels e.1,labels e.2) ∈ S.sides
  closed := S.closed
  vertices i := (coords i).symm ▸ S.vertices (labels i)
  distinctEndpoints e he h := (S.distinctEndpoints _ (Finset.mem_filter.mp he).2) (congrArg labels h)
  onFrontier e he := by
    simp only [coords]
    exact S.onFrontier _ (Finset.mem_filter.mp he).2
  cover x hx := by
    obtain ⟨e,he,hx⟩ := S.cover x hx
    refine ⟨(labels.symm e.1,labels.symm e.2),?_,?_⟩
    · simp [he]
    · simpa only [coords,Equiv.apply_symm_apply] using hx
  uniqueSide e he f hf x hN hE hF := by
    have hN' (i : Fin n) : x ≠ P.pt i := by simpa only [coords,Equiv.apply_symm_apply] using hN (labels.symm i)
    simp only [coords] at hE hF
    have h := S.uniqueSide _ (Finset.mem_filter.mp he).2 _ (Finset.mem_filter.mp hf).2 _ hN' hE hF
    exact Prod.ext (labels.injective (congrArg Prod.fst h)) (labels.injective (congrArg Prod.snd h))

private theorem equiv_predecessor (B : Equiv.Perm (Fin n)) (labels : Fin k ≃ Fin n)
    (hNext : ∀ i, labels (finRotate k i) = B (labels i)) (i : Fin k) :
    labels ((finRotate k).symm i) = B.symm (labels i) := by
  apply B.injective
  rw [B.apply_symm_apply,← hNext,(finRotate k).apply_symm_apply]

def LoopRegion.alongCyclicEquiv (M : LoopRegion P R) (labels : Fin k ≃ Fin n)
    (coords : ∀ i, Q.pt i = P.pt (labels i))
    (hNext : ∀ i, labels (finRotate k i) = M.boundary.next (labels i)) : LoopRegion Q R := by
  let T := M.sides.alongEquiv labels coords
  have hMem (e : Fin k × Fin k) : e ∈ T.sides ↔ (labels e.1,labels e.2) ∈ M.sides.sides := by
    simp [T,PolygonSides.alongEquiv]
  have hPrev := equiv_predecessor M.boundary.next labels hNext
  refine ⟨T,⟨finRotate k,?_,?_,?_,?_⟩,?_,?_,M.compact,M.exterior⟩
  · intro v
    apply (hMem _).mpr
    simpa only [hPrev] using M.boundary.incoming (labels v)
  · intro v
    apply (hMem _).mpr
    simpa only [hNext] using M.boundary.outgoing (labels v)
  · intro v h
    exact M.boundary.distinctNeighbors (labels v) ((hPrev v).symm.trans ((congrArg labels h).trans (hNext v)))
  · intro v e he hTouch
    have hTouch' := hTouch.imp (congrArg labels) (congrArg labels)
    rcases M.boundary.incident (labels v) (labels e.1,labels e.2) ((hMem e).mp he) hTouch' with h | h
    · exact Or.inl (Prod.ext (labels.injective ((congrArg Prod.fst h).trans (hPrev v).symm))
        (labels.injective (congrArg Prod.snd h)))
    · exact Or.inr (Prod.ext (labels.injective (congrArg Prod.fst h))
        (labels.injective ((congrArg Prod.snd h).trans (hNext v).symm)))
  · funext i
    exact Fin.ext (PolygonWinding.rotate_val i)
  · intro e he x hx
    simp only [coords] at hx
    obtain ⟨r,hr,hGerm⟩ := M.left _ ((hMem e).mp he) x hx
    exact ⟨r,hr,fun z hz => by simpa only [coords] using hGerm z hz⟩

theorem LoopRegion.eventKind_alongCyclicEquiv (M : LoopRegion P R) (labels : Fin k ≃ Fin n)
    (coords : ∀ i, Q.pt i = P.pt (labels i))
    (hNext : ∀ i, labels (finRotate k i) = M.boundary.next (labels i)) (i : Fin k) :
    monotoneVertexKind Q (M.alongCyclicEquiv labels coords hNext).boundary.next i =
      monotoneVertexKind P M.boundary.next (labels i) := by
  change monotoneVertexKind Q (finRotate k) i = _
  simp only [monotoneVertexKind,coords,hNext,equiv_predecessor M.boundary.next labels hNext]

end

end ConvexLean.PolygonVisibility
