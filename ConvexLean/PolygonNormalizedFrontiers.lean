import ConvexLean.PolygonNormalizedCut

/-! The only new boundary of a normalized polygon cut is the cut segment. -/

namespace ConvexLean.PolygonVisibility.PolygonWinding

open ParentJournal (BoundaryOrder)
open scoped Topology

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

private theorem VertexCycle.trace_eq_of_labels_eq {A B : VertexCycle n} (h : A.labels = B.labels) :
    A.trace = B.trace := by
  cases A with
  | mk l hn hlen =>
    cases B with
    | mk r hm hlen' =>
      change l = r at h
      subst r
      rfl

theorem normalized_diagonal_regions_frontier {S : PolygonSides P R} (B : S.CyclicBoundary)
    (C : BoundaryOrder n) (hNext : ∀ v, C.next v = B.next v)
    (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R) (hExterior : IsPreconnected Rᶜ)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    {a b : Fin n} (hNe : a ≠ b) (hF : (a,b) ∉ S.sides) (hB : (b,a) ∉ S.sides)
    (hStrict : openSegment ℝ (P.pt a) (P.pt b) ⊆ interior R) :
    ∃ A D : VertexCycle n,
      DiagonalRegions P R A.trace D.trace a b ∧
      frontier (A.trace.filled P) ∪ frontier (D.trace.filled P) =
        frontier R ∪ segment ℝ (P.pt a) (P.pt b) := by
  obtain ⟨hn,A,D,hPair,hLenA,hLenD,_,_,hRegions⟩ :=
    normalized_diagonal_regions_verified B C hNext hLeft hCompact hExterior hGP hX hNe hF hB hStrict
  let i := (C.fromRoot a).symm b
  have hi := i.isLt
  have hMiddle : 2 ≤ i.val := by have := A.length; change A.labels.length = i.val+1 at hLenA; omega
  have hWrap : 2 ≤ n-i.val := by have := D.length; change D.labels.length = n-i.val+1 at hLenD; omega
  let V := VertexCycle.arc C a 0 i.val (by omega) hi hMiddle
  let W := VertexCycle.arc C a i.val (n-i.val) (by omega) (by omega) hWrap
  have hLists : (A.labels,D.labels) = (V.labels,W.labels) :=
    hPair.trans (VertexCycle.arc_pair_eq_split C a i.val hn hi hMiddle hWrap).symm
  have hAT := VertexCycle.trace_eq_of_labels_eq (congrArg Prod.fst hLists)
  have hDT := VertexCycle.trace_eq_of_labels_eq (congrArg Prod.snd hLists)
  have hZero : C.fromRoot a (arcRank a 0 0) = a := C.startsAt a _ (by simp [arcRank])
  have hAEnd : C.fromRoot a (arcRank a 0 i.val) = b := by
    have hRank : arcRank a 0 i.val = i := Fin.ext (by simp [arcRank,Nat.mod_eq_of_lt hi])
    rw [hRank]
    exact (C.fromRoot a).apply_symm_apply b
  have hDStart : C.fromRoot a (arcRank a i.val 0) = b := by
    rwa [show arcRank a i.val 0 = arcRank a 0 i.val by apply Fin.ext; simp [arcRank]]
  have hDEnd : C.fromRoot a (arcRank a i.val (n-i.val)) = a := C.startsAt a _ (by
    change (i.val+(n-i.val))%n = 0
    rw [Nat.add_sub_of_le (Nat.le_of_lt hi),Nat.mod_self])
  have hAEdges (e : Fin n × Fin n) :
      e ∈ A.trace.edges ↔ e = (b,a) ∨
        ∃ j : Fin n, j.val < i.val ∧ e = (C.fromRoot a j,C.next (C.fromRoot a j)) := by
    rw [hAT]
    change e ∈ (VertexCycle.arc C a 0 i.val _ _ _).trace.edges ↔ _
    rw [VertexCycle.arc_edge,hAEnd,hZero]
    simp
  have hDEdges (e : Fin n × Fin n) :
      e ∈ D.trace.edges ↔ e = (a,b) ∨
        ∃ j : Fin n, i.val ≤ j.val ∧ e = (C.fromRoot a j,C.next (C.fromRoot a j)) := by
    rw [hDT]
    change e ∈ (VertexCycle.arc C a i.val (n-i.val) _ _ _).trace.edges ↔ _
    rw [VertexCycle.arc_edge,hDEnd,hDStart,Nat.add_sub_of_le (Nat.le_of_lt hi)]
    simp [Fin.isLt]
  refine ⟨A,D,hRegions,?_⟩
  rw [hRegions.first_frontier,hRegions.second_frontier]
  ext z
  constructor
  · rintro (⟨e,he,hSeg⟩ | ⟨e,he,hSeg⟩)
    · rcases (hAEdges e).mp he with rfl | ⟨j,_,rfl⟩
      · exact Or.inr (segment_symm ℝ (P.pt b) (P.pt a) ▸ hSeg)
      · rw [hNext] at hSeg
        exact Or.inl (S.onFrontier _ (B.outgoing (C.fromRoot a j)) hSeg)
    · rcases (hDEdges e).mp he with rfl | ⟨j,_,rfl⟩
      · exact Or.inr hSeg
      · rw [hNext] at hSeg
        exact Or.inl (S.onFrontier _ (B.outgoing (C.fromRoot a j)) hSeg)
  · rintro (hz | hz)
    · obtain ⟨e,he,hSeg⟩ := S.cover z hz
      let j := (C.fromRoot a).symm e.1
      have hRead : C.fromRoot a j = e.1 := (C.fromRoot a).apply_symm_apply _
      have hEdge : e = (C.fromRoot a j,C.next (C.fromRoot a j)) := by
        rw [hRead,hNext]
        rcases B.incident e.1 e he (Or.inl rfl) with h | h
        · exact (S.distinctEndpoints _ (B.incoming e.1) (congrArg Prod.fst h).symm).elim
        · exact h
      by_cases h : j.val < i.val
      · exact Or.inl ⟨e,(hAEdges e).mpr (Or.inr ⟨j,h,hEdge⟩),hSeg⟩
      · exact Or.inr ⟨e,(hDEdges e).mpr (Or.inr ⟨j,Nat.le_of_not_gt h,hEdge⟩),hSeg⟩
    · exact Or.inr ⟨(a,b),(hDEdges (a,b)).mpr (Or.inl rfl),hz⟩

end

end ConvexLean.PolygonVisibility.PolygonWinding
