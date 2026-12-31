import ConvexLean.PolygonNormalizedCutLists
import ConvexLean.PolygonDiagonalSplit

/-! The normalized boundary arcs of a strict diagonal give its two
certified subregions. -/

namespace ConvexLean.PolygonVisibility.PolygonWinding

open ParentJournal (BoundaryOrder advance)
open scoped Topology

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

private theorem boundary_sides_of_next {S : PolygonSides P R} (B : S.CyclicBoundary)
    (C : BoundaryOrder n) (hNext : ∀ v, C.next v = B.next v) (a : Fin n) (hn : 3 ≤ n) :
    (VertexCycle.parent C a hn).trace.edges = S.sides := by
  ext e
  rw [VertexCycle.parent_edge]
  constructor
  · intro he
    rw [hNext] at he
    exact he.symm ▸ B.outgoing e.1
  · intro he
    rcases B.incident e.1 e he (Or.inl rfl) with h | h
    · exact (S.distinctEndpoints _ (B.incoming e.1) (congrArg Prod.fst h).symm).elim
    · rw [hNext]
      exact h

private theorem cut_rank_bounds {S : PolygonSides P R} (B : S.CyclicBoundary)
    (C : BoundaryOrder n) (hNext : ∀ v, C.next v = B.next v) {a b : Fin n} (hNe : a ≠ b)
    (hF : (a,b) ∉ S.sides) (hB : (b,a) ∉ S.sides) :
    2 ≤ ((C.fromRoot a).symm b).val ∧ 2 ≤ n-((C.fromRoot a).symm b).val := by
  let i := (C.fromRoot a).symm b
  let zero := arcRank a 0 0
  have hZero : zero.val = 0 := by simp [zero,arcRank]
  have hStart : C.fromRoot a zero = a := C.startsAt a zero hZero
  have hEnd : C.fromRoot a i = b := (C.fromRoot a).apply_symm_apply b
  have hPos : i.val ≠ 0 := fun h => hNe (hStart.symm.trans (congrArg (C.fromRoot a) (Fin.ext (hZero.trans h.symm)) |>.trans hEnd))
  have hNotOne : i.val ≠ 1 := by
    intro h
    have hAdvance : advance zero = i := by
      apply Fin.ext
      change (zero.val+1)%n = i.val
      rw [hZero,Nat.zero_add,Nat.mod_eq_of_lt (h ▸ i.isLt),h]
    have h := C.advances a zero
    rw [hStart,hAdvance,hEnd,hNext] at h
    exact hF (h ▸ B.outgoing a)
  have hNotLast : i.val+1 ≠ n := by
    intro h
    have hAdvance : advance i = zero := by
      apply Fin.ext
      change (i.val+1)%n = zero.val
      rw [h,Nat.mod_self,hZero]
    have h := C.advances a i
    rw [hEnd,hAdvance,hStart,hNext] at h
    exact hB (h ▸ B.outgoing b)
  have hLt := i.isLt
  change 2 ≤ i.val ∧ 2 ≤ n-i.val
  omega

private def cycleRun (C : BoundaryOrder n) (a : Fin n) (lo hi : ℕ) : Finset (Fin n × Fin n) :=
  ((Finset.univ : Finset (Fin n)).filter fun i => lo ≤ i.val ∧ i.val < hi).image
    fun i => (C.fromRoot a i,C.next (C.fromRoot a i))

private theorem mem_cycleRun (C : BoundaryOrder n) (a : Fin n) (lo hi : ℕ) {e : Fin n × Fin n} :
    e ∈ cycleRun C a lo hi ↔ ∃ i : Fin n, lo ≤ i.val ∧ i.val < hi ∧
      e = (C.fromRoot a i,C.next (C.fromRoot a i)) := by
  simp only [cycleRun,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,⟨hLo,hHi⟩,he⟩
    exact ⟨i,hLo,hHi,he.symm⟩
  · rintro ⟨i,hLo,hHi,he⟩
    exact ⟨i,⟨hLo,hHi⟩,he.symm⟩

theorem normalized_diagonal_regions_with_split {S : PolygonSides P R} (B : S.CyclicBoundary)
    (C : BoundaryOrder n) (hNext : ∀ v, C.next v = B.next v)
    (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R) (hExterior : IsPreconnected Rᶜ)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    {a b : Fin n} (hNe : a ≠ b) (hF : (a,b) ∉ S.sides) (hB : (b,a) ∉ S.sides)
    (hStrict : openSegment ℝ (P.pt a) (P.pt b) ⊆ interior R) :
    ∃ (hn : 3 ≤ n) (A D : VertexCycle n),
      (A.labels,D.labels) =
        (splitBoundaryList (VertexCycle.parent C a hn).labels 0 ((C.fromRoot a).symm b).val).out ∧
      A.labels.length = ((C.fromRoot a).symm b).val+1 ∧
      D.labels.length = n-((C.fromRoot a).symm b).val+1 ∧
      A.labels.length < n ∧ D.labels.length < n ∧ DiagonalRegions P R A.trace D.trace a b ∧
      (VertexCycle.parent C a hn).trace.edges = S.sides ∧
      Nonempty ((VertexCycle.parent C a hn).trace.Split A.trace D.trace a b) := by
  let i := (C.fromRoot a).symm b
  have hi := i.isLt
  obtain ⟨hNear,hFar⟩ := cut_rank_bounds B C hNext hNe hF hB
  change 2 ≤ i.val at hNear
  change 2 ≤ n-i.val at hFar
  have hn : 3 ≤ n := by omega
  let K := VertexCycle.parent C a hn
  let A := VertexCycle.arc C a 0 i.val (by omega) hi hNear
  let D := VertexCycle.arc C a i.val (n-i.val) (by omega) (by omega) hFar
  have hLenA : A.labels.length = i.val+1 := by simp [A,VertexCycle.arc]
  have hLenD : D.labels.length = n-i.val+1 := by simp [D,VertexCycle.arc]
  have hLists := VertexCycle.arc_pair_eq_split C a i.val hn hi hNear hFar
  refine ⟨hn,A,D,hLists,hLenA,hLenD,by omega,by omega,?_⟩
  have hParent : K.trace.edges = S.sides := boundary_sides_of_next B C hNext a hn
  have hZero : C.fromRoot a (arcRank a 0 0) = a := C.startsAt a _ (by simp [arcRank])
  have hCutFront : C.fromRoot a (arcRank a 0 i.val) = b := by
    have hRank : arcRank a 0 i.val = i := Fin.ext (by simp [arcRank,Nat.mod_eq_of_lt hi])
    rw [hRank]
    exact (C.fromRoot a).apply_symm_apply b
  have hCutBack : C.fromRoot a (arcRank a i.val 0) = b := by
    rwa [show arcRank a i.val 0 = arcRank a 0 i.val by apply Fin.ext; simp [arcRank]]
  have hBack : C.fromRoot a (arcRank a i.val (n-i.val)) = a := C.startsAt a _ (by
    change (i.val+(n-i.val))%n = 0
    rw [Nat.add_sub_of_le (Nat.le_of_lt hi),Nat.mod_self])
  let first := cycleRun C a 0 i.val
  let second := cycleRun C a i.val n
  have hDisjoint : Disjoint first second := by
    apply Finset.disjoint_left.mpr
    intro e h₁ h₂
    obtain ⟨j,_,hJ,hEdge⟩ := (mem_cycleRun C a 0 i.val).mp h₁
    obtain ⟨k,hK,_,hEdge'⟩ := (mem_cycleRun C a i.val n).mp h₂
    have hEq := (C.fromRoot a).injective (congrArg Prod.fst (hEdge.symm.trans hEdge'))
    rw [hEq] at hJ
    exact (not_lt_of_ge hK) hJ
  have hOriginal : K.trace.edges = first ∪ second := by
    ext e
    rw [VertexCycle.parent_edge,Finset.mem_union,mem_cycleRun,mem_cycleRun]
    constructor
    · intro he
      let j := (C.fromRoot a).symm e.1
      have hRead : C.fromRoot a j = e.1 := (C.fromRoot a).apply_symm_apply _
      have hEdge : e = (C.fromRoot a j,C.next (C.fromRoot a j)) := by rwa [hRead]
      by_cases h : j.val < i.val
      · exact Or.inl ⟨j,Nat.zero_le _,h,hEdge⟩
      · exact Or.inr ⟨j,Nat.le_of_not_gt h,j.isLt,hEdge⟩
    · rintro (⟨j,_,_,rfl⟩ | ⟨j,_,_,rfl⟩) <;> rfl
  have hA : A.trace.edges = insert (b,a) first := by
    ext e
    change e ∈ (VertexCycle.arc C a 0 i.val _ _ _).trace.edges ↔ _
    rw [VertexCycle.arc_edge,hZero,hCutFront,Finset.mem_insert,mem_cycleRun,Nat.zero_add]
  have hD : D.trace.edges = insert (a,b) second := by
    ext e
    change e ∈ (VertexCycle.arc C a i.val (n-i.val) _ _ _).trace.edges ↔ _
    rw [VertexCycle.arc_edge,hBack,hCutBack,Finset.mem_insert,mem_cycleRun,Nat.add_sub_of_le (Nat.le_of_lt hi)]
  let cut : K.trace.Split A.trace D.trace a b :=
    ⟨first,second,hDisjoint,hOriginal,hA,hD,hParent.symm ▸ hF,hParent.symm ▸ hB⟩
  have hFirst : cut.first.Nonempty := by
    change first.Nonempty
    let j := arcRank a 0 0
    have hj : j.val = 0 := by simp [j,arcRank]
    exact ⟨_,(mem_cycleRun C a 0 i.val).mpr ⟨j,Nat.zero_le _,by rw [hj]; omega,rfl⟩⟩
  have hSecond : cut.second.Nonempty := by
    change second.Nonempty
    exact ⟨_,(mem_cycleRun C a i.val n).mpr ⟨i,le_rfl,hi,rfl⟩⟩
  exact ⟨cut.diagonal_regions S hLeft hParent hCompact hExterior hGP hX hNe hStrict
    K.simple A.simple D.simple K.length A.length D.length rfl rfl rfl hFirst hSecond,hParent,⟨cut⟩⟩

theorem normalized_diagonal_regions_verified {S : PolygonSides P R} (B : S.CyclicBoundary)
    (C : BoundaryOrder n) (hNext : ∀ v, C.next v = B.next v)
    (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R) (hExterior : IsPreconnected Rᶜ)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    {a b : Fin n} (hNe : a ≠ b) (hF : (a,b) ∉ S.sides) (hB : (b,a) ∉ S.sides)
    (hStrict : openSegment ℝ (P.pt a) (P.pt b) ⊆ interior R) :
    ∃ (hn : 3 ≤ n) (A D : VertexCycle n),
      (A.labels,D.labels) =
        (splitBoundaryList (VertexCycle.parent C a hn).labels 0 ((C.fromRoot a).symm b).val).out ∧
      A.labels.length = ((C.fromRoot a).symm b).val+1 ∧
      D.labels.length = n-((C.fromRoot a).symm b).val+1 ∧
      A.labels.length < n ∧ D.labels.length < n ∧ DiagonalRegions P R A.trace D.trace a b := by
  obtain ⟨hn,A,D,hLabels,hLenA,hLenD,hSmallA,hSmallD,hRegions,_,_⟩ :=
    normalized_diagonal_regions_with_split B C hNext hLeft hCompact hExterior hGP hX hNe hF hB hStrict
  exact ⟨hn,A,D,hLabels,hLenA,hLenD,hSmallA,hSmallD,hRegions⟩

theorem normalized_diagonal_regions {S : PolygonSides P R} (B : S.CyclicBoundary)
    (C : BoundaryOrder n) (hNext : ∀ v, C.next v = B.next v)
    (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R) (hExterior : IsPreconnected Rᶜ)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    {a b : Fin n} (hNe : a ≠ b) (hF : (a,b) ∉ S.sides) (hB : (b,a) ∉ S.sides)
    (hStrict : openSegment ℝ (P.pt a) (P.pt b) ⊆ interior R) :
    ∃ A D : VertexCycle n,
      A.labels.length = ((C.fromRoot a).symm b).val+1 ∧
      D.labels.length = n-((C.fromRoot a).symm b).val+1 ∧
      A.labels.length < n ∧ D.labels.length < n ∧ DiagonalRegions P R A.trace D.trace a b := by
  obtain ⟨_,A,D,_,hRest⟩ :=
    normalized_diagonal_regions_verified B C hNext hLeft hCompact hExterior hGP hX hNe hF hB hStrict
  exact ⟨A,D,hRest⟩

end

end ConvexLean.PolygonVisibility.PolygonWinding
