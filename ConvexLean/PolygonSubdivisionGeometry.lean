import ConvexLean.PolygonSubdivisionFaceCut

/-! Successive strict, noncrossing diagonals give a simple polygon subdivision. -/
namespace ConvexLean.PolygonVisibility.PolygonSubdivision

open scoped Topology

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

/-- The closed cells cover the region. Each directed side belongs to exactly one cell. -/
structure Certificate (S : PolygonSides P R) (cuts : List (DirectedEdge n)) (faces : List (Face P)) : Prop where
  cover : (⋃ f ∈ faces, Face.region f) = R
  interiors : faces.Pairwise fun f g => Disjoint (interior f.region) (interior g.region)
  edge_cover : ∀ d, (∃ f ∈ faces, d ∈ Face.edges f) ↔ d ∈ S.sides ∨ ∃ e ∈ cuts, d = e ∨ d = e.swap
  edges : faces.Pairwise fun f g => Disjoint f.edges g.edges
  count : faces.length = cuts.length + 1

namespace Certificate

variable {S : PolygonSides P R} {cuts : List (DirectedEdge n)} {faces : List (Face P)}

theorem face_subset (cert : Certificate S cuts faces) {f : Face P} (hf : f ∈ faces) : f.region ⊆ R :=
  fun _ hz => cert.cover ▸ Set.mem_iUnion₂.mpr ⟨f,hf,hz⟩

theorem face_frontier (cert : Certificate S cuts faces) {f : Face P} (hf : f ∈ faces) :
    frontier f.region ⊆ frontier R ∪ ⋃ d ∈ cuts, closedEdge P d := by
  intro z hz
  obtain ⟨d,hd,hzSeg⟩ := f.mem_frontier.mp hz
  rcases (cert.edge_cover d).mp ⟨f,hf,hd⟩ with h | ⟨e,he,hEq | hEq⟩
  · exact Or.inl (S.onFrontier d h hzSeg)
  · exact Or.inr (Set.mem_iUnion₂.mpr ⟨e,he,hEq ▸ hzSeg⟩)
  · have hSwap : closedEdge P e.swap = closedEdge P e := segment_symm ℝ _ _
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨e,he,hSwap ▸ (hEq ▸ hzSeg)⟩)

private theorem fresh_directions (cert : Certificate S cuts faces) (hGP : Projection.GeneralPosition P)
    {e : DirectedEdge n} (hNe : e.1 ≠ e.2) (hStrict : openEdge P e ⊆ interior R)
    (hNoCross : ∀ d ∈ cuts, Disjoint (openEdge P e) (openEdge P d))
    {f : Face P} (hf : f ∈ faces) : e ∉ f.edges ∧ e.swap ∉ f.edges := by
  let z := (1/2 : ℝ) • P.pt e.1 + (1/2 : ℝ) • P.pt e.2
  have hz : z ∈ openEdge P e := ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
  have hzSeg : z ∈ closedEdge P e := openSegment_subset_segment ℝ _ _ hz
  have hNoFrontier : z ∉ frontier f.region := by
    intro hzFront
    rcases cert.face_frontier hf hzFront with h | h
    · exact Set.disjoint_left.mp disjoint_interior_frontier (hStrict hz) h
    · obtain ⟨d,hd,hzD⟩ := Set.mem_iUnion₂.mp h
      have hVertex := VisibilityTest.openSegment_nonvertex hGP hNe hz
      exact Set.disjoint_left.mp (hNoCross d hd) hz
        (mem_openSegment_of_ne_left_right (hVertex d.1).symm (hVertex d.2).symm hzD)
  have hSwap : closedEdge P e.swap = closedEdge P e := segment_symm ℝ _ _
  exact ⟨fun h => hNoFrontier (f.mem_frontier.mpr ⟨e,h,hzSeg⟩),
    fun h => hNoFrontier (f.mem_frontier.mpr ⟨e.swap,h,hSwap.symm ▸ hzSeg⟩)⟩

end Certificate

private theorem pairwise_replace {α : Type*} {r : α → α → Prop} {before after : List α}
    {f a b : α} (h : (before ++ f :: after).Pairwise r) (hAB : r a b)
    (hFirst : ∀ g ∈ before, r g f → r g a ∧ r g b)
    (hSecond : ∀ g ∈ after, r f g → r a g ∧ r b g) :
    (before ++ a :: b :: after).Pairwise r := by
  obtain ⟨hBefore,hRest,hAcross⟩ := List.pairwise_append.mp h
  obtain ⟨hFront,hAfter⟩ := List.pairwise_cons.mp hRest
  refine List.pairwise_append.mpr ⟨hBefore,?_,?_⟩
  · refine List.pairwise_cons.mpr ⟨?_,List.pairwise_cons.mpr ⟨?_,hAfter⟩⟩
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact hAB
      · exact (hSecond g hg (hFront g hg)).1
    · exact fun g hg => (hSecond g hg (hFront g hg)).2
  · intro g hg v hv
    have hGF := hAcross g hg f List.mem_cons_self
    rcases List.mem_cons.mp hv with rfl | hv
    · exact (hFirst g hg hGF).1
    rcases List.mem_cons.mp hv with rfl | hv
    · exact (hFirst g hg hGF).2
    · exact hAcross g hg v (List.mem_cons_of_mem _ hv)

theorem Certificate.insert_chord {S : PolygonSides P R} {cuts : List (DirectedEdge n)} {faces : List (Face P)}
    (cert : Certificate S cuts faces) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) {e : DirectedEdge n}
    (hNe : e.1 ≠ e.2) (hStrict : openEdge P e ⊆ interior R)
    (hNoCross : ∀ d ∈ cuts, Disjoint (openEdge P e) (openEdge P d)) :
    ∃ next, Certificate S (e :: cuts) next := by
  obtain ⟨f,hf,hIn⟩ := face_of_strict_disjoint_chord hGP faces cuts hNe hStrict hNoCross cert.cover
    cert.interiors (fun _ hg => cert.face_frontier hg)
  obtain ⟨a,b,hCut⟩ := f.cut_strict_chord S hGP hX (cert.face_subset hf) hNe hIn
  obtain ⟨before,after,hFaces⟩ := List.mem_iff_append.mp hf
  subst faces
  let other := before ++ after
  let next := before ++ a :: b :: after
  have hOld (g : Face P) : g ∈ before ++ f :: after ↔ g ∈ other ∨ g = f := by
    simp only [other,List.mem_append,List.mem_cons]
    tauto
  have hNew (g : Face P) : g ∈ next ↔ g ∈ other ∨ g = a ∨ g = b := by
    simp only [next,other,List.mem_append,List.mem_cons]
    tauto
  have hEdge (d : DirectedEdge n) :
      d ∈ a.edges ∨ d ∈ b.edges ↔ d = e ∨ d = e.swap ∨ d ∈ f.edges := by
    rw [← Finset.mem_union,hCut.edges_union,Finset.mem_insert,Finset.mem_insert]
  have hA : a.region ⊆ f.region := fun _ h => hCut.union ▸ Or.inl h
  have hB : b.region ⊆ f.region := fun _ h => hCut.union ▸ Or.inr h
  have hSeparate (g : Face P) (hg : g ∈ other) (hDis : Disjoint f.edges g.edges) :
      Disjoint a.edges g.edges ∧ Disjoint b.edges g.edges := by
    have hFresh := cert.fresh_directions hGP hNe hStrict hNoCross ((hOld g).mpr (Or.inl hg))
    have hNo (d : DirectedEdge n) (hd : d ∈ a.edges ∨ d ∈ b.edges) (hg' : d ∈ g.edges) : False := by
      rcases (hEdge d).mp hd with rfl | rfl | hd
      · exact hFresh.1 hg'
      · exact hFresh.2 hg'
      · exact Finset.disjoint_left.mp hDis hd hg'
    exact ⟨Finset.disjoint_left.mpr fun d hd => hNo d (Or.inl hd),
      Finset.disjoint_left.mpr fun d hd => hNo d (Or.inr hd)⟩
  refine ⟨next,?_,?_,?_,?_,?_⟩
  · ext z
    rw [← cert.cover,Set.mem_iUnion₂,Set.mem_iUnion₂]
    constructor
    · rintro ⟨g,hg,hz⟩
      rcases (hNew g).mp hg with h | rfl | rfl
      · exact ⟨g,(hOld g).mpr (Or.inl h),hz⟩
      · exact ⟨f,(hOld f).mpr (Or.inr rfl),hA hz⟩
      · exact ⟨f,(hOld f).mpr (Or.inr rfl),hB hz⟩
    · rintro ⟨g,hg,hz⟩
      rcases (hOld g).mp hg with h | rfl
      · exact ⟨g,(hNew g).mpr (Or.inl h),hz⟩
      · rcases hCut.union.symm ▸ hz with h | h
        · exact ⟨a,(hNew a).mpr (Or.inr (Or.inl rfl)),h⟩
        · exact ⟨b,(hNew b).mpr (Or.inr (Or.inr rfl)),h⟩
  · exact pairwise_replace cert.interiors hCut.disjoint
      (fun _ _ h => ⟨h.mono_right (interior_mono hA),h.mono_right (interior_mono hB)⟩)
      (fun _ _ h => ⟨h.mono_left (interior_mono hA),h.mono_left (interior_mono hB)⟩)
  · intro d
    have hBefore : (∃ g ∈ before ++ f :: after, d ∈ Face.edges g) ↔
        (∃ g ∈ other, d ∈ Face.edges g) ∨ d ∈ f.edges := by
      constructor
      · rintro ⟨g,hg,hd⟩
        rcases (hOld g).mp hg with hg | rfl
        · exact Or.inl ⟨g,hg,hd⟩
        · exact Or.inr hd
      · rintro (⟨g,hg,hd⟩ | hd)
        · exact ⟨g,(hOld g).mpr (Or.inl hg),hd⟩
        · exact ⟨f,(hOld f).mpr (Or.inr rfl),hd⟩
    have hAfter : (∃ g ∈ next, d ∈ Face.edges g) ↔
        (∃ g ∈ other, d ∈ Face.edges g) ∨ d ∈ a.edges ∨ d ∈ b.edges := by
      constructor
      · rintro ⟨g,hg,hd⟩
        rcases (hNew g).mp hg with hg | rfl | rfl
        · exact Or.inl ⟨g,hg,hd⟩
        · exact Or.inr (Or.inl hd)
        · exact Or.inr (Or.inr hd)
      · rintro (⟨g,hg,hd⟩ | hd | hd)
        · exact ⟨g,(hNew g).mpr (Or.inl hg),hd⟩
        · exact ⟨a,(hNew a).mpr (Or.inr (Or.inl rfl)),hd⟩
        · exact ⟨b,(hNew b).mpr (Or.inr (Or.inr rfl)),hd⟩
    rw [hAfter,hEdge]
    have hExt : (∃ g ∈ other, d ∈ Face.edges g) ∨ d ∈ f.edges ↔
        d ∈ S.sides ∨ ∃ c ∈ cuts, d = c ∨ d = c.swap := hBefore.symm.trans (cert.edge_cover d)
    have hLift (h : (∃ g ∈ other, d ∈ Face.edges g) ∨ d ∈ f.edges) :
        (∃ g ∈ other, d ∈ Face.edges g) ∨ d = e ∨ d = e.swap ∨ d ∈ f.edges :=
      h.elim Or.inl (fun h => Or.inr (Or.inr (Or.inr h)))
    constructor
    · rintro (h | h | h | h)
      · rcases hExt.mp (Or.inl h) with h | ⟨c,hc,hDir⟩
        · exact Or.inl h
        · exact Or.inr ⟨c,List.mem_cons_of_mem _ hc,hDir⟩
      · exact Or.inr ⟨e,List.mem_cons_self,Or.inl h⟩
      · exact Or.inr ⟨e,List.mem_cons_self,Or.inr h⟩
      · rcases hExt.mp (Or.inr h) with h | ⟨c,hc,hDir⟩
        · exact Or.inl h
        · exact Or.inr ⟨c,List.mem_cons_of_mem _ hc,hDir⟩
    · rintro (h | ⟨c,hc,hDir⟩)
      · exact hLift (hExt.mpr (Or.inl h))
      · rcases List.mem_cons.mp hc with rfl | hc
        · exact Or.inr (hDir.elim Or.inl fun h => Or.inr (Or.inl h))
        · exact hLift (hExt.mpr (Or.inr ⟨c,hc,hDir⟩))
  · refine pairwise_replace cert.edges hCut.edges_disjoint ?_ ?_
    · intro g hg h
      obtain ⟨hA,hB⟩ := hSeparate g (List.mem_append_left _ hg) h.symm
      exact ⟨hA.symm,hB.symm⟩
    · intro g hg h
      exact hSeparate g (List.mem_append_right _ hg) h
  · have hCount := cert.count
    simp only [next,List.length_append,List.length_cons] at hCount ⊢
    omega

end
end ConvexLean.PolygonVisibility.PolygonSubdivision
