import ConvexLean.AreaFanClip

/-! Local flips preserve separation from all other triangles of a cavity. -/
namespace ConvexLean.AreaPointLocation

def SeparatedTriangles (ts : List Triangle) : Prop :=
  ts.Pairwise fun T U => Disjoint (interior T.closed) (interior U.closed)

theorem mem_triangleRegion {ts : List Triangle} {x : Point} :
    x ∈ triangleRegion ts ↔ ∃ T ∈ ts, x ∈ T.closed := by
  induction ts with
  | nil => simp [triangleRegion]
  | cons T rest ih =>
    change x ∈ T.closed ∪ triangleRegion rest ↔ _
    simp [ih, exists_eq_or_imp]

theorem triangleRegion_subset_iff {ts : List Triangle} {R : Set Point} :
    triangleRegion ts ⊆ R ↔ ∀ T ∈ ts, T.closed ⊆ R := by
  constructor
  · exact fun h T hT _ hx => h (mem_triangleRegion.mpr ⟨T, hT, hx⟩)
  · rintro h x hx
    obtain ⟨T, hT, hx⟩ := mem_triangleRegion.mp hx
    exact h T hT hx

theorem Triangle.separated_from_triangleRegion (T : Triangle) (ts : List Triangle)
    (h : ∀ U ∈ ts, Disjoint (interior T.closed) (interior U.closed)) :
    Disjoint (interior T.closed) (triangleRegion ts) := by
  rw [Set.disjoint_left]
  intro x hx ht
  obtain ⟨U, hU, hxU⟩ := mem_triangleRegion.mp ht
  exact Set.disjoint_left.mp (Triangle.interior_disjoint_closed (h U hU)) hx hxU

theorem SeparatedTriangles.replace_pair {oldFirst oldSecond newFirst newSecond : Triangle} {ts : List Triangle}
    (hPartition : SeparatedTriangles (oldFirst :: oldSecond :: ts))
    (hRegion : newFirst.closed ∪ newSecond.closed = oldFirst.closed ∪ oldSecond.closed)
    (hSeparation : Disjoint (interior newFirst.closed) (interior newSecond.closed)) :
    SeparatedTriangles (newFirst :: newSecond :: ts) := by
  obtain ⟨hFromFirst, hRest⟩ := List.pairwise_cons.mp hPartition
  obtain ⟨hFromSecond, hTail⟩ := List.pairwise_cons.mp hRest
  have hPreserve (T : Triangle) (hT : T.closed ⊆ newFirst.closed ∪ newSecond.closed) (U : Triangle) (hU : U ∈ ts) :
      Disjoint (interior T.closed) (interior U.closed) := by
    rw [hRegion] at hT
    exact (Triangle.replacement_separated (hFromFirst U (List.mem_cons_of_mem _ hU)).symm
      (hFromSecond U hU).symm hT).symm
  refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, hTail⟩⟩
  · intro U hU
    rcases List.mem_cons.mp hU with rfl | hTail
    · exact hSeparation
    · exact hPreserve newFirst Set.subset_union_left U hTail
  · exact hPreserve newSecond Set.subset_union_right

theorem SeparatedTriangles.cons_of_retile {T : Triangle} {old new : List Triangle}
    (hDisjoint : ∀ U ∈ old, Disjoint (interior T.closed) (interior U.closed))
    (hNew : SeparatedTriangles new) (hArea : triangleRegion old = triangleRegion new) :
    SeparatedTriangles (T :: new) := by
  have hApart := T.separated_from_triangleRegion old hDisjoint
  rw [hArea] at hApart
  refine List.pairwise_cons.mpr ⟨?_, hNew⟩
  intro U hU
  rw [Set.disjoint_left]
  intro x hx hUInterior
  exact Set.disjoint_left.mp hApart hx (mem_triangleRegion.mpr ⟨U, hU, interior_subset hUInterior⟩)

end ConvexLean.AreaPointLocation
