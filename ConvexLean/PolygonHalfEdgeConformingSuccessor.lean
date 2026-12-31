import ConvexLean.PolygonHalfEdgeSector

namespace ConvexLean.PolygonVisibility.HalfEdge

noncomputable section

variable {n m : Nat} {P : Input n} {R : Set Point}

theorem clockwisePair_of_no_between (row : List (Dart m)) (key : Dart m → Nat ×ₗ ℝ)
    (hSorted : row.Pairwise fun a b => key a < key b) {first last : Dart m}
    (hFirst : first ∈ row) (hLast : last ∈ row) (hNe : first ≠ last)
    (hEmpty : ∀ d ∈ row, ¬ cyclicBetween (key first) (key d) (key last)) :
    (last,first) ∈ clockwisePairs row := by
  obtain ⟨i,hi,heI⟩ := List.mem_iff_getElem.mp hFirst
  obtain ⟨j,hj,heJ⟩ := List.mem_iff_getElem.mp hLast
  have hIJ : i ≠ j := fun he => hNe (heI.symm.trans (by simpa only [he] using heJ))
  have hPair := List.pairwise_iff_getElem.mp hSorted
  apply (clockwisePairs_cyclic row last first).mpr
  refine ⟨⟨i,hi⟩,heI,?_⟩
  have hLength : i < (row.drop 1 ++ row.take 1).length := by
    rw [List.length_append,List.length_drop,List.length_take]
    omega
  suffices (row.drop 1 ++ row.take 1)[i]'hLength = last by assumption
  rcases lt_or_gt_of_ne hIJ with hBefore | hAfter
  · have hNext : i+1 < row.length := (Nat.succ_le_of_lt hBefore).trans_lt hj
    have he : i+1 = j := by
      by_contra hFar
      have hNear : i+1 < j := by omega
      have hLo := hPair i (i+1) hi hNext (by omega)
      have hHi := hPair (i+1) j hNext hj hNear
      rw [heI] at hLo
      rw [heJ] at hHi
      exact hEmpty row[i+1] (List.getElem_mem hNext) (Or.inl ⟨hLo,hHi⟩)
    have hDrop : i < (row.drop 1).length := by rw [List.length_drop]; omega
    rw [List.getElem_append_left hDrop,List.getElem_drop]
    simpa [Nat.add_comm 1 i,he] using heJ
  · have hWrap := hPair j i hj hi hAfter
    rw [heI,heJ] at hWrap
    have hEnd : i+1 = row.length := by
      by_contra hNot
      have hNext : i+1 < row.length := by omega
      have hLo := hPair i (i+1) hi hNext (by omega)
      rw [heI] at hLo
      exact hEmpty row[i+1] (List.getElem_mem hNext) (Or.inr ⟨hWrap,Or.inl hLo⟩)
    have hZero : j = 0 := by
      by_contra hNonzero
      have hZeroValid : 0 < row.length := Nat.zero_lt_of_lt hj
      have hHi := hPair 0 j hZeroValid hj (by omega)
      rw [heJ] at hHi
      exact hEmpty row[0] (List.getElem_mem hZeroValid) (Or.inr ⟨hWrap,Or.inr hHi⟩)
    have hDrop : (row.drop 1).length ≤ i := by rw [List.length_drop]; omega
    have hTake : i-(row.drop 1).length = j := by rw [List.length_drop]; omega
    rw [List.getElem_append_right hDrop,List.getElem_take]
    have hJ : (⟨i-(row.drop 1).length,(Nat.sub_le _ _).trans_lt hi⟩ : Fin row.length) = ⟨j,hj⟩ := Fin.ext hTake
    exact (congrArg row.get hJ).trans heJ

private theorem cycle_angle_keys (edges : Edges n m) (hNo : edges.toList.Nodup)
    (hRight : ∀ e ∈ edges.toList, (P.pt e.1).1 < (P.pt e.2).1)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun v => (P.pt v).1)
    {p : Fin n} {a b x : Dart m} (ha : source edges a = p) (hb : source edges b = p) (hx : source edges x = p)
    (hab : a ≠ b) :
    cyclicBetween (dartKey P edges b) (dartKey P edges x) (dartKey P edges a) ↔
      strictCorner (P.pt (destination edges a)) (P.pt p) (P.pt (destination edges b)) (P.pt (destination edges x)) := by
  let A := destination edges a
  let B := destination edges b
  let X := destination edges x
  have hNeA : p ≠ A := ha ▸ endpoints_distinct P edges hRight a
  have hNeB : p ≠ B := hb ▸ endpoints_distinct P edges hRight b
  have hNeX : p ≠ X := hx ▸ endpoints_distinct P edges hRight x
  have hDifferent {u v : Dart m} (hu : source edges u = p) (hv : source edges v = p) (h : u ≠ v) :
      destination edges u ≠ destination edges v :=
    fun he => h (endpoints_injective P edges hNo hRight (Prod.ext (hu.trans hv.symm) he))
  have hDXA : (P.pt A).1 ≠ (P.pt p).1 := fun he => hNeA (hX he).symm
  have hDXB : (P.pt B).1 ≠ (P.pt p).1 := fun he => hNeB (hX he).symm
  have hDXX : (P.pt X).1 ≠ (P.pt p).1 := fun he => hNeX (hX he).symm
  have hKey (d : Dart m) (hd : source edges d = p) : dartKey P edges d = polarFrom (P.pt p) (P.pt (destination edges d)) := by
    change polarFrom (P.pt (source edges d)) (P.pt (destination edges d)) = _
    rw [hd]
  rw [hKey a ha,hKey b hb,hKey x hx]
  exact cyclicBetween_iff_strictCorner _ _ _ _ hDXA hDXB hDXX
    (slope_ne_of_orient_nonzero hDXA hDXB (hGP p A B hNeA hNeB (hDifferent ha hb hab)))

theorem faceNext_of_empty_strict_corner (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) (edges : Edges n m) (hNo : edges.toList.Nodup)
    (hRight : ∀ e ∈ edges.toList, (P.pt e.1).1 < (P.pt e.2).1)
    {incoming outgoing : Dart m} (hJoin : destination edges incoming = source edges outgoing)
    (hNe : source edges incoming ≠ destination edges outgoing)
    (hNoCorner : ∀ d, source edges d = destination edges incoming →
      ¬ strictCorner (P.pt (source edges incoming)) (P.pt (destination edges incoming))
        (P.pt (destination edges outgoing)) (P.pt (destination edges d))) :
    (faceNext P edges).out.get incoming = outgoing := by
  let p := destination edges incoming
  let row := (polarRows P edges).out[p.val]'(by simp [polarRows])
  have hA : source edges (reverse incoming) = p := source_reverse edges incoming
  have hB : source edges outgoing = p := hJoin.symm
  have hAB : reverse incoming ≠ outgoing := fun h => hNe ((destination_reverse edges incoming).symm.trans
    (congrArg (destination edges) h))
  have hPair : (reverse incoming,outgoing) ∈ clockwisePairs row := by
    apply clockwisePair_of_no_between row (dartKey P edges) (polarRows_strict P edges hNo hRight hX hGP p)
      ((polarRows_members P edges p outgoing).mpr hB) ((polarRows_members P edges p (reverse incoming)).mpr hA) hAB.symm
    intro d hd hBetween
    have hD := (polarRows_members P edges p d).mp hd
    have hCorner := (cycle_angle_keys edges hNo hRight hGP hX hA hB hD hAB).mp hBetween
    rw [destination_reverse] at hCorner
    exact hNoCorner d hD hCorner
  apply faceNext_read P edges
  rw [allClockwisePairs_list,List.mem_flatMap]
  exact ⟨row,List.getElem_mem _,hPair⟩

/-- A closed interior face's consecutive directed boundary edges agree
    with the computed successor if no subdivision edge enters its interior. -/
theorem faceNext_of_polygon_sector (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) (edges : Edges n m) (hNo : edges.toList.Nodup)
    (hRight : ∀ e ∈ edges.toList, (P.pt e.1).1 < (P.pt e.2).1)
    {incoming outgoing : Dart m} (hJoin : destination edges incoming = source edges outgoing)
    (hPrev : endpoints edges incoming ∈ S.sides) (hNext : endpoints edges outgoing ∈ S.sides)
    (hNe : source edges incoming ≠ destination edges outgoing)
    (hEnds : ∀ e ∈ S.sides, (e.1 = destination edges incoming ∨ e.2 = destination edges incoming) →
      e = endpoints edges incoming ∨ e = endpoints edges outgoing)
    (hNoEntry : ∀ d, Disjoint (openSegment ℝ (P.pt (source edges d)) (P.pt (destination edges d))) (interior R)) :
    (faceNext P edges).out.get incoming = outgoing := by
  apply faceNext_of_empty_strict_corner hGP hX edges hNo hRight hJoin hNe
  intro d hD hCorner
  let a := source edges incoming
  let p := destination edges incoming
  let b := destination edges outgoing
  have hPrev' : (a,p) ∈ S.sides := hPrev
  have hNext' : (p,b) ∈ S.sides := by
    change (destination edges incoming,destination edges outgoing) ∈ S.sides
    rw [hJoin]
    exact hNext
  have hEndpoints : endpoints edges outgoing = (p,b) := Prod.ext hJoin.symm rfl
  have hEnds' (e : Fin n × Fin n) (he : e ∈ S.sides) (hi : e.1 = p ∨ e.2 = p) :
      e = (a,p) ∨ e = (p,b) := (hEnds e he hi).imp id (fun hh => hh.trans hEndpoints)
  obtain ⟨y,hy,hInterior⟩ := strictCorner_ray_enters_polygon S hLeft hGP hPrev' hNext' hNe hEnds' hCorner
  exact Set.disjoint_left.mp (hNoEntry d) (hD.symm ▸ hy) hInterior

/-- If all subdivision edges lie in the original polygon, the reversed
    original boundary gives successive darts of the exterior orbit. -/
theorem faceNext_of_exterior_sector (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) (edges : Edges n m) (hNo : edges.toList.Nodup)
    (hRight : ∀ e ∈ edges.toList, (P.pt e.1).1 < (P.pt e.2).1)
    {incoming outgoing : Dart m} (hJoin : destination edges incoming = source edges outgoing)
    (hPrev : (destination edges outgoing,destination edges incoming) ∈ S.sides)
    (hNext : (destination edges incoming,source edges incoming) ∈ S.sides)
    (hNe : source edges incoming ≠ destination edges outgoing)
    (hEnds : ∀ e ∈ S.sides, (e.1 = destination edges incoming ∨ e.2 = destination edges incoming) →
      e = (destination edges outgoing,destination edges incoming) ∨ e = (destination edges incoming,source edges incoming))
    (hInside : ∀ d, segment ℝ (P.pt (source edges d)) (P.pt (destination edges d)) ⊆ R) :
    (faceNext P edges).out.get incoming = outgoing := by
  apply faceNext_of_empty_strict_corner hGP hX edges hNo hRight hJoin hNe
  intro d hD hCorner
  obtain ⟨y,hy,hOutside⟩ := reversed_strictCorner_ray_exits_polygon S hLeft hGP hPrev hNext hNe.symm hEnds hCorner
  exact hOutside (hInside d (openSegment_subset_segment ℝ _ _ (hD.symm ▸ hy)))

end
end ConvexLean.PolygonVisibility.HalfEdge
