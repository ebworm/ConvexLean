import ConvexLean.PolygonMonotoneHalfEdgeGraph
import ConvexLean.PolygonMonotoneSweepGeometry

/-! Build the embedded half-edge graph directly from the certified sweep. -/

namespace ConvexLean.PolygonVisibility.HalfEdge

open MonotoneStatus (prepareMonotoneDiagonals prepareMonotoneDiagonals_card_le
  prepareMonotoneDiagonals_geometry prepareMonotoneDiagonals_rate)
open Cost (Counted)

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {S : PolygonSides P R}

private theorem pairwiseCuts_separate {cuts : List (Fin n × Fin n)}
    (hPair : cuts.Pairwise (fun c d =>
      Disjoint (openSegment ℝ (P.pt c.1) (P.pt c.2)) (openSegment ℝ (P.pt d.1) (P.pt d.2))))
    {c d : Fin n × Fin n} (hc : c ∈ cuts) (hd : d ∈ cuts) (hcd : c ≠ d) :
    Disjoint (openSegment ℝ (P.pt c.1) (P.pt c.2)) (openSegment ℝ (P.pt d.1) (P.pt d.2)) := by
  obtain ⟨i,hi,hiRead⟩ := List.mem_iff_getElem.mp hc
  obtain ⟨j,hj,hjRead⟩ := List.mem_iff_getElem.mp hd
  have hNe : i ≠ j := by
    intro h
    subst j
    exact hcd (hiRead.symm.trans hjRead)
  rcases lt_or_gt_of_ne hNe with hLt | hGt
  · simpa only [hiRead,hjRead] using (List.pairwise_iff_getElem.mp hPair i j hi hj hLt)
  · simpa only [hiRead,hjRead] using (List.pairwise_iff_getElem.mp hPair j i hj hi hGt).symm

theorem preparedMonotoneCuts (B : S.CyclicBoundary) (hLeft : S.LeftNeighborhood)
    (hCompact : IsCompact R) (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun u => (P.pt u).1) :
    MonotoneCuts P R (prepareMonotoneDiagonals P B.next).out := by
  obtain ⟨hInside,hPair⟩ := prepareMonotoneDiagonals_geometry B hLeft hCompact hGP hX
  refine ⟨?_,fun c hc => (hInside c hc).1,fun c hc => (hInside c hc).2,?_⟩
  · apply List.nodup_iff_pairwise_ne.mpr (hPair.imp ?_)
    rintro c d h rfl
    let z := (1/2 : ℝ) • (P.pt c.1)+(1/2 : ℝ) • (P.pt c.2)
    have hz : z ∈ openSegment ℝ (P.pt c.1) (P.pt c.2) :=
      ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
    exact Set.disjoint_left.mp h hz hz
  · exact fun c hc d hd hNe => pairwiseCuts_separate hPair hc hd hNe

/-- Run the diagonal sweep and construct the physical graph with an exterior seed dart. -/
def assembleSweptHalfEdgeGraph (B : S.CyclicBoundary) (u : Fin n) :
    let m := n+(prepareMonotoneDiagonals P B.next).out.length
    Counted (Edges n m × Dart m) :=
  let swept := prepareMonotoneDiagonals P B.next
  let assembled := assembleMonotoneEdges B swept.out
  ⟨(assembled.out,assembledExteriorDart B swept.out u),swept.steps+assembled.steps+16⟩

theorem assembleSweptHalfEdgeGraph_verified (B : S.CyclicBoundary) (u : Fin n)
    (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun v => (P.pt v).1) :
    let cuts := (prepareMonotoneDiagonals P B.next).out
    let graph := assembleSweptHalfEdgeGraph B u
    let edges := graph.out.1
    edges.toList.Nodup ∧ (∀ e ∈ edges.toList, (P.pt e.1).1 < (P.pt e.2).1) ∧
      Pilot.NoCrossing P edges.toList.toFinset ∧
      (∀ e : Fin n × Fin n, EdgeBetween edges e.1 e.2 ↔
        e ∈ S.sides ∨ e.swap ∈ S.sides ∨ ∃ c ∈ cuts, e = c ∨ e = c.swap) ∧
      (endpoints edges graph.out.2).swap ∈ S.sides ∧
      graph.steps ≤ 1800*((n+1)*(n.log2+2)) := by
  let swept := prepareMonotoneDiagonals P B.next
  obtain ⟨hNo,hRight,hPlane⟩ := assembleMonotoneEdges_verified B swept.out hGP hX
    (preparedMonotoneCuts B hLeft hCompact hGP hX)
  refine ⟨hNo,hRight,hPlane,assembleMonotoneEdges_edgeBetween B swept.out,
    assembledExteriorDart_is_reversed_side B swept.out u,?_⟩
  change swept.steps+(32*(n+swept.out.length)+8)+16 ≤ _
  have hCard : swept.out.length ≤ 2*n := prepareMonotoneDiagonals_card_le P B.next hX
  have hRate : swept.steps ≤ 104*(n.log2+2)*max 1 n+(1456*n.log2+1144)*n+24 :=
    prepareMonotoneDiagonals_rate B hGP hX
  let scale := (n+1)*(n.log2+2)
  have hMax : max 1 n ≤ n+1 := max_le (by omega) (by omega)
  have hFirst := Nat.mul_le_mul_left (104*(n.log2+2)) hMax
  have hSecond := Nat.mul_le_mul (show 1456*n.log2+1144 ≤ 1456*(n.log2+2) by omega)
    (show n ≤ n+1 by omega)
  have hScale : n+1 ≤ scale := Nat.le_mul_of_pos_right _ (by omega)
  have hNorm₁ : 104*(n.log2+2)*(n+1) = 104*scale := by dsimp [scale]; ac_rfl
  have hNorm₂ : 1456*(n.log2+2)*(n+1) = 1456*scale := by dsimp [scale]; ac_rfl
  rw [hNorm₁] at hFirst
  rw [hNorm₂] at hSecond
  change swept.steps+(32*(n+swept.out.length)+8)+16 ≤ 1800*scale
  omega

end

end ConvexLean.PolygonVisibility.HalfEdge
