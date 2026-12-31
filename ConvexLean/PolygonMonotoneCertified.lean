import ConvexLean.PolygonMonotoneCycleWeight
import ConvexLean.PolygonMeshFromWinding
import ConvexLean.PolygonTraceOriginalRegion
import ConvexLean.PolygonShear

/-! The linear stack triangulator of a two-chain simple polygon returns a
clockwise conforming mesh with the original filled region. -/

namespace ConvexLean.PolygonVisibility.MonotoneTriangulation

open PolygonWinding
open scoped Topology Classical

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

private theorem weight_reverses (P : Input n) (hX : Function.Injective fun v => (P.pt v).1)
    (z : Point) : EdgeWeight.reverses (fun a b : Fin n => edgeWeight (P.pt a) (P.pt b) z) := by
  intro a b
  by_cases hab : a = b
  · subst b
    simp [edgeWeight]
  · exact edgeWeight_reversed (fun h => hab (hX h.symm)) z

theorem run_verified (P : Input n) (S : PolygonSides P R) (hLeft : S.LeftNeighborhood)
    (hCompact : IsCompact R) (hOutside : IsPreconnected Rᶜ)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun v => (P.pt v).1)
    (left right : Fin n) (lower upper : List (Fin n))
    (hSep : chainSeparated P left right lower upper)
    (hLower : lower.Pairwise (fun a b => abscissa P a ≤ abscissa P b))
    (hUpper : upper.Pairwise (fun a b => abscissa P a ≤ abscissa P b))
    (hUnique : ((lower ++ upper).map (abscissa P)).Nodup)
    (hStart : ∀ v ∈ lower ++ upper, abscissa P left < abscissa P v)
    (hEnd : ∀ v ∈ left :: (lower ++ upper), abscissa P v < abscissa P right)
    (hSimple : (counterclockwiseLoop left right lower upper).Nodup)
    (hLength : 3 ≤ (counterclockwiseLoop left right lower upper).length)
    (hSides : (ParentJournal.Trace.ofCycle (counterclockwiseLoop left right lower upper) hSimple
      ((by decide : 2 ≤ 3).trans hLength)).edges = S.sides) :
    let r := run P left right lower upper
    BoundaryMesh P R r.out ∧ r.out.length = lower.length+upper.length ∧
      r.steps ≤ 132*(lower.length+upper.length)+36 := by
  let loop := counterclockwiseLoop left right lower upper
  let K := ParentJournal.Trace.ofCycle loop hSimple ((by decide : 2 ≤ 3).trans hLength)
  have hSides' : K.edges = S.sides := hSides
  have hIso := K.isolated_of_polygon S hGP (fun _ he => hSides' ▸ he)
  have hFront := K.support_eq_polygon_frontier S hSides'
  have hIn : K.support P ⊆ R := by
    rw [hFront]
    simpa only [S.closed.closure_eq] using (frontier_subset_closure : frontier R ⊆ closure R)
  have hFar := S.farLeft_of_compact hCompact
  have hLoop : 3 ≤ loop.length := hLength
  let i : Fin loop.length := ⟨0,by omega⟩
  have he : (loop[i.val],loop[(finRotate _ i).val]) ∈ K.edges :=
    (ParentJournal.Trace.mem_ofCycle_edges hSimple _).mpr ⟨i,rfl⟩
  have hOri := Trace.oriented_of_parent_side hSimple hLength S hLeft K rfl hGP hX hIso hIn hOutside hFar he (hSides' ▸ he)
  have hFilled := Trace.filled_eq_polygon S hLeft K hX hSides' hOri hCompact hOutside hFar
  have hCW := run_clockwise P hGP left right lower upper hLower hUpper hUnique hStart hEnd
  have hMesh := boundaryMesh_of_winding S hLeft hX (run P left right lower upper).out hCW
  refine ⟨hMesh ?_,run_count_and_steps P left right lower upper⟩
  intro z hz
  let w : EdgeWeight n := fun a b => edgeWeight (P.pt a) (P.pt b) z
  have hw : w.reverses := weight_reverses P hX z
  have hWeight := run_boundary_weight P hGP w hw left right lower upper hSep hLower hUpper hUnique hStart hEnd
  have hCycle : K.winding P z = pathWeight w left (lower ++ [right])-pathWeight w left (upper ++ [right]) :=
    counterclockwiseLoop_winding P left right lower upper hSimple ((by decide : 2 ≤ 3).trans hLength) hX z
  have hKOff : z ∉ K.support P := fun ⟨e,_,hzE⟩ => hz e.1 e.2 hzE
  have hIntK : K.winding P z = if z ∈ interior R then -1 else 0 := by
    split
    · rename_i h
      have hMem : z ∈ K.filled P := hFilled.symm ▸ interior_subset h
      exact (K.winding_eq_neg_one_or_zero hX hOri hKOff).resolve_right (hMem.resolve_left hKOff)
    · rename_i h
      have hZ : z ∉ R := fun hR => h ((mem_interior_iff_notMem_frontier hR).mpr (hFront ▸ hKOff))
      exact K.winding_zero_exterior hX hIn hOutside hFar hZ
  change trianglesWeight w (run P left right lower upper).out = _
  rw [hWeight]
  rw [hIntK] at hCycle
  by_cases hInside : z ∈ interior R <;> simp [hInside] at hCycle ⊢ <;> omega

end

end ConvexLean.PolygonVisibility.MonotoneTriangulation
