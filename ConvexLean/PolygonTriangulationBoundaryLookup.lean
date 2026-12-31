import ConvexLean.PolygonTriangulationBoundaryIncidence
import ConvexLean.PolygonTriangulationShear

/-! The clockwise face order of the actual triangulator and its physical
boundary entry lookup. -/

namespace ConvexLean.PolygonVisibility

open ParentJournal.FunnelTraversal
open Projection (GeneralPosition)

noncomputable section

variable {n : ℕ}

theorem LoopRegion.boundary_isCycle {P : Input n} {R : Set Point} (model : LoopRegion P R) (hn : 2 ≤ n) :
    Equiv.Perm.IsCycle model.boundary.next := by
  have hEq : model.boundary.next = finRotate n := by
    apply Equiv.ext
    intro i
    exact (congrFun model.order i).trans (Fin.ext ((PolygonWinding.rotate_val i).symm))
  rw [hEq]
  exact isCycle_finRotate_of_le hn

private theorem cast_rawTriangles_clockwise {P : Input n} {m k : ℕ} (T : RawTriangles n m)
    (hLen : m = k) (h : ∀ i, T.faceTurn P i < 0) :
    ∀ i, (show RawTriangles n k from hLen ▸ T).faceTurn P i < 0 := by
  cases hLen
  exact h

theorem prepareBoundaryTriangulation_clockwise (P : Input n) (hGP : GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) {R : Set Point}
    (model : LoopRegion P R) (hn : 3 ≤ n) {T : RawTriangles n (n-2)}
    (hT : (prepareBoundaryTriangulation P).out = some T) : ∀ i, T.faceTurn P i < 0 := by
  let L := PolygonLoop.full n
  have hLen : L.size = n := PolygonLoop.full_size n
  have hCoords (i : Fin n) : P.pt i = (L.localInput P).pt (Fin.cast hLen.symm i) := by
    change P.pt i = P.pt (L.index.get (Fin.cast hLen.symm i))
    rw [PolygonLoop.full_index]
    rfl
  let child := model.transport hLen.symm hCoords
  have hn' : 3 ≤ L.size := hLen.symm ▸ hn
  have hGeometry := L.region_certificate P hGP hX child hn' L.size le_rfl
  obtain ⟨raw,hRaw,_,_,_⟩ := prepareTriangleArray_verified hGeometry
  have hRawClockwise := prepareTriangleArray_clockwise hGeometry hRaw
  have hCast : L.size-2 = n-2 := congrArg (fun k : ℕ => k-2) hLen
  have h : (prepareBoundaryTriangulation P).out = some (hCast ▸ raw) := by
    change (prepareTriangleArray P L).out.map (fun v => hCast ▸ v) = _
    rw [hRaw,Option.map_some]
  rw [Option.some.inj (hT.symm.trans h)]
  exact cast_rawTriangles_clockwise raw hCast hRawClockwise

theorem preparePolygonTriangulation_clockwise (P : Input n) (hGP : GeneralPosition P)
    {R : Set Point} (model : LoopRegion P R) (hn : 3 ≤ n) {T : RawTriangles n (n-2)}
    (hT : (preparePolygonTriangulation P).out = some T) : ∀ i, T.faceTurn P i < 0 := by
  have h : (prepareBoundaryTriangulation (sheared P)).out = some T := by
    simpa only [preparePolygonTriangulation,CoordinateFastShear.run_out] using hT
  have hCW := prepareBoundaryTriangulation_clockwise (sheared P) ((generalPosition_sheared_iff P).mpr hGP)
    (sheared_x_injective P) model.sheared hn h
  intro i
  simpa only [RawTriangles.faceTurn,sheared,orient_shear] using hCW i

theorem ParentJournal.FunnelTraversal.RawTriangles.reversed_boundary_entry_exists {P : Input n} {R : Set Point}
    (T : RawTriangles n (n-2)) (hCover : (⋃ i, T.faceRegion P i) = R)
    (hCW : ∀ i, T.faceTurn P i < 0) (hGP : GeneralPosition P) (model : LoopRegion P R)
    (root : Fin n) : ∃ e, (T.occurrence e).first = root ∧ (T.occurrence e).second = model.boundary.next.symm root :=
  T.boundary_side_reversed_occurs model.sides model.left hGP hCover hCW (model.boundary.incoming root)

end

end ConvexLean.PolygonVisibility
