import ConvexLean.PolygonLocalMeshIndices
import ConvexLean.PolygonMonotoneReadPiece
import ConvexLean.PolygonMeshFaceCount

/-! Triangulate a compact monotone boundary using its own labels and lift
only the actual emitted faces back to the original coordinates. -/

namespace ConvexLean.PolygonVisibility

open Cost (Counted)
open ParentJournal FunnelTraversal MonotoneStatus
noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

def PolygonLoop.labelEmbedding (L : PolygonLoop n) : Fin L.size ↪ Fin n :=
  ⟨L.index.get,L.index_injective⟩

theorem PolygonLoop.localInput_eq_onEmbedding (L : PolygonLoop n) (P : Input n) :
    L.localInput P = P.onEmbedding L.labelEmbedding := rfl

private def pickMinimumX (P : Input n) : List (Fin n) → Fin n → Counted (Fin n)
  | [], current => ⟨current,4⟩
  | a :: xs, current =>
    let winner := if (P.pt a).1 < (P.pt current).1 then a else current
    let result := pickMinimumX P xs winner
    ⟨result.out,result.steps+16⟩

private theorem pickMinimumX_verified (P : Input n) (xs : List (Fin n)) (current : Fin n) :
    let result := pickMinimumX P xs current
    (∀ a ∈ current :: xs, (P.pt result.out).1 ≤ (P.pt a).1) ∧ result.steps = 16*xs.length+4 := by
  induction xs generalizing current with
  | nil => simp [pickMinimumX]
  | cons a xs ih =>
    let winner := if (P.pt a).1 < (P.pt current).1 then a else current
    have hCurrent : (P.pt winner).1 ≤ (P.pt current).1 := by
      dsimp [winner]
      split <;> rename_i h
      · exact h.le
      · exact le_rfl
    have hHead : (P.pt winner).1 ≤ (P.pt a).1 := by
      dsimp [winner]
      split <;> rename_i h
      · exact le_rfl
      · exact le_of_not_gt h
    obtain ⟨hMin,hSteps⟩ := ih winner
    refine ⟨?_,?_⟩
    · intro v hv
      change (P.pt (pickMinimumX P xs winner).out).1 ≤ (P.pt v).1
      rcases List.mem_cons.mp hv with rfl | hv
      · exact (hMin winner List.mem_cons_self).trans hCurrent
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact (hMin winner List.mem_cons_self).trans hHead
        · exact hMin _ (List.mem_cons_of_mem _ hv)
    · change (pickMinimumX P xs winner).steps+16 = 16*(xs.length+1)+4
      omega

def PolygonLoop.triangulateMonotone (P : Input n) (L : PolygonLoop n) (hn : 3 ≤ L.size) :
    Counted (List (BoundaryTriangle n)) :=
  let embed := L.labelEmbedding
  let Q := P.onEmbedding embed
  let start := pickMinimumX Q (List.finRange L.size) ⟨0,by omega⟩
  let read := prepareMonotonePiece Q (finRotate L.size) start.out
  match read.out with
  | none => ⟨[],16*L.size+start.steps+read.steps+16⟩
  | some piece =>
    let faces := piece.triangulate Q
    let lifted := liftLocalMesh embed faces.out
    ⟨lifted.out,16*L.size+start.steps+read.steps+faces.steps+lifted.steps+16⟩

theorem PolygonLoop.triangulateMonotone_verified (L : PolygonLoop n) (hn : 3 ≤ L.size)
    (model : LoopRegion (L.localInput P) R) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1)
    (hNoSplit : ∀ v, monotoneVertexKind (L.localInput P) model.boundary.next v ≠ .split)
    (hNoMerge : ∀ v, monotoneVertexKind (L.localInput P) model.boundary.next v ≠ .merge) :
    let result := L.triangulateMonotone P hn
    BoundaryMesh P R result.out ∧ result.out.length = L.size-2 ∧ result.steps ≤ 244*L.size+96 := by
  let _ : NeZero L.size := ⟨by omega⟩
  let Q := P.onEmbedding L.labelEmbedding
  let modelQ : LoopRegion Q R := model
  have hGeneral : Projection.GeneralPosition Q := hGP.onEmbedding L.labelEmbedding
  have hHorizontal : Function.Injective fun i => (Q.pt i).1 := Input.horizontal_onEmbedding hX _
  have hCycle := modelQ.boundary_isCycle (by omega)
  have hNext : modelQ.boundary.next = finRotate L.size := by
    apply Equiv.ext
    intro i
    exact (congrFun modelQ.order i).trans (Fin.ext ((PolygonWinding.rotate_val i).symm))
  let start := pickMinimumX Q (List.finRange L.size) ⟨0,by omega⟩
  let read := prepareMonotonePiece Q (finRotate L.size) start.out
  obtain ⟨hMin,hStartCost⟩ := pickMinimumX_verified Q (List.finRange L.size) ⟨0,by omega⟩
  have hStrict (a : Fin L.size) (ha : a ≠ start.out) : (Q.pt start.out).1 < (Q.pt a).1 :=
    lt_of_le_of_ne (hMin a (List.mem_cons_of_mem _ (List.mem_finRange a))) (fun h => ha (hHorizontal h).symm)
  obtain ⟨⟨piece,hRead,hPiece⟩,hReadCost⟩ := prepareMonotonePiece_verified modelQ.boundary hCycle modelQ.left
    modelQ.compact modelQ.exterior hGeneral hHorizontal hNoSplit hNoMerge start.out hStrict
  have hRead' : read.out = some piece := by simpa only [read,hNext] using hRead
  let faces := piece.triangulate Q
  let lifted := liftLocalMesh L.labelEmbedding faces.out
  have hLocal := hPiece.verified hGeneral hHorizontal
  have hSize : faces.out.length = L.size-2 :=
    (rawTrianglesOf faces.out).faces_eq_polygon_size modelQ hn hGeneral hHorizontal
      hLocal.raw_clockwise hLocal.raw_conforming hLocal.raw_cover
  obtain ⟨hCover,hLiftedSize,hLiftCost⟩ := liftLocalMesh_verified hLocal
  obtain ⟨hCount,hFaceCost⟩ := MonotoneTriangulation.run_count_and_steps Q piece.left piece.right piece.lower piece.upper
  have hOut : (L.triangulateMonotone P hn).out = lifted.out := by
    simp only [PolygonLoop.triangulateMonotone,Q,start,read] at hRead' ⊢
    rw [hRead']
  refine ⟨hOut.symm ▸ hCover,(congrArg List.length hOut).trans (hLiftedSize.trans hSize),?_⟩
  have hCost : (L.triangulateMonotone P hn).steps =
      16*L.size+start.steps+read.steps+faces.steps+lifted.steps+16 := by
    simp only [PolygonLoop.triangulateMonotone,Q,start,read] at hRead' ⊢
    rw [hRead']
  rw [hCost]
  simp only [List.length_finRange] at hStartCost
  change start.steps = _ at hStartCost
  rw [hNext] at hReadCost
  change read.steps ≤ _ at hReadCost
  change faces.out.length = piece.lower.length+piece.upper.length at hCount
  change faces.steps ≤ 132*(piece.lower.length+piece.upper.length)+36 at hFaceCost
  rw [← hCount,hSize] at hFaceCost
  change lifted.steps = 16*faces.out.length+4 at hLiftCost
  rw [hSize] at hLiftCost
  omega

end

end ConvexLean.PolygonVisibility
