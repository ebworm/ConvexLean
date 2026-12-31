import ConvexLean.PolygonLocalMonotoneTriangulation

/-! Compact monotone loops are triangulated independently, then their
original-label faces are assembled once into a conforming polygon mesh. -/

namespace ConvexLean.PolygonVisibility

open Cost (Counted)
open ParentJournal FunnelTraversal
open scoped Topology
noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

structure LocalMonotoneLoop (n : ℕ) where
  loop : PolygonLoop n
  minimum : 3 ≤ loop.size

def LocalMonotoneLoop.mass (L : LocalMonotoneLoop n) : ℕ := L.loop.size-2

def LocalMonotoneLoop.Certified (P : Input n) (L : LocalMonotoneLoop n) (R : Set Point) : Prop :=
  ∃ model : LoopRegion (L.loop.localInput P) R,
    (∀ v, monotoneVertexKind (L.loop.localInput P) model.boundary.next v ≠ .split) ∧
    (∀ v, monotoneVertexKind (L.loop.localInput P) model.boundary.next v ≠ .merge)

inductive LocalMonotonePartition (P : Input n) : List (LocalMonotoneLoop n) → Set Point → Prop
  | nil : LocalMonotonePartition P [] ∅
  | cons {L : LocalMonotoneLoop n} {rest : List (LocalMonotoneLoop n)} {A B : Set Point}
      (head : L.Certified P A) (tail : LocalMonotonePartition P rest B)
      (disjoint : Disjoint (interior A) (interior B)) : LocalMonotonePartition P (L :: rest) (A ∪ B)

def triangulateLocalMonotoneLoops (P : Input n) : List (LocalMonotoneLoop n) → Counted (List (BoundaryTriangle n))
  | [] => ⟨[],4⟩
  | L :: rest =>
    let a := L.loop.triangulateMonotone P L.minimum
    let b := triangulateLocalMonotoneLoops P rest
    ⟨a.out ++ b.out,a.steps+b.steps+12*a.out.length+16⟩

private theorem loop_sizes_le_three_mass (loops : List (LocalMonotoneLoop n)) :
    (loops.map fun L => L.loop.size).sum ≤ 3*(loops.map LocalMonotoneLoop.mass).sum := by
  induction loops with
  | nil => simp
  | cons L ls ih =>
    have hMin := L.minimum
    simp only [List.map_cons,List.sum_cons,LocalMonotoneLoop.mass] at ih ⊢
    omega

theorem triangulateLocalMonotoneLoops_verified {loops : List (LocalMonotoneLoop n)}
    (hPart : LocalMonotonePartition P loops R) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) :
    let result := triangulateLocalMonotoneLoops P loops
    BoundaryMesh P R result.out ∧ result.out.length = (loops.map LocalMonotoneLoop.mass).sum ∧
      result.steps ≤ 294*(loops.map fun L => L.loop.size).sum+4 := by
  induction hPart with
  | nil =>
    refine ⟨⟨?_,by simp [triangulateLocalMonotoneLoops],by simp [triangulateLocalMonotoneLoops]⟩,rfl,by simp [triangulateLocalMonotoneLoops]⟩
    ext x
    simp [triangulateLocalMonotoneLoops,triangleUnion]
  | @cons L ls A B head tail hDisjoint ih =>
    obtain ⟨model,hNoSplit,hNoMerge⟩ := head
    obtain ⟨hHead,hHeadCount,hHeadCost⟩ := L.loop.triangulateMonotone_verified L.minimum model hGP hX hNoSplit hNoMerge
    obtain ⟨hCover,hTailCount,hTailCost⟩ := ih
    refine ⟨hHead.append hCover hDisjoint,?_,?_⟩
    · simp only [triangulateLocalMonotoneLoops,List.length_append,List.map_cons,List.sum_cons,
        LocalMonotoneLoop.mass,hHeadCount,hTailCount]
    · have hMin := L.minimum
      simp only [triangulateLocalMonotoneLoops,List.map_cons,List.sum_cons,hHeadCount]
      omega

def prepareLocalMonotoneMesh (P : Input n) (loops : List (LocalMonotoneLoop n)) :
    Counted (Σ faces : ℕ, RawTriangles n faces) :=
  let result := triangulateLocalMonotoneLoops P loops
  ⟨⟨result.out.length,rawTrianglesOf result.out⟩,result.steps+16*result.out.length+12⟩

theorem prepareLocalMonotoneMesh_verified [NeZero n] (model : LoopRegion P R) (hn : 3 ≤ n)
    {loops : List (LocalMonotoneLoop n)} (hPart : LocalMonotonePartition P loops R)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1) :
    let result := prepareLocalMonotoneMesh P loops
    let raw := result.out.2
    result.out.1 = n-2 ∧ raw.Conforming P ∧ (⋃ i, raw.faceRegion P i) = R ∧
      (∀ i, raw.faceTurn P i < 0) ∧ result.steps ≤ 898*n+16 := by
  let result := triangulateLocalMonotoneLoops P loops
  let raw := rawTrianglesOf result.out
  obtain ⟨hMesh,hCount,hCost⟩ := triangulateLocalMonotoneLoops_verified hPart hGP hX
  have hFaces : result.out.length = n-2 :=
    raw.faces_eq_polygon_size model hn hGP hX hMesh.raw_clockwise hMesh.raw_conforming hMesh.raw_cover
  refine ⟨hFaces,hMesh.raw_conforming,hMesh.raw_cover,hMesh.raw_clockwise,?_⟩
  change result.out.length = _ at hCount
  change result.steps ≤ _ at hCost
  change result.steps+16*result.out.length+12 ≤ _
  have hMass := loop_sizes_le_three_mass loops
  omega

end

end ConvexLean.PolygonVisibility
