import ConvexLean.AreaConformGrouping

/-! Give a stable index to the three directed sides of every mesh triangle. -/
namespace ConvexLean.AreaPointLocation

open Cost (Counted)

noncomputable section

def alignMeshSides (triangles : List Triangle) : Counted (Array (Σ line, AlignedSide line)) :=
  let scans := triangles.map alignTriangle
  ⟨(scans.flatMap (fun row => row.out)).toArray, (scans.map (fun row => row.steps + 24)).sum + 4⟩

theorem alignMeshSides_size (triangles : List Triangle) : (alignMeshSides triangles).out.size = 3 * triangles.length := by
  induction triangles with
  | nil => rfl
  | cons T rest ih =>
    change ((alignTriangle T).out ++ (rest.map alignTriangle).flatMap (fun row => row.out)).toArray.size = _
    simp only [List.size_toArray, List.length_append, List.length_cons]
    have hT : (alignTriangle T).out.length = 3 := rfl
    change ((rest.map alignTriangle).flatMap (fun row => row.out)).toArray.size = _ at ih
    rw [List.size_toArray] at ih
    omega

theorem alignMeshSides_steps (triangles : List Triangle) : (alignMeshSides triangles).steps ≤ 92 * triangles.length + 4 := by
  induction triangles with
  | nil => decide
  | cons T rest ih =>
    have hT := alignTriangle_steps T
    change (alignTriangle T).steps + 24 + ((rest.map alignTriangle).map (fun row => row.steps + 24)).sum + 4 ≤ _
    change ((rest.map alignTriangle).map (fun row => row.steps + 24)).sum + 4 ≤ _ at ih
    simp only [List.length_cons]
    omega

def startEndpoint (side : Σ line, AlignedSide line) (index : ℕ) : SideEndpoint :=
  ⟨side.1, side.2.start, index, true⟩

def finishEndpoint (side : Σ line, AlignedSide line) (index : ℕ) : SideEndpoint :=
  ⟨side.1, side.2.finish, index, false⟩

def emitSideEndpoints (sides : Array (Σ line, AlignedSide line)) : Counted (List SideEndpoint) :=
  let out := (List.finRange sides.size).flatMap fun i =>
    [startEndpoint sides[i.val] i.val, finishEndpoint sides[i.val] i.val]
  ⟨out, 20 * sides.size + 4⟩

theorem emitSideEndpoints_mem (sides : Array (Σ line, AlignedSide line)) (e : SideEndpoint) :
    e ∈ (emitSideEndpoints sides).out ↔
      ∃ i : Fin sides.size, e = startEndpoint sides[i.val] i.val ∨ e = finishEndpoint sides[i.val] i.val := by
  simp only [emitSideEndpoints, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.mem_nil_iff,
    or_false]

theorem emitSideEndpoints_length (sides : Array (Σ line, AlignedSide line)) :
    (emitSideEndpoints sides).out.length = 2 * sides.size := by
  simp [emitSideEndpoints, List.length_flatMap, List.map_const', List.sum_replicate_nat, Nat.mul_comm]

def prepareMeshEndpoints (triangles : List Triangle) : Counted
    (Array (Σ line, AlignedSide line) × List (List (List SideEndpoint))) :=
  let aligned := alignMeshSides triangles
  let ends := emitSideEndpoints aligned.out
  let grouped := groupSideEndpoints ends.out
  ⟨(aligned.out, grouped.out), aligned.steps + ends.steps + grouped.steps + 4⟩

theorem prepareMeshEndpoints_verified (triangles : List Triangle) :
    let r := prepareMeshEndpoints triangles
    r.out.1.size = 3 * triangles.length ∧
    (r.out.2.flatMap List.flatten).Perm (emitSideEndpoints r.out.1).out ∧
    Directions.Grouped (fun e : SideEndpoint => e.line.key) (r.out.2.map List.flatten) ∧
    ∀ row ∈ r.out.2, Directions.Grouped SideEndpoint.parameter row := by
  exact ⟨alignMeshSides_size triangles, groupSideEndpoints_verified (emitSideEndpoints (alignMeshSides triangles).out).out⟩

theorem prepareMeshEndpoints_steps (triangles : List Triangle) :
    let r := prepareMeshEndpoints triangles
    let a := triangles.length
    r.steps ≤ 128 * ((6 * a).log2 + 2) * max 1 (6 * a) + 344 * a + 24 := by
  let aligned := alignMeshSides triangles
  let ends := emitSideEndpoints aligned.out
  let grouped := groupSideEndpoints ends.out
  have hs : aligned.out.size = 3 * triangles.length := alignMeshSides_size triangles
  have hl : ends.out.length = 6 * triangles.length := by
    rw [show ends.out.length = 2 * aligned.out.size from emitSideEndpoints_length _, hs]
    ring
  have hAlign := alignMeshSides_steps triangles
  change aligned.steps ≤ _ at hAlign
  have hGroup := groupSideEndpoints_steps ends.out
  change grouped.steps ≤ _ at hGroup
  rw [hl] at hGroup
  change aligned.steps + (20 * aligned.out.size + 4) + grouped.steps + 4 ≤ _
  rw [hs]
  omega

end
end ConvexLean.AreaPointLocation
