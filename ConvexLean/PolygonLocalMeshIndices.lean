import ConvexLean.PolygonTriangulationRun

/-! A polygonal piece can use only its own vertices and lift the resulting
triangles back to the original vertex labels without changing geometry. -/

namespace ConvexLean

variable {k n : ℕ}

def Input.onEmbedding (P : Input n) (embed : Fin k ↪ Fin n) : Input k :=
  ⟨P.pt ∘ embed, P.distinct.comp embed.injective⟩

@[simp] theorem Input.onEmbedding_pt (P : Input n) (embed : Fin k ↪ Fin n) (i : Fin k) :
    (P.onEmbedding embed).pt i = P.pt (embed i) := rfl

theorem Projection.GeneralPosition.onEmbedding {P : Input n} (h : Projection.GeneralPosition P)
    (embed : Fin k ↪ Fin n) : Projection.GeneralPosition (P.onEmbedding embed) := by
  intro a b c hab hac hbc
  exact h (embed a) (embed b) (embed c) (fun he => hab (embed.injective he))
    (fun he => hac (embed.injective he)) (fun he => hbc (embed.injective he))

theorem Input.horizontal_onEmbedding {P : Input n} (h : Function.Injective fun i => (P.pt i).1)
    (embed : Fin k ↪ Fin n) : Function.Injective fun i => ((P.onEmbedding embed).pt i).1 := h.comp embed.injective

namespace PolygonVisibility

open Cost (Counted)

def BoundaryTriangle.liftIndices (embed : Fin k ↪ Fin n) (t : BoundaryTriangle k) : BoundaryTriangle n :=
  Vector.ofFn fun i => embed (t.get i)

@[simp] theorem BoundaryTriangle.liftIndices_get (embed : Fin k ↪ Fin n) (t : BoundaryTriangle k) (i : Fin 3) :
    (t.liftIndices embed).get i = embed (t.get i) := by
  change (Vector.ofFn (fun j : Fin 3 => embed (t.get j)))[i.val] = embed (t.get i)
  simp only [Vector.getElem_ofFn]

@[simp] theorem BoundaryTriangle.liftIndices_region (P : Input n) (embed : Fin k ↪ Fin n) (t : BoundaryTriangle k) :
    (t.liftIndices embed).region P = t.region (P.onEmbedding embed) := by
  simp [BoundaryTriangle.region]

@[simp] theorem BoundaryTriangle.liftIndices_clockwise (P : Input n) (embed : Fin k ↪ Fin n) (t : BoundaryTriangle k) :
    (t.liftIndices embed).clockwise P ↔ t.clockwise (P.onEmbedding embed) := by
  simp [BoundaryTriangle.clockwise]

theorem BoundaryMesh.liftIndices {P : Input n} {embed : Fin k ↪ Fin n} {R : Set Point}
    {triangles : List (BoundaryTriangle k)} (h : BoundaryMesh (P.onEmbedding embed) R triangles) :
    BoundaryMesh P R (triangles.map (BoundaryTriangle.liftIndices embed)) := by
  refine ⟨?_,?_,?_⟩
  · rw [← h.cover]
    ext point
    simp only [triangleUnion,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨triangle,hTriangle,hPoint⟩
      obtain ⟨original,hOriginal,rfl⟩ := List.mem_map.mp hTriangle
      exact ⟨original,hOriginal,by simpa only [BoundaryTriangle.liftIndices_region] using hPoint⟩
    · rintro ⟨triangle,hTriangle,hPoint⟩
      exact ⟨triangle.liftIndices embed,List.mem_map.mpr ⟨triangle,hTriangle,rfl⟩,
        by simpa only [BoundaryTriangle.liftIndices_region] using hPoint⟩
  · intro triangle hTriangle
    obtain ⟨original,hOriginal,rfl⟩ := List.mem_map.mp hTriangle
    exact (BoundaryTriangle.liftIndices_clockwise P embed original).mpr (h.clockwise original hOriginal)
  · rw [List.pairwise_map]
    simpa only [BoundaryTriangle.liftIndices_region] using h.disjoint

def liftLocalMesh (embed : Fin k ↪ Fin n) (triangles : List (BoundaryTriangle k)) : Counted (List (BoundaryTriangle n)) :=
  ⟨triangles.map (BoundaryTriangle.liftIndices embed), 16*triangles.length+4⟩

theorem liftLocalMesh_verified {P : Input n} {embed : Fin k ↪ Fin n} {R : Set Point}
    {triangles : List (BoundaryTriangle k)} (h : BoundaryMesh (P.onEmbedding embed) R triangles) :
    let result := liftLocalMesh embed triangles
    BoundaryMesh P R result.out ∧ result.out.length = triangles.length ∧ result.steps = 16*triangles.length+4 :=
  ⟨h.liftIndices,List.length_map _,rfl⟩

end PolygonVisibility
end ConvexLean
