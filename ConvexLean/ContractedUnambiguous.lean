import ConvexLean.CutDAGAdapter
import ConvexLean.EmptyDagCount

/-! Indexing and removing short stopping arcs preserve unambiguity of the
contracted clique-prefix representation. -/

namespace ConvexLean.CutDAGAdapter

open CliquePrefix PathRepresentation

variable {m n N : Nat} {G : OrderedGraph (Fin n)}

private theorem forgetStop {g : Groups G} {u v : Node n} {xs : List (Node n)}
    (h : Walk (PolygonStep g) u v xs) : Walk (Step g) u v xs := by
  induction h with
  | nil => exact .nil _
  | cons he _ ih => exact .cons he.1 ih

theorem anchorOfContracted_unambiguous (P : Input N) (p : Fin N) (g : Groups G) (hX : G.Capped)
    (order : Fin m ≃ Node n) (hOrder : ∀ {a b}, PolygonStep g a b → order.symm a < order.symm b)
    (verts : Fin n ≃ Projection.RightVertex P p)
    (hLanguage : ∀ word : List (Fin n), G.Clique word ↔ Projection.TerrainClique (word.map verts)) :
    (anchorOfContracted P p g hX order hOrder verts hLanguage).Unambiguous := by
  intro xs ys hx hy he
  change Walk (indexed g order hOrder).Arc (order.symm Node.source) (order.symm Node.sink) xs at hx
  change Walk (indexed g order hOrder).Arc (order.symm Node.source) (order.symm Node.sink) ys at hy
  have hPathX : Walk (Step g) Node.source Node.sink (xs.map order) :=
    forgetStop (by simpa using walk_from_index hx)
  have hPathY : Walk (Step g) Node.source Node.sink (ys.map order) :=
    forgetStop (by simpa using walk_from_index hy)
  change (order.symm Node.source :: xs).filterMap (fun a => (Node.label (order a)).map verts) =
    (order.symm Node.source :: ys).filterMap (fun a => (Node.label (order a)).map verts) at he
  rw [indexed_read g order verts xs, indexed_read g order verts ys] at he
  have hWords : (dag g).read (xs.map order) = (dag g).read (ys.map order) := by
    simpa [List.map_map, Function.comp_def] using congrArg (List.map verts.symm) he
  have hNodes := CliquePrefix.unambiguous g hX (xs.map order) (ys.map order) hPathX hPathY hWords
  exact (List.map_injective_iff.mpr order.injective) hNodes

theorem prepareAnchorDense_unambiguous (P : Input N) (p : Fin N) (hGP : Projection.GeneralPosition P) :
    (prepareAnchorDense P p hGP).Unambiguous := by
  unfold prepareAnchorDense prepareAnchor
  apply anchorOfContracted_unambiguous
  intro a b h
  exact nodeCode_advances (singletonPorts (rankedTerrain P p hGP)).groups h

end ConvexLean.CutDAGAdapter
