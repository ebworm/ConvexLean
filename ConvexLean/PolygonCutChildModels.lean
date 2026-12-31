import ConvexLean.PolygonCutNormalization
import ConvexLean.PolygonCutLoopRegion
import ConvexLean.PolygonTraceExterior

/-! The counted diagonal selection returns recursive polygon models for
both of its exact boundary lists. -/

namespace ConvexLean.PolygonVisibility

open scoped Topology
open ParentJournal (BoundaryOrder advance)
open PolygonWinding (VertexCycle)

noncomputable section

variable {n : ℕ}

structure LoopRegion (Q : Input n) (R : Set Point) where
  sides : PolygonSides Q R
  boundary : sides.CyclicBoundary
  order : (boundary.next : Fin n → Fin n) = advance
  left : sides.LeftNeighborhood
  compact : IsCompact R
  exterior : IsPreconnected Rᶜ

def LoopRegion.transport {k : ℕ} {Q : Input n} {T : Input k} {R : Set Point}
    (model : LoopRegion Q R) (hLen : n = k) (hCoord : ∀ i : Fin n, Q.pt i = T.pt (Fin.cast hLen i)) :
    LoopRegion T R := by
  subst k
  have h : Q = T := by
    cases Q with
    | mk p hP =>
      cases T with
      | mk q hQ =>
        have he : p = q := funext hCoord
        subst q
        rfl
  exact h ▸ model

def PolygonWinding.VertexCycle.loopRegion (V : VertexCycle n) (P : Input n)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun j => (P.pt j).1)
    (hIso : V.trace.Isolated P) (hOri : V.trace.Oriented P) :
    LoopRegion (V.toLoop.localInput P) (V.trace.filled P) where
  sides := V.polygonSides P hX hIso hOri
  boundary := V.polygonBoundary P hX hIso hOri
  order := by
    funext i
    apply Fin.ext
    exact PolygonWinding.rotate_val i
  left := V.polygonSides_left P hX hIso hOri
  compact := V.trace.filled_compact hX
  exterior := V.trace.exterior_preconnected_of_oriented_cycle V.simple V.length rfl hGP hX hIso hOri

private theorem splitBoundaryList_map {α β : Type*} (f : α → β) (xs : List α) (lo hi : ℕ) :
    (splitBoundaryList (xs.map f) lo hi).out =
      ((splitBoundaryList xs lo hi).out.1.map f,(splitBoundaryList xs lo hi).out.2.map f) := by
  simp only [splitBoundaryList,List.map_drop,List.map_take,List.map_append]

private theorem PolygonLoop.vertices_eq_map_local (L : PolygonLoop n) :
    L.vertices = (List.ofFn (id : Fin L.size → Fin L.size)).map L.index.get := by
  apply List.ext_getElem
  · simp only [List.length_map,List.length_ofFn]
  · intro i hi hj
    rw [List.getElem_map,List.getElem_ofFn]
    exact (L.index_get ⟨i,hi⟩).symm

def PolygonLoop.rebaseChild (L child : PolygonLoop n) (P : Input n)
    (V : VertexCycle L.size) (hLabels : child.vertices = V.labels.map L.index.get)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun j => (P.pt j).1)
    (hIso : V.trace.Isolated (L.localInput P)) (hOri : V.trace.Oriented (L.localInput P)) :
    LoopRegion (child.localInput P) (V.trace.filled (L.localInput P)) := by
  have hLen : V.toLoop.size = child.size := by
    change V.labels.length = child.vertices.length
    rw [hLabels,List.length_map]
  apply (V.loopRegion (L.localInput P) (L.localInput_general P hGP)
    (hX.comp L.index_injective) hIso hOri).transport hLen
  intro i
  rw [V.local_pt]
  change P.pt (L.index.get (V.localLabel i)) = P.pt (child.index.get (Fin.cast hLen i))
  rw [child.index_get]
  apply congrArg P.pt
  have hRead := congrArg (fun xs : List (Fin n) => xs[i.val]?) hLabels
  have hV : i.val < V.labels.length := i.isLt
  have hChild : i.val < child.vertices.length := i.isLt.trans_eq hLen
  have hMap : i.val < (V.labels.map L.index.get).length := by simpa only [List.length_map] using hV
  simpa only [Fin.val_cast,List.getElem?_eq_getElem hChild,List.getElem?_eq_getElem hMap,
    List.getElem_map,Option.some.injEq] using hRead.symm

theorem PolygonLoop.split_regions_verified (L : PolygonLoop n) (P : Input n) (hn : 3 < L.size)
    {R : Set Point} (model : LoopRegion (L.localInput P) R)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun j => (P.pt j).1) :
    ∃ (cut : L.Cut) (first second : Set Point),
      (L.split P hn).out = some cut ∧ first ∪ second = R ∧
      Disjoint (interior first) (interior second) ∧
      Nonempty (LoopRegion (cut.left.localInput P) first) ∧
      Nonempty (LoopRegion (cut.right.localInput P) second) := by
  obtain ⟨cut,hRun,hRank,hF,hB,hStrict⟩ := L.split_verified P hn model.boundary model.order
    model.left hGP model.compact hX
  let _ : NeZero L.size := ⟨by omega⟩
  let C := BoundaryOrder.ofEnumeration (Equiv.refl (Fin L.size)) (by omega)
  have hNext (i : Fin L.size) : C.next i = model.boundary.next i := (congrFun model.order i).symm
  have hGP' := L.localInput_general P hGP
  have hX' := hX.comp L.index_injective
  obtain ⟨hThree,A,D,hPair,_,_,_,_,hRegions⟩ := PolygonWinding.normalized_diagonal_regions_verified
    model.boundary C hNext model.left model.compact model.exterior hGP' hX' hRank.ne hF hB hStrict
  have hRaw : (A.labels,D.labels) =
      (splitBoundaryList (List.ofFn (id : Fin L.size → Fin L.size)) cut.lower.val cut.upper.val).out :=
    hPair.trans (PolygonWinding.normalized_identity_split hThree cut.lower cut.upper hRank.le)
  have hLists : (cut.left.vertices,cut.right.vertices) = (A.labels.map L.index.get,D.labels.map L.index.get) := by
    rw [cut.parts,L.vertices_eq_map_local,splitBoundaryList_map]
    exact congrArg (fun arcs : List (Fin L.size) × List (Fin L.size) =>
      (arcs.1.map L.index.get,arcs.2.map L.index.get)) hRaw.symm
  exact ⟨cut,A.trace.filled (L.localInput P),D.trace.filled (L.localInput P),hRun,hRegions.exact_union,
    hRegions.interiors_disjoint,
    ⟨L.rebaseChild cut.left P A (congrArg Prod.fst hLists) hGP hX hRegions.first_isolated hRegions.first_oriented⟩,
    ⟨L.rebaseChild cut.right P D (congrArg Prod.snd hLists) hGP hX hRegions.second_isolated hRegions.second_oriented⟩⟩

end

end ConvexLean.PolygonVisibility
