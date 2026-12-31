import ConvexLean.EmptySparseWordTerrain

/-! The sorted integer vertex array determines the fixed-size terrain.
The real terrain is used only to verify the descriptors and their order. -/

namespace ConvexLean.EmptySparseWords

open Cost (Counted)
open GeometricWordSize Projection RaySearch

variable {n : ℕ} {Q : Input n} {p : Fin n}

structure SizedWordTerrain (P : Input n) (p : Fin n) (hGP : GeneralPosition P) where
  data : SizedRayTerrain P p
  ids : Array (Fin n)
  size_eq : data.size = ids.size
  read_eq : ∀ i : Fin data.size, (data.vertices i).val = ids[i.val]'(size_eq ▸ i.isLt)
  descriptor_eq : data = (prepareSizedRayTerrain P p hGP).out

def SizedWordTerrain.read {hGP : GeneralPosition Q} (W : SizedWordTerrain Q p hGP)
    (i : Fin W.data.size) : Fin n := W.ids[i.val]'(W.size_eq ▸ i.isLt)

private theorem descriptor_ext (a b : SizedRayTerrain Q p) (hSize : a.size = b.size)
    (hPoints : ∀ i, a.terrain.pt i = b.terrain.pt (Fin.cast hSize i))
    (hVertices : ∀ i, a.vertices i = b.vertices (Fin.cast hSize i)) : a = b := by
  rcases a with ⟨ak, aT, aV, aX, aC⟩
  rcases b with ⟨bk, bT, bV, bX, bC⟩
  change ak = bk at hSize
  subst bk
  have hT : aT = bT := by
    cases aT
    cases bT
    congr
    exact funext hPoints
  have hV : aV = bV := Equiv.ext hVertices
  subst bT
  subst bV
  rfl

private theorem reference_vertices (P : Input n) (p : Fin n) (hGP : GeneralPosition P)
    (i : Fin (prepareSizedRayTerrain P p hGP).out.size) :
    ((prepareSizedRayTerrain P p hGP).out.vertices i).val =
      (((EmptyDenseSolve.sortTerrain P p).out.map Subtype.val)[i.val]?).getD p := by
  let real := (EmptyDenseSolve.sortTerrain P p).out
  have hi : i.val < real.length := i.isLt
  change (real.toArray[i.val]'i.isLt).val = ((real.map Subtype.val)[i.val]?).getD p
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
  rfl

set_option maxHeartbeats 1000000 in
noncomputable def prepareSizedWordTerrain (P : Input n) (d : Coordinates n) (hd : d.Realizes P)
    (p : Fin n) (hGP : GeneralPosition (sheared P)) :
    Counted (SizedWordTerrain (sheared P) p hGP) := by
  let Q := sheared P
  let order := sortTerrainWord d p
  let values := order.out.toArray
  let ref := (prepareSizedRayTerrain Q p hGP).out
  have hOrder := sortTerrainWord_out P d hd p hGP
  have hSize : values.size = ref.size := by
    change order.out.toArray.size = (EmptyDenseSolve.sortTerrain Q p).out.toArray.size
    change order.out = (EmptyDenseSolve.sortTerrain Q p).out.map Subtype.val at hOrder
    simp only [List.size_toArray, hOrder, List.length_map]
  let rank : Fin values.size ≃ Fin ref.size := finCongr hSize
  let read (i : Fin values.size) : Fin n := values[i.val]'i.isLt
  have hRead (i : Fin values.size) : read i = (ref.vertices (rank i)).val := by
    have hi : i.val < order.out.length := i.isLt
    have hLookup := congrArg (fun xs : List (Fin n) => (xs[i.val]?).getD p) hOrder
    rw [show (ref.vertices (rank i)).val =
      (((EmptyDenseSolve.sortTerrain Q p).out.map Subtype.val)[i.val]?).getD p from
        reference_vertices Q p hGP (rank i)]
    change order.out[i.val]'hi = _
    rw [← hLookup, List.getElem?_eq_getElem hi]
    rfl
  have hNodup : order.out.Nodup := by
    change order.out = (EmptyDenseSolve.sortTerrain Q p).out.map Subtype.val at hOrder
    rw [hOrder]
    exact ((Cost.sort_perm (EmptyDenseSolve.terrainLE Q p) 32 (EmptyDenseSolve.rightward Q p)).nodup_iff.mpr
      (EmptyDenseSolve.rightward_nodup Q p)).map Subtype.val_injective
  have hMem (v : RightVertex Q p) : v.val ∈ order.out := by
    obtain ⟨i, hi⟩ := (rank.trans ref.vertices).surjective v
    have he : read i = v.val := (hRead i).trans (congrArg Subtype.val hi)
    rw [← he]
    exact List.getElem_mem (show i.val < order.out.length from i.isLt)
  let verts : Fin values.size ≃ RightVertex Q p :=
    ⟨fun i => ⟨read i, (hRead i).symm ▸ (ref.vertices (rank i)).property⟩,
      fun v => ⟨order.out.idxOf v.val, List.idxOf_lt_length_of_mem (hMem v)⟩,
      fun i => by
        apply Fin.ext
        have hi : i.val < order.out.length := i.isLt
        change order.out.idxOf (order.out[i.val]'hi) = i.val
        exact hNodup.idxOf_getElem i.val hi,
      fun v => by
        apply Subtype.ext
        exact List.getElem_idxOf (List.idxOf_lt_length_of_mem (hMem v))⟩
  have hVert (i : Fin values.size) : verts i = ref.vertices (rank i) := Subtype.ext (hRead i)
  let point (i : Fin values.size) := (terrainFormula false p (read i)).value d
  have hPoint (i : Fin values.size) : point i = ref.terrain.pt (rank i) := by
    rw [show ref.terrain.pt (rank i) = terrainPoint Q p (ref.vertices (rank i)) from
      sizedTerrain_point Q p hGP (rank i)]
    change (projected p (read i)).value d = terrainPoint Q p (ref.vertices (rank i))
    rw [projected_value d P hd, hRead i]
    rfl
  let T : Terrain (Fin values.size) := ⟨point, fun {i j} h => by
    change (point i).1 < (point j).1
    rw [hPoint, hPoint]
    exact ref.terrain.x_strict h⟩
  have hEdge (i j : Fin values.size) : T.visibilityGraph.edge i j ↔
      ref.terrain.visibilityGraph.edge (rank i) (rank j) := by
    change T.Visible i j ↔ ref.terrain.Visible (rank i) (rank j)
    rw [Terrain.visible_iff_chord, Terrain.visible_iff_chord]
    constructor
    · rintro ⟨hLt, hBetween⟩
      refine ⟨hLt, ?_⟩
      intro z hi hj
      obtain ⟨z, rfl⟩ := rank.surjective z
      simpa only [T, hPoint] using hBetween z hi hj
    · rintro ⟨hLt, hBetween⟩
      refine ⟨hLt, ?_⟩
      intro z hi hj
      simpa only [T, hPoint] using hBetween (rank z) hi hj
  let data : SizedRayTerrain Q p :=
    ⟨values.size, T, verts,
      (fun a b c e hab hbc hce hac hbe =>
        (hEdge a e).mpr (ref.capped hab hbc hce ((hEdge a c).mp hac) ((hEdge b e).mp hbe))),
      fun word => by
        have he : T.visibilityGraph.Clique word ↔ ref.terrain.visibilityGraph.Clique (word.map rank) := by
          unfold OrderedGraph.Clique
          rw [List.pairwise_map]
          exact List.Pairwise.iff hEdge
        have hMap : word.map verts = (word.map rank).map ref.vertices := by
          rw [List.map_map]
          exact List.map_congr_left (fun i _ => hVert i)
        rw [he, ref.cliques, hMap]⟩
  exact ⟨⟨data, values, rfl, fun _ => rfl, descriptor_ext data ref hSize hPoint hVert⟩,
    order.steps + 16 * order.out.length + 16⟩

theorem prepareSizedWordTerrain_out (P : Input n) (d : Coordinates n) (hd : d.Realizes P)
    (p : Fin n) (hGP : GeneralPosition (sheared P)) :
    (prepareSizedWordTerrain P d hd p hGP).out.data = (prepareSizedRayTerrain (sheared P) p hGP).out :=
  (prepareSizedWordTerrain P d hd p hGP).out.descriptor_eq

theorem prepareSizedWordTerrain_ids (P : Input n) (d : Coordinates n) (hd : d.Realizes P)
    (p : Fin n) (hGP : GeneralPosition (sheared P)) :
    (prepareSizedWordTerrain P d hd p hGP).out.ids = (sortTerrainWord d p).out.toArray := rfl

theorem prepareSizedWordTerrain_realizes (P : Input n) (d : Coordinates n) (hd : d.Realizes P)
    (p : Fin n) (hGP : GeneralPosition (sheared P)) :
    let W := (prepareSizedWordTerrain P d hd p hGP).out
    TerrainRealizes W.data.terrain d false p W.read := fun _ => rfl

theorem prepareSizedWordTerrain_steps (P : Input n) (d : Coordinates n) (hd : d.Realizes P)
    (p : Fin n) (hGP : GeneralPosition (sheared P)) :
    (prepareSizedWordTerrain P d hd p hGP).steps ≤ 2359452 * ((n+1)*(n.log2+2)) := by
  let K := (n+1)*(n.log2+2)
  have hN : n+1 ≤ K := Nat.le_mul_of_pos_right _ (by omega)
  have hs := sortTerrainWord_steps d p
  have hLen : (sortTerrainWord d p).out.length ≤ n := by
    rw [sortTerrainWord_out P d hd p hGP, List.length_map]
    change (prepareSizedRayTerrain (sheared P) p hGP).out.size ≤ n
    exact (prepareSizedRayTerrain_size (sheared P) p hGP).trans_le (rightVertex_card_le _ _)
  change (sortTerrainWord d p).steps + 16 * (sortTerrainWord d p).out.length + 16 ≤ 2359452*K
  omega

end ConvexLean.EmptySparseWords
