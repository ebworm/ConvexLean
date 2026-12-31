import ConvexLean.RayTerrainInput

/-! The terrain's runtime cardinality comes from the prepared point array. -/
namespace ConvexLean.Projection

open Cost (Counted)
open CutDAGAdapter RaySearch

variable {n : ℕ}

structure SizedRayTerrain (P : Input n) (p : Fin n) where
  size : ℕ
  terrain : Terrain (Fin size)
  vertices : Fin size ≃ RightVertex P p
  capped : terrain.visibilityGraph.Capped
  cliques : ∀ word : List (Fin size), terrain.visibilityGraph.Clique word ↔
    TerrainClique (word.map vertices)

theorem terrainPointTable_size (P : Input n) (p : Fin n) (hGP : GeneralPosition P) :
    (terrainPointTable P p).out.size = Nat.card (RightVertex P p) := by
  simp [terrainPointTable,EmptyDenseSolve.sortTerrain_eq P p hGP]

theorem rightVertex_card_le (P : Input n) (p : Fin n) : Nat.card (RightVertex P p) ≤ n := by
  classical
  letI := Fintype.ofFinite (RightVertex P p)
  rw [Nat.card_eq_fintype_card]
  simpa using Fintype.card_le_of_injective Subtype.val
    (Subtype.val_injective : Function.Injective (Subtype.val : RightVertex P p → Fin n))

noncomputable def prepareSizedRayTerrain (P : Input n) (p : Fin n) (hGP : GeneralPosition P) :
    Counted (SizedRayTerrain P p) := by
  let ordered := EmptyDenseSolve.sortTerrain P p
  let values := ordered.out.toArray
  let coords := (ordered.out.map (terrainPoint P p)).toArray
  let k := values.size
  have hSize : k = Nat.card (RightVertex P p) := by
    simp [k,values,ordered,EmptyDenseSolve.sortTerrain_eq P p hGP]
  let rank : Fin k ≃ Fin (Nat.card (RightVertex P p)) :=
    ⟨fun i => ⟨i.val,hSize ▸ i.isLt⟩,fun i => ⟨i.val,hSize.symm ▸ i.isLt⟩,
      fun _ => Fin.ext rfl,fun _ => Fin.ext rfl⟩
  let read (i : Fin k) := values[i.val]'i.isLt
  let specified := rank.trans (terrainIndex P p hGP).toEquiv
  have hRead (i : Fin k) : read i = specified i := by
    change ordered.out.toArray[i.val]'i.isLt = terrainIndex P p hGP (rank i)
    simp only [List.getElem_toArray,ordered,EmptyDenseSolve.sortTerrain_eq P p hGP,List.getElem_map,List.getElem_finRange]
    exact congrArg (terrainIndex P p hGP).toEquiv (Fin.ext rfl)
  let vertices : Fin k ≃ RightVertex P p :=
    ⟨read,fun v => rank.symm ((terrainIndex P p hGP).toEquiv.symm v),fun i => by
      change specified.symm (read i) = i
      rw [hRead]
      exact specified.symm_apply_apply i,
      fun v => by
        change read (specified.symm v) = v
        rw [hRead]
        exact specified.apply_symm_apply v⟩
  let pts (i : Fin k) := coords.getD i.val (0,0)
  have hPts (i : Fin k) : pts i = terrainPoint P p (vertices i) := by
    change (terrainPointTable P p).out.getD i.val (0,0) = terrainPoint P p (read i)
    rw [hRead]
    exact terrainPointTable_read P p hGP (rank i)
  have hrank (i j : Fin k) : (terrainPoint P p (vertices i)).1 < (terrainPoint P p (vertices j)).1 ↔ i < j := by
    change (terrainPoint P p (read i)).1 < (terrainPoint P p (read j)).1 ↔ i < j
    rw [hRead i,hRead j]
    exact terrainIndex_lt P p hGP
  have hX {i j : Fin k} (h : i < j) : (pts i).1 < (pts j).1 := by
    rw [hPts i,hPts j]
    exact (hrank i j).mpr h
  let T : Terrain (Fin k) := ⟨pts,fun {_ _} h => hX h⟩
  have hEdge (i j : Fin k) : T.visibilityGraph.edge i j ↔ Visible P p (vertices i) (vertices j) := by
    change T.Visible i j ↔ Visible P p (vertices i) (vertices j)
    rw [Terrain.visible_iff_chord]
    unfold Visible
    have hLt := (hrank i j).symm
    change (i < j ∧ ∀ l, i < l → l < j → (pts l).2 < height (pts i) (pts j) (pts l).1) ↔ _
    rw [hLt,hPts i,hPts j]
    constructor
    · rintro ⟨hLt,h⟩
      refine ⟨hLt,fun z hi hz => ?_⟩
      obtain ⟨l,rfl⟩ := vertices.surjective z
      have h1 : i < l := (hrank i l).mp hi
      have h2 : l < j := (hrank l j).mp hz
      simpa only [hPts] using h l h1 h2
    · rintro ⟨hLt,h⟩
      refine ⟨hLt,fun l hi hj => ?_⟩
      simpa only [hPts] using h (vertices l) ((hrank i l).mpr hi) ((hrank l j).mpr hj)
  refine ⟨⟨k,T,vertices,?_,?_⟩,ordered.steps+32*ordered.out.length+16⟩
  · intro a b c d hab hbc hcd hac hbd
    apply (hEdge _ _).mpr
    exact visible_x ((hrank a b).mpr hab) ((hrank b c).mpr hbc)
      ((hrank c d).mpr hcd) ((hEdge _ _).mp hac) ((hEdge _ _).mp hbd)
  · intro word
    unfold OrderedGraph.Clique TerrainClique
    rw [List.pairwise_map]
    exact List.Pairwise.iff hEdge

theorem prepareSizedRayTerrain_size (P : Input n) (p : Fin n) (hGP : GeneralPosition P) :
    (prepareSizedRayTerrain P p hGP).out.size = Nat.card (RightVertex P p) := by
  change (EmptyDenseSolve.sortTerrain P p).out.length = _
  simp [EmptyDenseSolve.sortTerrain_eq P p hGP]

theorem prepareSizedRayTerrain_steps (P : Input n) (p : Fin n) (hGP : GeneralPosition P) :
    (prepareSizedRayTerrain P p hGP).steps ≤ 200*((n+1)*(n.log2+2)) := by
  have h := terrainPointTable_steps P p
  have h2 : n+1 ≤ (n+1)*(n.log2+2) := Nat.le_mul_of_pos_right _ (by omega)
  have hk := (prepareSizedRayTerrain_size P p hGP).trans_le (rightVertex_card_le P p)
  change (EmptyDenseSolve.sortTerrain P p).out.length ≤ n at hk
  change (EmptyDenseSolve.sortTerrain P p).steps+24*(EmptyDenseSolve.sortTerrain P p).out.length+8 ≤ _ at h
  change (EmptyDenseSolve.sortTerrain P p).steps+32*(EmptyDenseSolve.sortTerrain P p).out.length+16 ≤ _
  omega

end ConvexLean.Projection
