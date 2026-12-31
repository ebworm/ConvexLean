import ConvexLean.RayCut
import ConvexLean.TerrainLookup
import ConvexLean.QuadVisibilityRank

/-! Use sorted projected coordinates as actual random-access ray input. -/

namespace ConvexLean.Projection

open Cost (Counted)
open EmptyDenseSolve (sortTerrain sortTerrain_eq)
open CutDAGAdapter (terrainIndex terrainIndex_lt rankedTerrain)
open RaySearch

variable {n : ℕ}

noncomputable def terrainPointTable (P : Input n) (p : Fin n) : Counted (Array Point) :=
  let ordered := sortTerrain P p
  ⟨(ordered.out.map (terrainPoint P p)).toArray, ordered.steps + 24 * ordered.out.length + 8⟩

theorem rightward_length_le (P : Input n) (p : Fin n) : (EmptyDenseSolve.rightward P p).length ≤ n := by
  simpa [EmptyDenseSolve.rightward] using List.length_filterMap_le (EmptyDenseSolve.asRight P p) (List.finRange n)

theorem terrainPointTable_read (P : Input n) (p : Fin n) (hGP : GeneralPosition P)
    (i : Fin (Nat.card (RightVertex P p))) :
    (terrainPointTable P p).out.getD i.val (0, 0) = terrainPoint P p (terrainIndex P p hGP i) := by
  simp only [terrainPointTable, sortTerrain_eq P p hGP]
  rw [← Array.getElem_eq_getD (h := by simpa using i.isLt)]
  simp only [List.getElem_toArray, List.getElem_map, List.getElem_finRange]
  exact congrArg (terrainPoint P p ∘ terrainIndex P p hGP) (Fin.ext rfl)

theorem terrainPointTable_steps (P : Input n) (p : Fin n) :
    (terrainPointTable P p).steps ≤ 192 * ((n + 1) * (n.log2 + 2)) := by
  have hLen : (sortTerrain P p).out.length ≤ n :=
    (Cost.sort_perm (EmptyDenseSolve.terrainLE P p) 32 (EmptyDenseSolve.rightward P p)).length_eq.trans_le (rightward_length_le P p)
  have h := Cost.sort_steps_log (EmptyDenseSolve.terrainLE P p) 32 (EmptyDenseSolve.rightward P p)
  change (Cost.sort (EmptyDenseSolve.terrainLE P p) 32 (EmptyDenseSolve.rightward P p)).steps ≤
    128 * ((EmptyDenseSolve.rightward P p).length.log2 + 2) * max 1 (EmptyDenseSolve.rightward P p).length at h
  have hRight := rightward_length_le P p
  have hLog : (EmptyDenseSolve.rightward P p).length.log2 ≤ n.log2 := by
    by_cases he : (EmptyDenseSolve.rightward P p).length = 0
    · simp [he]
    · have hn : n ≠ 0 := by omega
      exact (Nat.le_log2 hn).mpr ((Nat.log2_self_le he).trans hRight)
  have hBound := Nat.mul_le_mul (Nat.mul_le_mul_left 128 (Nat.add_le_add_right hLog 2))
    (show max 1 (EmptyDenseSolve.rightward P p).length ≤ n + 1 by omega)
  have hLow : n + 1 ≤ (n + 1) * (n.log2 + 2) := Nat.le_mul_of_pos_right _ (by omega)
  have he : 128 * (n.log2 + 2) * (n + 1) = 128 * ((n + 1) * (n.log2 + 2)) := by ring
  rw [he] at hBound
  simp only [terrainPointTable, sortTerrain] at hLen ⊢
  omega

noncomputable def prepareRayTerrain (P : Input n) (p : Fin n) (hGP : GeneralPosition P) :
    Counted (Terrain (Fin (Nat.card (RightVertex P p)))) :=
  let data := terrainPointTable P p
  ⟨⟨fun i => data.out.getD i.val (0, 0), fun {a b} hab => by
    change ((terrainPointTable P p).out.getD a.val (0, 0)).1 < ((terrainPointTable P p).out.getD b.val (0, 0)).1
    rw [terrainPointTable_read P p hGP a, terrainPointTable_read P p hGP b]
    exact (terrainIndex_lt P p hGP).mpr hab⟩, data.steps + 4⟩

theorem prepareRayTerrain_graph (P : Input n) (p : Fin n) (hGP : GeneralPosition P) :
    (prepareRayTerrain P p hGP).out.visibilityGraph = rankedTerrain P p hGP := by
  have hPts (i : Fin (Nat.card (RightVertex P p))) : (prepareRayTerrain P p hGP).out.pt i =
      terrainPoint P p (terrainIndex P p hGP i) := terrainPointTable_read P p hGP i
  have hBetween (v : RightVertex P p) : ∃ i, terrainIndex P p hGP i = v :=
    (terrainIndex P p hGP).toEquiv.surjective v
  unfold Terrain.visibilityGraph rankedTerrain
  congr 1
  funext a b
  apply propext
  rw [Terrain.visible_iff_chord, hPts a, hPts b]
  unfold Visible
  have hAB := terrainIndex_lt P p hGP (a := a) (b := b)
  rw [hAB]
  constructor
  · rintro ⟨hab, hVis⟩
    refine ⟨hab, fun v hav hvb => ?_⟩
    obtain ⟨i, rfl⟩ := hBetween v
    have hi := hVis i ((terrainIndex_lt P p hGP).mp hav) ((terrainIndex_lt P p hGP).mp hvb)
    simpa only [hPts] using hi
  · rintro ⟨hab, hVis⟩
    exact ⟨hab, fun i hai hib => by
      rw [hPts i]
      exact hVis _ ((terrainIndex_lt P p hGP).mpr hai) ((terrainIndex_lt P p hGP).mpr hib)⟩

end ConvexLean.Projection
