import ConvexLean.EmptyReduction
import ConvexLean.RaySearch

/-! Realize a positive-height terrain by planar points about an origin anchor. -/

namespace ConvexLean.InverseTerrain

open Projection
open RaySearch (Terrain)

noncomputable section

variable {n : ℕ}

theorem project_inverse {p q : Point} (h : 0 < q.2) :
    project p (inverse p q) = q := by
  obtain ⟨t, z⟩ := q
  apply Prod.ext
  · simp only [project, inverse, slope]
    rw [add_sub_cancel_left, add_sub_cancel_left]
    field_simp <;> ring
  · simp [project, inverse, dx, one_div]

def remote (T : Terrain (Fin n)) (u : Fin n) : Point := inverse 0 (T.pt u)

theorem remote_x_pos (T : Terrain (Fin n)) (hPos : ∀ u, 0 < (T.pt u).2) (u : Fin n) :
    0 < (remote T u).1 := by simpa [remote, inverse] using one_div_pos.mpr (hPos u)

def input (T : Terrain (Fin n)) (hPos : ∀ u, 0 < (T.pt u).2) : Input (n + 1) where
  pt := Fin.lastCases 0 (remote T)
  distinct := by
    intro a b h
    cases a using Fin.lastCases <;> cases b using Fin.lastCases
    · rfl
    · have hx := congrArg Prod.fst h
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Prod.fst_zero] at hx
      exact ((remote_x_pos T hPos _).ne' hx.symm).elim
    · have hx := congrArg Prod.fst h
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Prod.fst_zero] at hx
      exact ((remote_x_pos T hPos _).ne' hx).elim
    · simp only [Fin.lastCases_castSucc] at h
      have hT := congrArg (project (0 : Point)) h
      rw [remote, remote, project_inverse (hPos _), project_inverse (hPos _)] at hT
      exact congrArg Fin.castSucc (T.x_strict.injective (congrArg Prod.fst hT))

@[simp] theorem input_last (T : Terrain (Fin n)) (hPos : ∀ u, 0 < (T.pt u).2) :
    (input T hPos).pt (Fin.last n) = 0 := by simp [input]

@[simp] theorem input_remote (T : Terrain (Fin n)) (hPos : ∀ u, 0 < (T.pt u).2) (u : Fin n) :
    (input T hPos).pt u.castSucc = remote T u := by simp [input]

private theorem dx_remote (T : Terrain (Fin n)) (hPos : ∀ u, 0 < (T.pt u).2) (u : Fin n) :
    0 < dx 0 (remote T u) := by simpa [dx] using remote_x_pos T hPos u

theorem remote_orientation_positive (T : Terrain (Fin n)) (hPos : ∀ u, 0 < (T.pt u).2) (a b c : Fin n) :
    0 < orient (remote T a) (remote T b) (remote T c) ↔ 0 < orient (T.pt a) (T.pt b) (T.pt c) := by
  have h := orient_project_pos_iff (p := (0 : Point)) (remote_x_pos T hPos a) (remote_x_pos T hPos b) (remote_x_pos T hPos c)
  simpa only [remote, project_inverse (hPos a), project_inverse (hPos b), project_inverse (hPos c)] using h.symm

private theorem anchor_orient_nonzero (T : Terrain (Fin n)) (hPos : ∀ u, 0 < (T.pt u).2)
    {a b : Fin n} (hNe : a ≠ b) : orient 0 (remote T a) (remote T b) ≠ 0 := by
  rw [orient_anchor_eq (dx_remote T hPos a).ne' (dx_remote T hPos b).ne']
  simp only [remote, project_inverse (hPos a), project_inverse (hPos b)]
  exact mul_ne_zero (mul_ne_zero (dx_remote T hPos a).ne' (dx_remote T hPos b).ne')
    (sub_ne_zero.mpr (fun h => hNe (T.x_strict.injective h.symm)))

theorem generalPosition_input (T : Terrain (Fin n)) (hPos : ∀ u, 0 < (T.pt u).2)
    (hGP : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → orient (T.pt a) (T.pt b) (T.pt c) ≠ 0) :
    GeneralPosition (input T hPos) := by
  intro a b c hab hac hbc
  cases a using Fin.lastCases <;> cases b using Fin.lastCases <;> cases c using Fin.lastCases
  all_goals first | exact (hab rfl).elim | exact (hac rfl).elim | exact (hbc rfl).elim | skip
  all_goals simp only [input_last, input_remote]
  · exact anchor_orient_nonzero T hPos (fun he => hbc (congrArg Fin.castSucc he))
  · rw [orient_swap, neg_ne_zero]
    exact anchor_orient_nonzero T hPos (fun he => hac (congrArg Fin.castSucc he))
  · rw [orient_cycle, orient_cycle]
    exact anchor_orient_nonzero T hPos (fun he => hab (congrArg Fin.castSucc he))
  · intro he
    have h := (orient_project_zero_iff (dx_remote T hPos _).ne' (dx_remote T hPos _).ne'
      (dx_remote T hPos _).ne').mpr he
    simp only [remote, project_inverse (hPos _)] at h
    exact hGP _ _ _ (fun he => hab (congrArg Fin.castSucc he)) (fun he => hac (congrArg Fin.castSucc he))
      (fun he => hbc (congrArg Fin.castSucc he)) h

def vertex (T : Terrain (Fin n)) (hPos : ∀ u, 0 < (T.pt u).2) (u : Fin n) :
    RightVertex (input T hPos) (Fin.last n) :=
  ⟨u.castSucc, by simpa using remote_x_pos T hPos u⟩

theorem vertex_surjective (T : Terrain (Fin n)) (hPos : ∀ u, 0 < (T.pt u).2) :
    Function.Surjective (vertex T hPos) := by
  rintro ⟨u, hu⟩
  cases u using Fin.lastCases with
  | last => exact (lt_irrefl _ hu).elim
  | cast u => exact ⟨u, rfl⟩

@[simp] theorem terrain_vertex (T : Terrain (Fin n)) (hPos : ∀ u, 0 < (T.pt u).2) (u : Fin n) :
    terrainPoint (input T hPos) (Fin.last n) (vertex T hPos u) = T.pt u := by
  simp only [terrainPoint, vertex, input_last, input_remote, remote, project_inverse (hPos u)]

theorem visible_vertex (T : Terrain (Fin n)) (hPos : ∀ u, 0 < (T.pt u).2) {a b : Fin n} :
    Visible (input T hPos) (Fin.last n) (vertex T hPos a) (vertex T hPos b) ↔ T.Visible a b := by
  rw [T.visible_iff_chord]
  unfold Visible
  simp only [terrain_vertex, T.x_strict.lt_iff_lt]
  constructor
  · rintro ⟨hab, h⟩
    exact ⟨hab, fun u ha hb => by simpa using h (vertex T hPos u) (by simpa using T.x_strict ha) (by simpa using T.x_strict hb)⟩
  · rintro ⟨hab, h⟩
    refine ⟨hab, ?_⟩
    intro v ha hb
    obtain ⟨u, rfl⟩ := vertex_surjective T hPos v
    simpa using h u (T.x_strict.lt_iff_lt.mp (by simpa using ha))
      (T.x_strict.lt_iff_lt.mp (by simpa using hb))

theorem empty_remote_polygon (T : Terrain (Fin n)) (hPos : ∀ u, 0 < (T.pt u).2)
    (hGP : GeneralPosition (input T hPos)) (vs : List (Fin n)) (hLong : 2 ≤ vs.length)
    (hClique : vs.Pairwise T.Visible) :
    let polygon := Fin.last n :: vs.map Fin.castSucc
    polygon.Nodup ∧ CCW (input T hPos) polygon ∧ InEmptyConvexPosition (input T hPos) polygon.toFinset := by
  let qs := vs.map (vertex T hPos)
  have hSize : 2 ≤ qs.length := by simpa [qs] using hLong
  have hC : TerrainClique qs := by
    rw [TerrainClique, List.pairwise_map]
    exact hClique.imp (fun h => (visible_vertex T hPos).mpr h)
  have hAng := clique_angular hC
  have hEmpty := (emptyAnchoredPolygon_iff_clique hGP hAng hSize).mpr hC
  have hMap : indices qs = vs.map Fin.castSucc := by simp [qs, List.map_map, Function.comp_def, vertex]
  rw [← hMap]
  exact ⟨anchored_nodup_of_angular hAng, hEmpty.1, hEmpty.2⟩

end
end ConvexLean.InverseTerrain
