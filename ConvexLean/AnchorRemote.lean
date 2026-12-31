import ConvexLean.RaisedInteger
import ConvexLean.AnchorHexagon

/-! Normalize the witness terrain horizontally and realize the remote points. -/

namespace ConvexLean.AnchorArc

open DyadicWitnesses RaySearch Projection
open scoped List

noncomputable section

def boxTerrain (m : ℕ) : Terrain (Fin m) where
  pt v := (((v.val : ℝ) + 1) / (20 * (m : ℝ)), ((integerTerrain m).pt v).2)
  x_strict := by
    intro a b hab
    have hm : 0 < (m : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt b.isLt)
    have h : (a.val : ℝ) < b.val := by exact_mod_cast (show a.val < b.val from hab)
    change ((a.val : ℝ) + 1) / (20 * (m : ℝ)) < ((b.val : ℝ) + 1) / (20 * (m : ℝ))
    exact div_lt_div_of_pos_right (by linarith : (a.val : ℝ) + 1 < (b.val : ℝ) + 1) (by positivity)

theorem box_orient {m : ℕ} (a b c : Fin m) :
    orient ((boxTerrain m).pt a) ((boxTerrain m).pt b) ((boxTerrain m).pt c) =
      orient ((integerTerrain m).pt a) ((integerTerrain m).pt b) ((integerTerrain m).pt c) / (20 * (m : ℝ)) := by
  simp only [boxTerrain, integerTerrain, orient]
  ring

theorem box_visible {m : ℕ} {a b : Fin m} : (boxTerrain m).Visible a b ↔ (integerTerrain m).Visible a b := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt a.isLt)
  have hDen : 0 < 20 * (m : ℝ) := by positivity
  simp only [Terrain.visible_iff_chord]
  constructor
  · rintro ⟨hab, h⟩
    refine ⟨hab, fun w haw hwb => ?_⟩
    have ho := (orient_neg_iff_below ((boxTerrain m).x_strict hab)).mpr (h w haw hwb)
    rw [box_orient] at ho
    have hn := ((div_neg_iff.mp ho).resolve_left (fun hc => hDen.not_gt hc.2)).1
    exact (orient_neg_iff_below ((integerTerrain m).x_strict hab)).mp hn
  · rintro ⟨hab, h⟩
    refine ⟨hab, fun w haw hwb => ?_⟩
    have ho := (orient_neg_iff_below ((integerTerrain m).x_strict hab)).mpr (h w haw hwb)
    apply (orient_neg_iff_below ((boxTerrain m).x_strict hab)).mp
    rw [box_orient]
    exact div_neg_of_neg_of_pos ho hDen

theorem box_positive {m : ℕ} (i : Fin m) : 0 < ((boxTerrain m).pt i).2 := by
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  have hp : 0 < powerPart i.val := Nat.pow_pos (by decide)
  change (0 : ℝ) < (integralHeight m i.val : ℝ)
  exact_mod_cast (show 0 < integralHeight m i.val by unfold integralHeight; positivity)

theorem box_generalPosition {m : ℕ} (a b c : Fin m) (ha : a ≠ b) (hb : a ≠ c) (hc : b ≠ c) :
    orient ((boxTerrain m).pt a) ((boxTerrain m).pt b) ((boxTerrain m).pt c) ≠ 0 := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt a.isLt)
  rw [box_orient]
  exact div_ne_zero (integerInput_generalPosition m a b c ha hb hc) (by positivity)

def remotePoint {m : ℕ} (v : Fin m) : Point := InverseTerrain.remote (boxTerrain m) v

theorem remote_positive {m : ℕ} (v : Fin m) : 0 < (remotePoint v).1 :=
  InverseTerrain.remote_x_pos (boxTerrain m) box_positive v

theorem remote_shallow {m : ℕ} (v : Fin m) : slope (0 : Point) (remotePoint v) < 1 / 10 := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt v.isLt)
  have hv : (v.val : ℝ) + 1 ≤ m := by exact_mod_cast (Nat.succ_le_of_lt v.isLt)
  have hh := congrArg Prod.fst (InverseTerrain.project_inverse (p := (0 : Point)) (box_positive v))
  change slope (0 : Point) (remotePoint v) = ((v.val : ℝ) + 1) / (20 * (m : ℝ)) at hh
  rw [hh, div_lt_iff₀ (by positivity : 0 < 20 * (m : ℝ))]
  linarith

theorem ordered_triple_sublist {n : ℕ} {i j k : Fin n} (hi : i < j) (hj : j < k) :
    [i, j, k] <+ List.finRange n := by
  have hOrder : [i, j, k].Pairwise (· < ·) := by
    simp [List.pairwise_cons, hi, hj, hi.trans hj]
  exact List.sublist_of_subperm_of_pairwise (List.subperm_of_subset (hOrder.imp (fun h => h.ne)) (by simp))
    hOrder (List.pairwise_lt_finRange n)

theorem ccw_of_ordered_vertices {n k : ℕ} (P : Input n) (vertices : Fin k → Fin n)
    (h : AllLeftTurns (P.pt ∘ vertices)) : CCW P ((List.finRange k).map vertices) := by
  intro a b c hSub
  obtain ⟨xs, hList, hMap⟩ := List.sublist_map_iff.mp hSub
  obtain ⟨i, ys, rfl, hi, hRest⟩ := List.map_eq_cons_iff.mp hMap.symm
  obtain ⟨j, zs, rfl, hj, hLast⟩ := List.map_eq_cons_iff.mp hRest
  obtain ⟨k, rfl, hk⟩ := List.map_eq_singleton_iff.mp hLast
  have hOrder := (List.pairwise_lt_finRange _).sublist hList
  have hij : i < j := (List.pairwise_cons.mp hOrder).1 j (by simp)
  have hjk : j < k := (List.pairwise_cons.mp hOrder.of_cons).1 k (by simp)
  rw [← hi, ← hj, ← hk]
  exact h hij hjk

variable {H : ℕ}

def witnessQuad (w : Witness H) : Fin (2 ^ H + 1) × Fin (2 ^ H + 1) × Fin (2 ^ H + 1) × Fin (2 ^ H + 1) :=
  (Fin.last _, w.left.castSucc, w.middle.castSucc, w.right.castSucc)

theorem witness_quad_properties (w : Witness H) :
    let P := InverseTerrain.input (boxTerrain (2 ^ H)) box_positive
    let ids := ![(witnessQuad w).1, (witnessQuad w).2.1, (witnessQuad w).2.2.1, (witnessQuad w).2.2.2]
    let word := (List.finRange 4).map ids
    word.Nodup ∧ CCW P word ∧ InEmptyConvexPosition P word.toFinset := by
  let T := boxTerrain (2 ^ H)
  have hGP := InverseTerrain.generalPosition_input T box_positive box_generalPosition
  have hClique : [w.left, w.middle, w.right].Pairwise T.Visible :=
    (witness_clique w).imp fun h => box_visible.mpr (integer_finite_visible h)
  have hPoly := InverseTerrain.empty_remote_polygon T box_positive hGP [w.left, w.middle, w.right] (by simp) hClique
  exact hPoly

theorem witness_quad_turns (w : Witness H) :
    AllLeftTurns (quadrilateral (remotePoint w.left) (remotePoint w.middle) (remotePoint w.right)) := by
  let P := InverseTerrain.input (boxTerrain (2 ^ H)) box_positive
  let ids : Fin 4 → Fin (2 ^ H + 1) := ![(witnessQuad w).1, (witnessQuad w).2.1, (witnessQuad w).2.2.1, (witnessQuad w).2.2.2]
  have hPoints : ∀ i, P.pt (ids i) = quadrilateral (remotePoint w.left) (remotePoint w.middle) (remotePoint w.right) i := by
    intro i
    fin_cases i <;> simp [P, ids, witnessQuad, quadrilateral, remotePoint]
  intro i j k hi hj
  rw [← hPoints, ← hPoints, ← hPoints]
  exact (witness_quad_properties w).2.1 _ _ _ ((ordered_triple_sublist hi hj).map ids)

theorem witness_quad_outside (w : Witness H) (z : Fin (2 ^ H))
    (hz : z ≠ w.left ∧ z ≠ w.middle ∧ z ≠ w.right) :
    remotePoint z ∉ convexHull ℝ (Set.range (quadrilateral (remotePoint w.left) (remotePoint w.middle) (remotePoint w.right))) := by
  let T := boxTerrain (2 ^ H)
  let P := InverseTerrain.input T box_positive
  let ids := [Fin.last (2 ^ H), w.left.castSucc, w.middle.castSucc, w.right.castSucc]
  have hGP := InverseTerrain.generalPosition_input T box_positive box_generalPosition
  have hNot : z.castSucc ∉ ids.toFinset := by simp [ids, Fin.castSucc_ne_last, hz]
  have hEmpty : IsEmptyHull P ids.toFinset := (witness_quad_properties w).2.2.2
  have hOutside := outside_emptyHull hGP hNot hEmpty
  have hSet : pts P ids.toFinset = Set.range (quadrilateral (remotePoint w.left) (remotePoint w.middle) (remotePoint w.right)) := by
    ext z'
    constructor
    · rintro ⟨i, hi, rfl⟩
      change i ∈ ids.toFinset at hi
      rw [List.mem_toFinset] at hi
      simp only [ids, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact ⟨0, by simp [P, quadrilateral]⟩
      · exact ⟨1, by simp [P, T, quadrilateral, remotePoint]⟩
      · exact ⟨2, by simp [P, T, quadrilateral, remotePoint]⟩
      · exact ⟨3, by simp [P, T, quadrilateral, remotePoint]⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact ⟨Fin.last _, by simp [ids], by simp [P, quadrilateral]⟩
      · exact ⟨w.left.castSucc, by simp [ids], by simp [P, T, quadrilateral, remotePoint]⟩
      · exact ⟨w.middle.castSucc, by simp [ids], by simp [P, T, quadrilateral, remotePoint]⟩
      · exact ⟨w.right.castSucc, by simp [ids], by simp [P, T, quadrilateral, remotePoint]⟩
  rw [hSet] at hOutside
  simpa only [P,T,InverseTerrain.input_remote,remotePoint] using hOutside

end
end ConvexLean.AnchorArc
