import ConvexLean.RaisedCenters
import ConvexLean.SpliceLowerBound
import ConvexLean.PerturbTurns

/-! Apply the forbidden-exchange bound to the raised terrain witness family. -/

namespace ConvexLean.DyadicWitnesses

open PathRepresentation (LabeledDAG SpliceFamily)
open RaySearch (Terrain)

noncomputable section

variable {H : ℕ}

private theorem center_scale_gap (k : ℕ) : 2 * 2 ^ k < (2 : ℕ) ^ (k + 6) := by
  rw [Nat.pow_add, show (2 : ℕ) ^ 6 = 64 by decide]
  have h : 0 < (2 : ℕ) ^ k := Nat.pow_pos (by decide)
  omega

def Witness.middle (w : Witness H) : Fin (2 ^ H) :=
  ⟨center w.1 w.2.1, by
    have h := (center_room w.1 w.2.1).2
    have hp : 0 < (2 : ℕ) ^ (w.1.val + 6) := Nat.pow_pos (by decide)
    omega⟩

def Witness.left (w : Witness H) : Fin (2 ^ H) :=
  ⟨w.middle.val - leftDistance w.1.val w.2.2.val, (Nat.sub_le ..).trans_lt w.middle.isLt⟩

def Witness.right (w : Witness H) : Fin (2 ^ H) :=
  ⟨w.middle.val + rightDistance w.1.val w.2.2.val, by
    have hNear := right_near w.1.val w.2.2.val
    have hUpper := (center_room w.1 w.2.1).2
    have hGap := center_scale_gap w.1.val
    change center w.1 w.2.1 + rightDistance w.1.val w.2.2.val < _
    omega⟩

theorem Witness.left_middle (w : Witness H) : w.left < w.middle := by
  have hl := (left_bounds w.1.val w.2.2.val).1
  have hm := (center_room w.1 w.2.1).1
  have hp : 0 < (2 : ℕ) ^ (w.1.val + 6) := Nat.pow_pos (by decide)
  change center w.1 w.2.1 - leftDistance w.1.val w.2.2.val < center w.1 w.2.1
  omega

theorem Witness.middle_right (w : Witness H) : w.middle < w.right := by
  have hr := (right_bounds w.1.val w.2.2.val).1
  change center w.1 w.2.1 < center w.1 w.2.1 + rightDistance w.1.val w.2.2.val
  omega

def triplets (H : ℕ) : SpliceFamily (Witness H) (Fin (2 ^ H)) :=
  ⟨fun w => [w.left], Witness.middle, fun w => [w.right]⟩

theorem witness_clique (w : Witness H) : ((triplets H).cross w w).Pairwise (finiteTerrain H).Visible := by
  have h : (raisedTerrain.Visible w.left.val w.middle.val ∧ raisedTerrain.Visible w.left.val w.right.val) ∧
      raisedTerrain.Visible w.middle.val w.right.val := by
    simpa [Witness.left, Witness.middle, Witness.right] using
      accepted_clique (center_factorization w.1 w.2.1) w.2.2.property
  change List.Pairwise (finiteTerrain H).Visible [w.left, w.middle, w.right]
  simpa using And.intro (And.intro (finite_visible.mpr h.1.1) (finite_visible.mpr h.1.2))
    (finite_visible.mpr h.2)

private theorem same_center_slot {k : CenterScale H} {s t : CenterSlot H k}
    (h : center k s = center k t) : s = t := by
  apply Fin.ext
  unfold center at h
  have he : 2 * s.val + 1 = 2 * t.val + 1 := Nat.eq_of_mul_eq_mul_right (by positivity) h
  omega

theorem cross_negative (u v : Witness H) (hNe : u ≠ v) (hMid : u.middle = v.middle) :
    orient ((finiteTerrain H).pt u.left) ((finiteTerrain H).pt u.middle) ((finiteTerrain H).pt v.right) < 0 ∨
    orient ((finiteTerrain H).pt v.left) ((finiteTerrain H).pt v.middle) ((finiteTerrain H).pt u.right) < 0 := by
  obtain ⟨k, s, i⟩ := u
  obtain ⟨l, t, j⟩ := v
  have hc : center k s = center l t := congrArg Fin.val hMid
  have hk : k = l := by
    have he := congrArg (fun x : ℕ => x.factorization 2) hc
    rw [center_factorization, center_factorization] at he
    exact Fin.ext (by omega)
  subst l
  obtain rfl := same_center_slot hc
  have hj : i.val ≠ j.val := by
    intro h
    have : i = j := Subtype.ext h
    exact hNe (this ▸ rfl)
  rcases lt_or_gt_of_ne hj with ht | ht
  · exact Or.inl (accepted_forbidden_exchange (center_factorization k s) i.property j.property ht)
  · exact Or.inr (accepted_forbidden_exchange (center_factorization k s) j.property i.property ht)

private theorem clockwise_not_visible {T : Terrain (Fin (2 ^ H))} {a b c : Fin (2 ^ H)}
    (hab : a < b) (hbc : b < c) (h : orient (T.pt a) (T.pt b) (T.pt c) < 0) :
    ¬ T.Visible a c := by
  intro hVisible
  have hBelow := (T.visible_iff_chord.mp hVisible).2 b hab hbc
  have hPos : 0 < orient (T.pt a) (T.pt c) (T.pt b) := by
    rw [orient_swap_last]
    exact neg_pos.mpr h
  exact ((orient_pos_iff_above (T.x_strict (hab.trans hbc))).mp hPos).not_gt hBelow

theorem terrain_emission_bound (T : Terrain (Fin (2 ^ H)))
    (hKeep : ∀ a b, (finiteTerrain H).Visible a b → T.Visible a b)
    (hTurn : ∀ a b c, orient ((finiteTerrain H).pt a) ((finiteTerrain H).pt b) ((finiteTerrain H).pt c) < 0 →
      orient (T.pt a) (T.pt b) (T.pt c) < 0)
    {N : Type*} [Fintype N] (D : LabeledDAG N (Fin (2 ^ H)))
    (hD : D.Represents (fun vs => vs.Pairwise T.Visible)) :
    Fintype.card (Witness H) ≤ Fintype.card {v : N // (D.label v).isSome} := by
  apply (triplets H).lower_bound D
  · intro w
    exact (hD _).mpr ((witness_clique w).imp (fun h => hKeep _ _ h))
  · intro u v hNe hMid hBoth
    have hEq : u.middle = v.middle := hMid
    have hCross (u v : Witness H) (he : u.middle = v.middle)
        (h : orient ((finiteTerrain H).pt u.left) ((finiteTerrain H).pt u.middle) ((finiteTerrain H).pt v.right) < 0)
        (hPath : D.Spells ((triplets H).cross u v)) : False := by
      have hC := (hD _).mp hPath
      change List.Pairwise T.Visible [u.left, u.middle, v.right] at hC
      have hEdge := (List.pairwise_cons.mp hC).1 v.right (by simp)
      exact clockwise_not_visible u.left_middle (he.symm ▸ v.middle_right) (hTurn _ _ _ h) hEdge
    rcases cross_negative u v hNe hEq with h | h
    · exact hCross u v hEq h hBoth.1
    · exact hCross v u hEq.symm h hBoth.2

theorem exists_generalPosition_terrain_lower_bound (H : ℕ) :
    ∃ (P : Input (2 ^ H)) (T : Terrain (Fin (2 ^ H))), T.pt = P.pt ∧ Projection.GeneralPosition P ∧
      ∀ (N : Type) [Fintype N] (D : LabeledDAG N (Fin (2 ^ H))),
        D.Represents (fun vs => vs.Pairwise T.Visible) →
          ((H - 6 : ℕ) : ℝ) * ((2 : ℝ) ^ (H - 7) / 20) ≤ (Fintype.card {v : N // (D.label v).isSome} : ℝ) := by
  let T₀ := finiteTerrain H
  have hx : Function.Injective fun v => (T₀.pt v).1 := T₀.x_strict.injective
  let P : Input (2 ^ H) := ⟨T₀.pt, fun _ _ he => hx (congrArg Prod.fst he)⟩
  obtain ⟨ε, hε, hOrder⟩ := CrossingBound.exists_preserving_perturbation P hx
  let Q := CrossingBound.perturb P hx ε
  let T : Terrain (Fin (2 ^ H)) := ⟨Q.pt, T₀.x_strict⟩
  refine ⟨Q, T, rfl, CrossingBound.perturb_generalPosition P hx hε hOrder, ?_⟩
  have hKeep (a b : Fin (2 ^ H)) (h : T₀.Visible a b) : T.Visible a b := by
    refine ⟨h.1, ?_⟩
    intro w ha hb
    exact hOrder (a, w) (a, b) ha.ne h.1.ne (h.2 w ha hb)
  have hKeepTurn (a b c : Fin (2 ^ H)) (h : orient (T₀.pt a) (T₀.pt b) (T₀.pt c) < 0) :
      orient (T.pt a) (T.pt b) (T.pt c) < 0 := by
    have hab : a ≠ b := by rintro rfl; simp [orient] at h
    have hac : a ≠ c := by rintro rfl; simp [orient] at h
    have hPos : 0 < orient (P.pt a) (P.pt c) (P.pt b) := by
      rw [orient_swap_last]
      exact neg_pos.mpr h
    have hNew := CrossingBound.perturb_preserves_left_turn P hx hOrder hac hab hPos
    rw [orient_swap_last] at hNew
    exact neg_pos.mp hNew
  intro N _ D hD
  exact (witness_card H).trans (by exact_mod_cast terrain_emission_bound T hKeep hKeepTurn D hD)

end
end ConvexLean.DyadicWitnesses
