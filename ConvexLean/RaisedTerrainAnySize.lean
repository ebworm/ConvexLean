import ConvexLean.RaisedInteger

/-! The raised-terrain witnesses occupy the largest dyadic prefix. All
points between endpoints in that prefix remain in the prefix, so the
integer perturbation at the full input size preserves their visibility. -/

namespace ConvexLean.DyadicWitnesses

noncomputable section

open RaySearch (Terrain)

private def prefixIndex (n : ℕ) (hn : 0 < n) (i : Fin (2 ^ n.log2)) : Fin n :=
  Fin.castLE (Nat.log2_self_le hn.ne') i

private theorem prefixIndex_injective (n : ℕ) (hn : 0 < n) :
    Function.Injective (prefixIndex n hn) :=
  fun _ _ h => Fin.ext (congrArg (fun i : Fin n => i.val) h)

private theorem prefix_visible (n : ℕ) (hn : 0 < n) {a b : Fin (2 ^ n.log2)}
    (h : (finiteTerrain n.log2).Visible a b) :
    (integerTerrain n).Visible (prefixIndex n hn a) (prefixIndex n hn b) := by
  rw [Terrain.visible_iff_chord] at h ⊢
  refine ⟨h.1, ?_⟩
  intro w hAw hWb
  let z : Fin (2 ^ n.log2) := ⟨w.val, (show w.val < b.val from hWb).trans b.isLt⟩
  have ho := (orient_neg_iff_below ((finiteTerrain n.log2).x_strict h.1)).mpr
    (h.2 z hAw hWb)
  change orient (raisedPoint a.val) (raisedPoint b.val) (raisedPoint w.val) < 0 at ho
  exact (orient_neg_iff_below ((integerTerrain n).x_strict h.1)).mp
    ((integerTerrain_signs (prefixIndex n hn a) (prefixIndex n hn b) w).2 ho)

private theorem prefix_exchange (n : ℕ) (hn : 0 < n) (u v : Witness n.log2) (hNe : u ≠ v)
    (hMid : prefixIndex n hn u.middle = prefixIndex n hn v.middle) :
    orient ((integerTerrain n).pt (prefixIndex n hn u.left))
      ((integerTerrain n).pt (prefixIndex n hn u.middle))
      ((integerTerrain n).pt (prefixIndex n hn v.right)) < 0 ∨
    orient ((integerTerrain n).pt (prefixIndex n hn v.left))
      ((integerTerrain n).pt (prefixIndex n hn v.middle))
      ((integerTerrain n).pt (prefixIndex n hn u.right)) < 0 := by
  rcases cross_negative u v hNe (prefixIndex_injective n hn hMid) with h | h
  · exact Or.inl ((integerTerrain_signs _ _ _).2 h)
  · exact Or.inr ((integerTerrain_signs _ _ _).2 h)

private theorem clockwise_contradicts_visible {n : ℕ} {a b c : Fin n}
    (hab : a < b) (hbc : b < c) (hc : (integerTerrain n).Visible a c) :
    ¬ orient ((integerTerrain n).pt a) ((integerTerrain n).pt b) ((integerTerrain n).pt c) < 0 := by
  intro ho
  have hBelow := ((integerTerrain n).visible_iff_chord.mp hc).2 b hab hbc
  have hAbove : 0 < orient ((integerTerrain n).pt a) ((integerTerrain n).pt c) ((integerTerrain n).pt b) := by
    rw [orient_swap_last]
    exact neg_pos.mpr ho
  exact ((orient_pos_iff_above ((integerTerrain n).x_strict (hab.trans hbc))).mp hAbove).not_gt hBelow

def integerTriples (n : ℕ) (hn : 0 < n) (w : Witness n.log2) : Fin n × Fin n × Fin n :=
  (prefixIndex n hn w.left, prefixIndex n hn w.middle, prefixIndex n hn w.right)

theorem integerTriples_properties (n : ℕ) (hn : 0 < n) (w : Witness n.log2) :
    let t := integerTriples n hn w
    t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ [t.1, t.2.1, t.2.2].Pairwise (integerTerrain n).Visible := by
  refine ⟨w.left_middle, w.middle_right, ?_⟩
  have hc : [w.left, w.middle, w.right].Pairwise (finiteTerrain n.log2).Visible := witness_clique w
  change ([w.left, w.middle, w.right].map (prefixIndex n hn)).Pairwise (integerTerrain n).Visible
  rw [List.pairwise_map]
  exact hc.imp (fun h => prefix_visible n hn h)

theorem integerTriples_injective (n : ℕ) (hn : 0 < n) :
    Function.Injective (integerTriples n hn) := by
  intro u v he
  by_contra hnuv
  have hMid := congrArg (fun t : Fin n × Fin n × Fin n => t.2.1) he
  have hEnd := congrArg (fun t : Fin n × Fin n × Fin n => t.2.2) he
  change prefixIndex n hn u.middle = prefixIndex n hn v.middle at hMid
  change prefixIndex n hn u.right = prefixIndex n hn v.right at hEnd
  obtain ⟨hu1, hu2, hu⟩ := integerTriples_properties n hn u
  obtain ⟨hv1, hv2, hv⟩ := integerTriples_properties n hn v
  have hue := (List.pairwise_cons.mp hu).1 (prefixIndex n hn u.right) (by simp [integerTriples])
  have hve := (List.pairwise_cons.mp hv).1 (prefixIndex n hn v.right) (by simp [integerTriples])
  rcases prefix_exchange n hn u v hnuv hMid with h | h
  · rw [← hEnd] at h
    exact clockwise_contradicts_visible hu1 hu2 hue h
  · rw [hEnd] at h
    exact clockwise_contradicts_visible hv1 hv2 hve h

theorem integer_terrain_witnesses_any_size (n : ℕ) (hn : 0 < n) :
    (Projection.GeneralPosition (integerInput n)) ∧
      (∀ i : Fin n, integralHeight n i.val ≤ 16389 * n ^ 6) ∧
      ((n.log2 - 6 : ℕ) : ℝ) * ((2 : ℝ) ^ (n.log2 - 7) / 20) ≤
        Fintype.card (Witness n.log2) ∧
      Function.Injective (integerTriples n hn) ∧
      (∀ w, let t := integerTriples n hn w
        t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ [t.1, t.2.1, t.2.2].Pairwise (integerTerrain n).Visible) ∧
      ∀ u v, u ≠ v → (integerTriples n hn u).2.1 = (integerTriples n hn v).2.1 →
        orient ((integerTerrain n).pt (integerTriples n hn u).1)
          ((integerTerrain n).pt (integerTriples n hn u).2.1)
          ((integerTerrain n).pt (integerTriples n hn v).2.2) < 0 ∨
        orient ((integerTerrain n).pt (integerTriples n hn v).1)
          ((integerTerrain n).pt (integerTriples n hn v).2.1)
          ((integerTerrain n).pt (integerTriples n hn u).2.2) < 0 :=
  ⟨integerInput_generalPosition n, integralHeight_le n, witness_card n.log2,
    integerTriples_injective n hn, integerTriples_properties n hn, prefix_exchange n hn⟩

end

end ConvexLean.DyadicWitnesses
