import ConvexLean.QuadVisibilityRank

/-! Reverse the finite terrain indices and reflect the horizontal axis to
run the same measured predecessor procedure in either direction. -/

namespace ConvexLean.EmptyQuadIncidence

open RaySearch (Terrain)

variable {m : Nat}

def reverseRankedTerrain (T : Terrain (Fin m)) : Terrain (Fin m) where
  pt i := (-(T.pt i.rev).1, (T.pt i.rev).2)
  x_strict := fun _ _ h => neg_lt_neg (T.x_strict (Fin.rev_lt_rev.mpr h))

theorem reverseRankedTerrain_graph (T : Terrain (Fin m)) :
    (reverseRankedTerrain T).visibilityGraph = reverseRanks T.visibilityGraph := by
  unfold Terrain.visibilityGraph reverseRanks
  congr 1
  funext a b
  apply propext
  change (reverseRankedTerrain T).Visible a b ↔ T.Visible b.rev a.rev
  rw [← T.reverse_visible_iff]
  simp only [Terrain.visible_iff_chord]
  change (a < b ∧ _) ↔ (b.rev < a.rev ∧ _)
  rw [Fin.rev_lt_rev]
  apply and_congr_right
  intro _
  constructor
  · intro h w haw hwb
    have hw := h (OrderDual.ofDual w).rev (Fin.lt_rev_iff.mpr haw) (Fin.rev_lt_iff.mpr hwb)
    simpa only [Fin.rev_rev, reverseRankedTerrain, Terrain.reverse, OrderDual.ofDual_toDual] using hw
  · intro h w haw hwb
    have hw := h (OrderDual.toDual w.rev) (Fin.rev_lt_rev.mpr haw) (Fin.rev_lt_rev.mpr hwb)
    simpa only [Fin.rev_rev, reverseRankedTerrain, Terrain.reverse, OrderDual.ofDual_toDual] using hw

end ConvexLean.EmptyQuadIncidence
