import ConvexLean.PolygonSubdivisionSpatialArea

/-! Bound the half-edge and local triangulation work by the original vertex count. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

theorem subdivisionTriangulationBudget_linear_log {n g : ℕ} (hn : 0 < n) (hg : g ≤ 3*n) :
    subdivisionTriangulationBudget n g ≤ 3300*(n*(n.log2+2))+84 := by
  let L := n.log2+2
  have hL : 2 ≤ L := by simp [L]
  have hRows : max 1 (2*g) ≤ 6*n := max_le (by omega) (by omega)
  have hPow : 2*g < 2^(n.log2+4) := calc
    _ ≤ 8*n := by omega
    _ < 8*2^(n.log2+1) := Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (by decide)
    _ = _ := by
      rw [show n.log2+4 = 3+(n.log2+1) by omega]
      exact (pow_add (2 : ℕ) 3 (n.log2+1)).symm
  have hLog : (2*g).log2+2 ≤ 3*L := by
    by_cases hz : 2*g = 0
    · rw [hz]; simp; omega
    · have hBound := (Nat.log2_lt hz).mpr hPow
      dsimp [L]
      omega
  have hDarts : 128*((2*g).log2+2)*max 1 (2*g) ≤ 2304*(n*L) := calc
    _ ≤ 128*(3*L)*(6*n) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hLog) hRows
    _ = _ := by ring
  have hLinear : 2*n ≤ n*L := by simpa only [Nat.mul_comm] using Nat.mul_le_mul_left n hL
  change subdivisionTriangulationBudget n g ≤ 3300*(n*L)+84
  unfold subdivisionTriangulationBudget
  omega

end ConvexLean.PolygonVisibility.ParentJournal
