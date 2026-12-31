import ConvexLean.PolygonVisibilityReports

/-! Build a measured symmetric visibility table for exact shortest-path fallback. -/
namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)
open scoped BigOperators

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

structure SightTable (P : Input n) (R : Set Point) where
  entries : Vector (Vector Bool n) n
  exactAt (a b : Fin n) : entries[a.val][b.val] = true ↔ Sees R (P.pt a) (P.pt b)

private def checkSightPair (F : FanModel P R) (sides : List (Fin n × Fin n)) (a b : Fin n) : Counted Bool :=
  if a = b then ⟨true, 8⟩ else
    let result := if (P.pt a).1 < (P.pt b).1 then VisibilityReports.test F sides a b else VisibilityReports.test F sides b a
    ⟨result.out, result.steps + 12⟩

private theorem checkSightPair_exact (S : PolygonSides P R) (F : FanModel P R) (a b : Fin n) :
    (checkSightPair F S.sides.toList a b).out = true ↔ Sees R (P.pt a) (P.pt b) := by
  by_cases he : a = b
  · subst b
    have ha := S.vertices a
    have hIn : P.pt a ∈ R := by simpa only [S.closed.closure_eq] using frontier_subset_closure ha
    simp [checkSightPair, Sees, hIn]
  · by_cases hOrder : (P.pt a).1 < (P.pt b).1
    · simp [checkSightPair, he, hOrder, VisibilityReports.test_out S F]
    · have hn : (P.pt b).1 ≠ (P.pt a).1 := fun h => he (F.horizontal h.symm)
      have hReverse := lt_of_le_of_ne (le_of_not_gt hOrder) hn
      have hSees : Sees R (P.pt b) (P.pt a) ↔ Sees R (P.pt a) (P.pt b) := by rw [Sees, Sees, segment_symm]
      simp only [checkSightPair, ite_eq_right he, ite_eq_right hOrder, VisibilityReports.test_out S F, hReverse,
        true_and, hSees]

private theorem checkSightPair_steps (F : FanModel P R) (sides : List (Fin n × Fin n)) (a b : Fin n) :
    (checkSightPair F sides a b).steps ≤ 64 * sides.length + 52 := by
  by_cases he : a = b
  · simp [checkSightPair, he]
  · by_cases hOrder : (P.pt a).1 < (P.pt b).1
    · have h := VisibilityReports.test_steps F sides a b
      simp only [checkSightPair, ite_eq_right he, ite_eq_left hOrder]
      omega
    · have h := VisibilityReports.test_steps F sides b a
      simp only [checkSightPair, ite_eq_right he, ite_eq_right hOrder]
      omega

def prepareSightTable (S : PolygonSides P R) (F : FanModel P R) : Counted (SightTable P R) :=
  let sides := S.sides.toList
  let entries := Vector.ofFn fun a : Fin n => Vector.ofFn fun b : Fin n => (checkSightPair F sides a b).out
  ⟨⟨entries, fun a b => by simpa [entries] using checkSightPair_exact S F a b⟩,
    (64 * sides.length + 64) * (n * n) + 12 * n + 8 * sides.length + 8⟩

theorem prepareSightTable_charged (S : PolygonSides P R) (F : FanModel P R) :
    (∑ a : Fin n, ∑ b : Fin n, ((checkSightPair F S.sides.toList a b).steps + 12)) +
      12 * n + 8 * S.sides.toList.length + 8 ≤ (prepareSightTable S F).steps := by
  let factor := 64 * S.sides.toList.length + 64
  have hPair (a b : Fin n) : (checkSightPair F S.sides.toList a b).steps + 12 ≤ factor := by
    have h := checkSightPair_steps F S.sides.toList a b
    unfold factor
    omega
  have hGrid : (∑ a : Fin n, ∑ b : Fin n, ((checkSightPair F S.sides.toList a b).steps + 12)) ≤
      factor * (n * n) := calc
    _ ≤ ∑ _a : Fin n, ∑ _b : Fin n, factor :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hPair a b
    _ = _ := by simp; ac_rfl
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hGrid _) _) _

theorem prepareSightTable_steps (S : PolygonSides P R) (F : FanModel P R) :
    (prepareSightTable S F).steps ≤ 300 * (n + 1) ^ 3 := by
  have hSides := S.card_le_three_mul F.horizontal F.generalPosition
  have hCells : n * n ≤ (n + 1) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
  have hCoeff : 64 * S.sides.card + 64 ≤ 192 * (n + 1) := by omega
  have hGrid := Nat.mul_le_mul hCoeff hCells
  rw [show 192 * (n + 1) * (n + 1) ^ 2 = 192 * (n + 1) ^ 3 by ring] at hGrid
  have hGrow : n + 1 ≤ (n + 1) ^ 3 := by
    rw [pow_succ']
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
  dsimp [prepareSightTable]
  rw [Finset.length_toList]
  omega

end
end ConvexLean.PolygonVisibility.ParentJournal
