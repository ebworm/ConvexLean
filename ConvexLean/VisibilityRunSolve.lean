import ConvexLean.VisibilitySearchEvents

/-! Use the boundary parent-run reporter for counting and area optimization. -/
namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)
open FanPrepare

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {S : PolygonSides P R} [NeZero n]

theorem reportWithRunSearch_polygon_steps (B : S.CyclicBoundary) (F : FanModel P R)
    (order : Fin n ≃ Fin n) (hn : 1 < n) (trees : ∀ r : Fin n, RootPaths P R r)
    (hNo : BoundaryNoncrossing (BoundaryOrder.ofEnumeration order hn) trees) :
    let r := reportWithRunSearch order hn trees F.generalPosition hNo
    r.out.Complete ∧ n ≤ r.out.edges.length ∧ r.out.edges.length = (visibleEdges P R).card ∧
      r.steps ≤ 800 * ((visibleEdges P R).card * (n.log2 + 2)) := by
  let r := reportWithRunSearch order hn trees F.generalPosition hNo
  let m := (visibleEdges P R).card
  obtain ⟨hComplete, hCount, hSteps⟩ := reportWithRunSearch_verified order hn trees F.generalPosition hNo F.horizontal
  have hCycle := B.report_edges F r.out hComplete
  change r.out.edges.length = m at hCount
  have hnM : n ≤ m := by rwa [← hCount]
  have hPos : 0 < m := (Nat.zero_lt_of_lt hn).trans_le hnM
  have hFee : 16 * (n.log2 + 1) + 124 ≤ 124 * (n.log2 + 2) := by omega
  have hMass : n + 2 * m ≤ 3 * m := by omega
  have hProduct := Nat.mul_le_mul hFee hMass
  rw [show (124 * (n.log2 + 2)) * (3 * m) = 372 * (m * (n.log2 + 2)) by ring] at hProduct
  have hLarge : m ≤ m * (n.log2 + 2) := Nat.le_mul_of_pos_right _ (by omega)
  change r.steps ≤ (16 * (n.log2 + 1) + 124) * (n + 2 * m) + 288 * n + 104 at hSteps
  refine ⟨hComplete, hCycle, hCount, ?_⟩
  change r.steps ≤ 800 * (m * (n.log2 + 2))
  omega

private theorem runSearchComplete (F : FanModel P R) (order : Fin n ≃ Fin n) (hn : 1 < n)
    (trees : ∀ r : Fin n, RootPaths P R r) (hNo : BoundaryNoncrossing (BoundaryOrder.ofEnumeration order hn) trees) :
    (reportWithRunSearch order hn trees F.generalPosition hNo).out.Complete :=
  (reportWithRunSearch_verified order hn trees F.generalPosition hNo F.horizontal).1

def countWithRunSearch (F : FanModel P R) (order : Fin n ≃ Fin n) (hn : 1 < n)
    (trees : ∀ r : Fin n, RootPaths P R r) (hNo : BoundaryNoncrossing (BoundaryOrder.ofEnumeration order hn) trees) :
    Counted ℕ :=
  let r := reportWithRunSearch order hn trees F.generalPosition hNo
  let result := countReported F r.out (runSearchComplete F order hn trees hNo)
  ⟨result.out, r.steps + result.steps + 2⟩

theorem countWithRunSearch_verified (B : S.CyclicBoundary) (F : FanModel P R)
    (order : Fin n ≃ Fin n) (hn : 1 < n) (trees : ∀ r : Fin n, RootPaths P R r)
    (hNo : BoundaryNoncrossing (BoundaryOrder.ofEnumeration order hn) trees) :
    let r := countWithRunSearch F order hn trees hNo
    (∃ cliques : Finset (Finset (Fin n)), (∀ s, s ∈ cliques ↔ VisibleClique R P s) ∧ r.out = cliques.card) ∧
    r.steps ≤ 48600001000 * ((visibleEdges P R).card * (n.log2 + 2)) := by
  let r := reportWithRunSearch order hn trees F.generalPosition hNo
  obtain ⟨hComplete, hCycle, hCard, hReport⟩ := reportWithRunSearch_polygon_steps B F order hn trees hNo
  have hPositive := (Nat.zero_lt_of_lt hn).trans_le hCycle
  have hCount := countReported_steps F r.out hComplete hCycle hPositive
  change r.out.edges.length = (visibleEdges P R).card at hCard
  rw [hCard] at hCount
  have hMass : 0 < (visibleEdges P R).card * (n.log2 + 2) := Nat.mul_pos (hCard ▸ hPositive) (by omega)
  refine ⟨countReported_cliques F r.out hComplete, ?_⟩
  change r.steps + (countReported F r.out hComplete).steps + 2 ≤ _
  change r.steps ≤ _ at hReport
  omega

def maximizeAreaWithRunSearch (support : AreaBuckets.SupportBatch) (F : FanModel P R)
    (order : Fin n ≃ Fin n) (hn : 1 < n) (trees : ∀ r : Fin n, RootPaths P R r)
    (hNo : BoundaryNoncrossing (BoundaryOrder.ofEnumeration order hn) trees) (size : Option ℕ) :
    Counted (Option (EmptyDagSolve.WeightedCandidate n)) :=
  let r := reportWithRunSearch order hn trees F.generalPosition hNo
  let result := runReportedArea support F r.out (runSearchComplete F order hn trees hNo) size
  ⟨result.out, r.steps + result.steps + 2⟩

theorem maximizeAreaWithRunSearch_verified (B : S.CyclicBoundary) (support : AreaBuckets.SupportBatch)
    (F : FanModel P R) (hCompact : IsCompact R) (order : Fin n ≃ Fin n) (hn : 1 < n)
    (trees : ∀ r : Fin n, RootPaths P R r) (hNo : BoundaryNoncrossing (BoundaryOrder.ofEnumeration order hn) trees)
    (size : Option ℕ) (hSize : ∀ t, size = some t → 3 ≤ t) :
    let result := maximizeAreaWithRunSearch support F order hn trees hNo size
    ContainedBest P R size result.out ∧
    result.steps ≤ (432 * support.factor + 14743801964) *
      ((visibleEdges P R).card * ((AreaRecurrence.layerCount size + 1) * (n.log2 + 4) ^ 4)) := by
  let r := reportWithRunSearch order hn trees F.generalPosition hNo
  let m := (visibleEdges P R).card
  let D := (AreaRecurrence.layerCount size + 1) * (n.log2 + 4) ^ 4
  let factor := 432 * support.factor + 14743800964
  obtain ⟨hComplete, hCycle, hCard, hReport⟩ := reportWithRunSearch_polygon_steps B F order hn trees hNo
  change r.out.edges.length = m at hCard
  change r.steps ≤ 800 * (m * (n.log2 + 2)) at hReport
  have hPositive := (Nat.zero_lt_of_lt hn).trans_le hCycle
  obtain ⟨hCorrect, hArea⟩ := runReportedArea_verified support F hCompact r.out hComplete size hSize hCycle hPositive
  have hBase : n.log2 + 2 ≤ (n.log2 + 4) ^ 4 := by
    calc
      n.log2 + 2 ≤ n.log2 + 4 := by omega
      _ ≤ (n.log2 + 4) ^ 4 := by rw [pow_succ]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have hD : n.log2 + 2 ≤ D := hBase.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hMass := Nat.mul_le_mul_left m hD
  have hPos : 0 < m * D := Nat.mul_pos (hCard ▸ hPositive) (by omega)
  have hExtra : r.steps + 2 ≤ 1000 * (m * D) := by omega
  refine ⟨hCorrect, ?_⟩
  change r.steps + (runReportedArea support F r.out hComplete size).steps + 2 ≤ (factor + 1000) * (m * D)
  change (runReportedArea support F r.out hComplete size).steps ≤ factor * (r.out.edges.length * D) at hArea
  rw [hCard] at hArea
  rw [Nat.add_mul]
  omega

end
end ConvexLean.PolygonVisibility.ParentJournal
