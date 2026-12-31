import ConvexLean.AreaSweepCells
import ConvexLean.AreaUpperCellMesh

/-! Construct positive bands for one upper-hull optimizer cell. -/
namespace ConvexLean.AreaEnvelope

open Cost (Counted)
open scoped Classical

noncomputable section

def prepareUpperSweepCell (r : ℝ) (site : Lift) (neighbors : List Lift) : Counted (List SweepBand) :=
  let sides := prepareCellBands r site neighbors
  let cell := prepareSweepCells sides.out
  ⟨cell.out, sides.steps + cell.steps + 8⟩

theorem prepareUpperSweepCell_geometry (r : ℝ) (S : Finset Lift) (site : Lift) (neighbors : List Lift) (base : Point)
    (hBase : ∀ v ∈ S, v ≠ site → value base v < value base site)
    (hTurn : ∀ a ∈ S, ∀ b ∈ S, a ≠ site → b ≠ site → a ≠ b → orient site.1 a.1 b.1 ≠ 0)
    (hSubset : ∀ v ∈ neighbors, v ∈ S ∧ v ≠ site)
    (hComplete : ∀ v ∈ S, v ≠ site → UpperHullEdge (S : Set Lift) site v → v ∈ neighbors) :
    let rB := prepareUpperSweepCell r site neighbors
    let region := Cell (queryRectangle r) (S : Set Lift) site
    (∀ b ∈ rB.out, b.closedRegion ⊆ region) ∧
    (∀ q ∈ region, (interior region).Nonempty → ∃ b ∈ rB.out, q ∈ b.closedRegion) ∧
    rB.out.Pairwise fun a b => Disjoint a.openRegion b.openRegion := by
  let sides := (prepareCellBands r site neighbors).out
  let strips := (prepareSweepCells sides).out
  let region := Cell (queryRectangle r) (S : Set Lift) site
  have hLocalEq := upperLocalCell_eq (queryRectangle r) S neighbors.toFinset site base hBase hTurn
    (fun v hv => hSubset v (List.mem_toFinset.mp hv)) (fun v hv hne hEdge => List.mem_toFinset.mpr (hComplete v hv hne hEdge))
  have hLocalMem : ∀ v ∈ neighbors, v ∈ upperLocalSites site neighbors.toFinset :=
    fun _ hv => Set.mem_insert_of_mem _ (List.mem_toFinset.mpr hv)
  have hs : {q | sides.Holds q} = region :=
    (prepareCellBands_correct r neighbors hLocalMem (coneGenerated_upperLocalSites site neighbors.toFinset)).trans hLocalEq
  obtain ⟨_, hLow, hHigh⟩ := prepareCellBands_counts r site neighbors
  obtain ⟨hBand, hInterior, hSeparated⟩ := prepareSweepCells_geometry sides hLow hHigh
  change (∀ b ∈ strips, b.closedRegion ⊆ {q | sides.Holds q}) at hBand
  change interior (⋃ b ∈ strips, b.closedRegion) = interior {q | sides.Holds q} at hInterior
  rw [hs] at hBand hInterior
  refine ⟨hBand, ?_, hSeparated⟩
  intro q hq hPositive
  have hClosed := cell_closed (queryRectangle_compact r).isClosed (S : Set Lift) site
  have hConvex := cell_convex (queryRectangle_convex r) (S : Set Lift) site
  have hRegion : closure (interior region) = region :=
    (hConvex.closure_interior_eq_closure_of_nonempty_interior hPositive).trans hClosed.closure_eq
  have hClosedUnion : IsClosed (⋃ b ∈ strips, b.closedRegion) :=
    AreaPointLocation.isClosed_union_list strips SweepBand.closedRegion (fun b _ => b.isClosed)
  have hCovered : region ⊆ ⋃ b ∈ strips, b.closedRegion := by
    rw [← hRegion, ← hInterior]
    exact closure_minimal interior_subset hClosedUnion
  change ∃ b ∈ strips, q ∈ b.closedRegion
  obtain ⟨b, hb, hIn⟩ := Set.mem_iUnion₂.mp (hCovered hq)
  exact ⟨b, hb, hIn⟩

private theorem log2_le_of_le {a b : ℕ} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases he : a = 0
  · simp [he]
  · exact (Nat.le_log2 ((Nat.pos_of_ne_zero he).trans_le h).ne').mpr ((Nat.log2_self_le he).trans h)

theorem prepareUpperSweepCell_budget (r : ℝ) (site : Lift) (neighbors : List Lift) :
    let k := neighbors.length
    let result := prepareUpperSweepCell r site neighbors
    result.out.length ≤ 2 * k + 10 ∧
    result.steps ≤ 1500 * ((k + 7) * ((k + 2).log2 + 5)) + 204 * k + 892 := by
  let k := neighbors.length
  let sides := prepareCellBands r site neighbors
  let b := sides.out.lower.length + sides.out.upper.length
  have hCap : b ≤ k + 2 := (prepareCellBands_counts r site neighbors).1
  have hBuild : sides.steps = 44 * k + 12 := prepareCellBands_steps r site neighbors
  obtain ⟨hSize, hFee⟩ := prepareSweepCells_budget sides.out
  have hPoly := Nat.mul_le_mul_left 1500 (Nat.mul_le_mul (Nat.add_le_add_right hCap 5)
    (Nat.add_le_add_right (log2_le_of_le hCap) 5))
  refine ⟨?_, ?_⟩
  · change (prepareSweepCells sides.out).out.length ≤ 2 * k + 10
    change (prepareSweepCells sides.out).out.length ≤ 2 * b + 6 at hSize
    omega
  change sides.steps + (prepareSweepCells sides.out).steps + 8 ≤ 1500 * ((k + 7) * ((k + 2).log2 + 5)) + 204 * k + 892
  change (prepareSweepCells sides.out).steps ≤ 1500 * ((b + 5) * (b.log2 + 5)) + 160 * b + 552 at hFee
  change 1500 * ((b + 5) * (b.log2 + 5)) ≤ 1500 * ((k + 7) * ((k + 2).log2 + 5)) at hPoly
  rw [hBuild]
  omega

end
end ConvexLean.AreaEnvelope
