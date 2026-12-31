import ConvexLean.PackedStartsComplete
import ConvexLean.ShortStartsComplete
import ConvexLean.RankInput
import ConvexLean.SlopeTable
import ConvexLean.PoolIntervals

/-! Coordinate preparation, horizontal ranking, and the two choices of marked test. -/

noncomputable section

namespace ConvexLean.FastOrdinary

open Cost (Counted)
open StartWindows (TestMethod inRun)
open CrossingBound (pairSlopes)
open IntervalEndpoints (fastWindowSelector)

variable {n : ℕ}

def testWithTables (P : Input n) (method : TestMethod) (sorted : Bool → Array ℝ) :
    Counted (List (Fin n)) :=
  let select := fun tag => fastWindowSelector (inRun P tag) (sorted tag)
  match method with
  | .packed => PackedCounts.PackedStarts.complete P select sorted
  | .shortWords => ShortStarts.complete P select sorted

def solveRanked (P : Input n) (method : TestMethod) : Counted (List (Fin n)) :=
  let up := SlopeTable.run (inRun P false)
  let down := SlopeTable.run (inRun P true)
  let sorted := fun tag : Bool => if tag then down.out else up.out
  let result := testWithTables P method sorted
  ⟨result.out, up.steps + down.steps + result.steps + 20⟩

private theorem slope_tables (P : Input n) :
    (fun tag : Bool =>
      if tag then (SlopeTable.run (inRun P true)).out else (SlopeTable.run (inRun P false)).out) =
      fun tag => RayRank.sortedMarks (pairSlopes (inRun P tag)) := by
  funext tag
  cases tag <;> simp [SlopeTable.run_out]

theorem solveRanked_optimal (P : Input n) (method : TestMethod)
    (hx : Function.Injective fun i => (P.pt i).1)
    (hr : ∀ u v, (P.pt u).1 < (P.pt v).1 → u.val < v.val) :
    Optimal P (solveRanked P method).out := by
  let S := fun tag => pairSlopes (inRun P tag)
  let select := fun tag => fastWindowSelector (inRun P tag) (RayRank.sortedMarks (S tag))
  have hxTag (tag : Bool) : Function.Injective (fun i => ((inRun P tag).pt i).1) := by
    simpa only [StartWindows.inRun_x] using hx
  have hCover (tag : Bool) : StartWindows.SelectorCovers (inRun P tag) (select tag) := by
    exact IntervalEndpoints.fastWindowSelector_covers _ (hxTag tag)
  have hGlobal (tag : Bool) : StartWindows.SelectsGlobal (inRun P tag) (select tag) :=
    StartWindows.fastWindowSelector_selectsGlobal _ (hxTag tag)
  have hEdges (tag : Bool) (e : Scan.Edge (Fin n)) (he : Directions.Rightward (inRun P tag) e) :
      Directions.edgeSlope (inRun P tag) e ∈ S tag := by
    apply CrossingBound.edgeSlope_mem_pairSlopes
    intro hEq
    have hX : ((inRun P tag).pt e.1).1 = ((inRun P tag).pt e.2).1 :=
      congrArg (fun i => ((inRun P tag).pt i).1) hEq
    exact he.ne hX
  unfold solveRanked
  dsimp only
  rw [slope_tables]
  cases method with
  | packed => exact PackedCounts.PackedStarts.complete_optimal P select S hCover hGlobal hx hr hEdges
  | shortWords => exact ShortStarts.complete_optimal P select S hCover hGlobal hx hr hEdges

theorem solveRanked_steps (P : Input n) (method : TestMethod) :
    let S := fun tag => pairSlopes (inRun P tag)
    let sorted := fun tag => RayRank.sortedMarks (S tag)
    let main := testWithTables P method sorted
    (solveRanked P method).steps ≤ 3000 * ((n + 1) ^ 2 * StartWindows.wordBits n) + main.steps + 20 := by
  have hUp := SlopeTable.run_steps (inRun P false) _ (StartWindows.wordBits_pos n) (StartWindows.wordBits_bound n)
  have hDown := SlopeTable.run_steps (inRun P true) _ (StartWindows.wordBits_pos n) (StartWindows.wordBits_bound n)
  unfold solveRanked
  dsimp only
  rw [slope_tables]
  change (SlopeTable.run (inRun P false)).steps + (SlopeTable.run (inRun P true)).steps +
      (testWithTables P method (fun tag => RayRank.sortedMarks (pairSlopes (inRun P tag)))).steps + 20 ≤
    3000 * ((n + 1) ^ 2 * StartWindows.wordBits n) +
      (testWithTables P method (fun tag => RayRank.sortedMarks (pairSlopes (inRun P tag)))).steps + 20
  omega

theorem prepared_x_injective (P : Input n) :
    Function.Injective fun i => ((CoordinateCost.run P).out.pt i).1 := by
  rw [CoordinateCost.run_out]
  exact sheared_x_injective P

def run (P : Input n) (method : TestMethod) : Counted (List (Fin n)) :=
  let coords := CoordinateCost.run P
  let ranked := RankInput.run coords.out (prepared_x_injective P)
  let polygon := solveRanked ranked.out.input method
  ⟨polygon.out.map ranked.out.origin, coords.steps + ranked.steps + polygon.steps + 6 * polygon.out.length + 16⟩

theorem run_optimal (P : Input n) (method : TestMethod) :
    Optimal P (run P method).out := by
  let ranked := (RankInput.run (CoordinateCost.run P).out (prepared_x_injective P)).out
  have h := solveRanked_optimal ranked.input method ranked.input_x_injective
    (fun _ _ h => ranked.ranks h)
  have hResult := ranked.optimal_back h
  change Optimal (CoordinateCost.run P).out (run P method).out at hResult
  rw [CoordinateCost.run_out] at hResult
  exact ⟨hResult.nodup, (ccw_sheared_iff P _).mp hResult.order,
    (position_sheared_iff P _).mp hResult.valid,
    fun t ht => hResult.best t ((position_sheared_iff P _).mpr ht)⟩

theorem run_steps (P : Input n) (method : TestMethod) :
    let coords := CoordinateCost.run P
    let R := (RankInput.run coords.out (prepared_x_injective P)).out
    let sorted := fun tag => RayRank.sortedMarks (pairSlopes (inRun R.input tag))
    (run P method).steps ≤ 3500 * ((n + 1) ^ 2 * StartWindows.wordBits n) +
      (testWithTables R.input method sorted).steps := by
  let coords := CoordinateCost.run P
  let ranked := RankInput.run coords.out (prepared_x_injective P)
  let Q := ranked.out.input
  let polygon := solveRanked Q method
  let sorted := fun tag => RayRank.sortedMarks (pairSlopes (inRun Q tag))
  let b := StartWindows.wordBits n
  let cap := (n + 1) ^ 2 * b
  have hb : 0 < b := StartWindows.wordBits_pos n
  have hn : n ≤ (n + 1) ^ 2 := by
    rw [pow_two]
    exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hMax : max 1 n ≤ (n + 1) ^ 2 := Nat.max_le.mpr ⟨Nat.pow_pos (by omega), hn⟩
  have hBase : (n + 1) ^ 2 ≤ cap := Nat.le_mul_of_pos_right _ hb
  have hN := hn.trans hBase
  have hOne := (Nat.le_max_left 1 n).trans (hMax.trans hBase)
  have hLog : n.log2 + 2 ≤ 2 * b := by
    by_cases hz : n = 0
    · simp [hz]
      omega
    · have ht : n < 2 ^ b := by
        have h := StartWindows.wordBits_bound n
        change 2 * n ≤ 2 ^ b at h
        omega
      have h := (Nat.log2_lt hz).mpr ht
      omega
  have hSort := RankInput.run_steps coords.out (prepared_x_injective P)
  change ranked.steps ≤ 112 * (n.log2 + 2) * max 1 n + 12 * n + 8 at hSort
  have hSortBound : 112 * (n.log2 + 2) * max 1 n ≤ 224 * cap := by
    calc
      _ ≤ (112 * (2 * b)) * (n + 1) ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hLog) hMax
      _ = _ := by unfold cap; ring
  have hCoord : coords.steps ≤ 100 * cap :=
    (CoordinateCost.run_steps P).trans (Nat.mul_le_mul_left _ hBase)
  have hMain : polygon.steps ≤ 3000 * cap + (testWithTables Q method sorted).steps + 20 :=
    solveRanked_steps Q method
  have hOpt := solveRanked_optimal Q method ranked.out.input_x_injective (fun _ _ h => ranked.out.ranks h)
  have hLen : polygon.out.length ≤ n := by
    have hs := polygon.out.toFinset.card_le_univ
    have hNo : polygon.out.Nodup := hOpt.nodup
    rwa [List.toFinset_card_of_nodup hNo, Fintype.card_fin] at hs
  change coords.steps + ranked.steps + polygon.steps + 6 * polygon.out.length + 16 ≤
    3500 * cap + (testWithTables Q method sorted).steps
  omega

end ConvexLean.FastOrdinary
