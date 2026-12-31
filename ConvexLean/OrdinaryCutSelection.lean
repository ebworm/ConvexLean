import ConvexLean.OrdinaryLocalWordPool
import ConvexLean.OrdinaryCutTrials

/-! Select recurring finite start marks while retaining their two original
    endpoint pairs through grouping and duplicate removal. -/
namespace ConvexLean.OrdinaryCutSelection

open Cost (Counted)
open GeometricWordSize
open ShortWordBridge (PreparedRank originEdge)
open ChainReplacement (Edge)
open OrdinaryWordAgenda (CutMark)
open OrdinaryCutTrials (TaggedCutMark)
open StartWindows (Mark RoundChoice block scaleWidth scaleWidth_pos scale)
open Prod.Lex
open WordArithmetic (Fraction)

variable {n : ℕ}

private def initialGap (d : Coordinates n) {Q : Input n} (R : RankInput.Ranked Q) (tag : Bool)
    (table : Array (Endpoints n)) (e : Edge n) : Counted (Option (CutMark n)) :=
  let query := (R.origin e.1,R.origin e.2)
  let loc := OrdinaryEndpointProbe.probe d tag query table
  ⟨table[loc.out]?.map (CutMark.mk e.2 query), loc.steps + 12⟩

noncomputable def legacyGap (d : Coordinates n) {P : Input n} (R : PreparedRank P) (tag : Bool)
    (table : Array (Endpoints n)) (e : Edge n) : Counted (Option ℝ) :=
  let cut := OrdinaryEndpointProbe.firstGap d tag (originEdge R e) table
  ⟨cut.out.map Fraction.value, cut.steps + 8⟩

private theorem initialGap_ref (d : Coordinates n) {P : Input n} (R : PreparedRank P) (tag : Bool)
    (table : Array (Endpoints n)) (e : Edge n) :
    (initialGap d R tag table e).out.map (CutMark.decode d tag) = (legacyGap d R tag table e).out.map (Mark.mk e.2) ∧
      (initialGap d R tag table e).steps ≤ (legacyGap d R tag table e).steps := by
  simp only [initialGap, legacyGap, OrdinaryEndpointProbe.firstGap, originEdge]
  cases he : table[(OrdinaryEndpointProbe.probe d tag (R.origin e.1, R.origin e.2) table).out]? with
  | none =>
    refine ⟨rfl, ?_⟩
    dsimp only
    omega
  | some next =>
    refine ⟨rfl, ?_⟩
    dsimp only
    omega

def initial (d : Coordinates n) {Q : Input n} (R : RankInput.Ranked Q) (tag : Bool)
    (table : Array (Endpoints n)) (width : ℕ) : Counted (List (CutMark n)) :=
  StartWindows.initialPayload (initialGap d R tag table) width

theorem initial_ref (d : Coordinates n) {P : Input n} (R : PreparedRank P) (tag : Bool)
    (table : Array (Endpoints n)) (width : ℕ) :
    let ref := StartWindows.initialMarksWith (legacyGap d R tag table) width
    (initial d R tag table width).out.map (CutMark.decode d tag) = ref.out ∧
      (initial d R tag table width).steps ≤ ref.steps :=
  StartWindows.initialPayload_ref (CutMark.decode d tag) _ _ width (initialGap_ref d R tag table)

private def blockKey (width : ℕ) (m : CutMark n) : ℕ := m.point.val / width

private def cutBlocks (width : ℕ) (marks : List (CutMark n)) : Counted (List (List (CutMark n))) :=
  StartWindows.sortedGroupsWith (fun a b => decide (blockKey width a ≤ blockKey width b))
    (fun a b => decide (blockKey width a = blockKey width b)) 24 24 marks

private theorem cutBlocks_ref (d : Coordinates n) (tag : Bool) (width : ℕ) (marks : List (CutMark n)) :
    let ref := StartWindows.blockGroups width (marks.map (CutMark.decode d tag))
    (cutBlocks width marks).out.map (List.map (CutMark.decode d tag)) = ref.out ∧
      (cutBlocks width marks).steps ≤ ref.steps := by
  have h := StartWindows.sortedGroupsWith_ref (CutMark.decode d tag) (block width)
    (fun a b => decide (blockKey width a ≤ blockKey width b)) (fun a b => decide (blockKey width a = blockKey width b))
    (fun _ _ => rfl) (fun _ _ => Iff.of_eq decide_eq_true_eq) 24 24 24 1 (by decide) (by decide) (by decide) marks
  simpa only [cutBlocks, StartWindows.blockGroups, Nat.one_mul] using h

private def slopeProducts (d : Coordinates n) (tag : Bool) (a b : CutMark n) : Counted (ℤ × ℤ) :=
  let left := (midpointExpr tag a.left a.right).run d.fraction
  let right := (midpointExpr tag b.left b.right).run d.fraction
  ⟨(left.out.num * right.out.den, right.out.num * left.out.den), left.steps + right.steps + 8⟩

private theorem slopeProducts_steps (d : Coordinates n) (tag : Bool) (a b : CutMark n) :
    (slopeProducts d tag a b).steps ≤ 2024 := by
  cases tag <;> simp [slopeProducts, midpointExpr, basePoint, fixedPoint, shearFactor, slopeExpr,
    WordArithmetic.Expr.run_steps, WordArithmetic.Expr.operations]

private theorem slopeProducts_lt (d : Coordinates n) (tag : Bool) (a b : CutMark n) :
    (slopeProducts d tag a b).out.1 < (slopeProducts d tag a b).out.2 ↔ (a.decode d tag).slope < (b.decode d tag).slope :=
  (Fraction.lt_iff_cross _ _).symm

private theorem slopeProducts_gt (d : Coordinates n) (tag : Bool) (a b : CutMark n) :
    (slopeProducts d tag a b).out.2 < (slopeProducts d tag a b).out.1 ↔ (b.decode d tag).slope < (a.decode d tag).slope :=
  (Fraction.lt_iff_cross _ _).symm

private def before (d : Coordinates n) (tag : Bool) (a b : CutMark n) : Counted Bool :=
  let test := slopeProducts d tag a b
  ⟨decide (a.point < b.point) || (a.point == b.point && decide (test.out.1 ≤ test.out.2)), test.steps + 16⟩

private def same (d : Coordinates n) (tag : Bool) (a b : CutMark n) : Counted Bool :=
  let test := slopeProducts d tag a b
  ⟨a.point == b.point && decide (test.out.1 = test.out.2), test.steps + 16⟩

private theorem before_steps (d : Coordinates n) (tag : Bool) (a b : CutMark n) : (before d tag a b).steps ≤ 2040 :=
  Nat.add_le_add_right (slopeProducts_steps d tag a b) 16

private theorem same_steps (d : Coordinates n) (tag : Bool) (a b : CutMark n) : (same d tag a b).steps ≤ 2040 :=
  Nat.add_le_add_right (slopeProducts_steps d tag a b) 16

private def markKey (m : Mark n) : Fin n ×ₗ ℝ := toLex (m.point,m.slope)

private theorem before_ref (d : Coordinates n) (tag : Bool) (a b : CutMark n) :
    (before d tag a b).out = decide (markKey (a.decode d tag) ≤ markKey (b.decode d tag)) := by
  have h := not_congr (slopeProducts_gt d tag a b)
  rw [not_lt, not_lt] at h
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  change (decide (a.point < b.point) || (a.point == b.point &&
      decide ((slopeProducts d tag a b).out.1 ≤ (slopeProducts d tag a b).out.2))) = true ↔
    toLex (a.point,(a.decode d tag).slope) ≤ toLex (b.point,(b.decode d tag).slope)
  rw [Prod.Lex.toLex_le_toLex]
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, h]

private theorem same_ref (d : Coordinates n) (tag : Bool) (a b : CutMark n) :
    (same d tag a b).out = true ↔ markKey (a.decode d tag) = markKey (b.decode d tag) := by
  have hEq : (slopeProducts d tag a b).out.1 = (slopeProducts d tag a b).out.2 ↔ (a.decode d tag).slope = (b.decode d tag).slope := by
    have hL := not_congr (slopeProducts_lt d tag a b)
    have hR := not_congr (slopeProducts_gt d tag a b)
    rw [not_lt, not_lt] at hL hR
    exact ⟨fun he => le_antisymm (hR.mp he.le) (hL.mp he.ge), fun he => le_antisymm (hR.mpr he.le) (hL.mpr he.ge)⟩
  change (a.point == b.point && decide ((slopeProducts d tag a b).out.1 = (slopeProducts d tag a b).out.2)) = true ↔
    toLex (a.point,(a.decode d tag).slope) = toLex (b.point,(b.decode d tag).slope)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, toLex_inj, Prod.mk.injEq, hEq]

private theorem heads_map {A B : Type} (f : A → B) (gs : List (List A)) :
    (gs.filterMap List.head?).map f = (gs.map (List.map f)).filterMap List.head? := by
  induction gs with
  | nil => rfl
  | cons g gs ih => cases g <;> simp [List.filterMap_cons, List.head?, ih]

private def unique (d : Coordinates n) (tag : Bool) (marks : List (CutMark n)) : Counted (List (CutMark n)) :=
  let gs := StartWindows.sortedGroupsWith (fun a b => (before d tag a b).out) (fun a b => (same d tag a b).out)
    2040 2040 marks
  ⟨gs.out.filterMap List.head?, gs.steps + 12 * gs.out.length + 12⟩

private theorem unique_ref (d : Coordinates n) (tag : Bool) (marks : List (CutMark n)) :
    let ref := StartWindows.uniqueMarks (marks.map (CutMark.decode d tag))
    (unique d tag marks).out.map (CutMark.decode d tag) = ref.out ∧
      (unique d tag marks).steps ≤ 256 * ref.steps := by
  let gs := StartWindows.sortedGroupsWith (fun a b => (before d tag a b).out) (fun a b => (same d tag a b).out)
    2040 2040 marks
  let oldGroups := StartWindows.sortedGroups markKey 24 (marks.map (CutMark.decode d tag))
  let ref := StartWindows.uniqueMarks (marks.map (CutMark.decode d tag))
  have h := StartWindows.sortedGroupsWith_ref (CutMark.decode d tag) markKey _ _ (before_ref d tag) (same_ref d tag)
    2040 2040 24 256 (by decide) (by decide) (by decide) marks
  have hG : gs.out.map (List.map (CutMark.decode d tag)) = oldGroups.out := h.1
  have hC : gs.steps ≤ 256 * oldGroups.steps := h.2
  have hLen : gs.out.length = oldGroups.out.length := by simpa only [List.length_map] using congrArg List.length hG
  have ⟨hOut, hCost⟩ := StartWindows.uniqueMarks_shape (marks.map (CutMark.decode d tag))
  have hRef : ref.out = oldGroups.out.filterMap List.head? := hOut
  have hFee : ref.steps = oldGroups.steps + 12 * oldGroups.out.length + 12 := hCost
  change (gs.out.filterMap List.head?).map (CutMark.decode d tag) = ref.out ∧ gs.steps + 12 * gs.out.length + 12 ≤ 256 * ref.steps
  rw [heads_map, hG, hRef, hLen, hFee]
  exact ⟨rfl, by omega⟩

noncomputable section

private def runGroups (d : Coordinates n) {P : Input n} (R : PreparedRank P) (tag : Bool)
    (table : Array (Endpoints n)) (width t : ℕ) (hWidth : 0 < width) :
    List (List (CutMark n)) → Counted (List (CutMark n))
  | [] => ⟨[], 4⟩
  | g :: gs =>
    let pool := OrdinaryLocalWordPool.roundPool d R tag width t hWidth g
    let picked := OrdinaryWordAgenda.windowCuts d R tag table pool.out
    let rest := runGroups d R tag table width t hWidth gs
    ⟨picked.out ++ rest.out,
      pool.steps + picked.steps + rest.steps + 12 * picked.out.length + 16 + 1040 * g.length⟩

private theorem runGroups_ref (d : Coordinates n) {P : Input n} (hd : d.Realizes P) (R : PreparedRank P) (tag : Bool)
    (table : Array (Endpoints n)) (width t : ℕ) (hWidth : 0 < width) (gs : List (List (CutMark n))) :
    let ref := StartWindows.runGroups (StartWindows.inRun R.input tag) (OrdinaryWordAgenda.window d R tag table)
      width t hWidth (gs.map (List.map (CutMark.decode d tag)))
    (runGroups d R tag table width t hWidth gs).out.map (CutMark.decode d tag) = ref.out ∧
      (runGroups d R tag table width t hWidth gs).steps ≤ 200000 * ref.steps := by
  induction gs with
  | nil => exact ⟨rfl, by change 4 ≤ 200000 * 4; decide⟩
  | cons g gs ih =>
    let Q := StartWindows.inRun R.input tag
    let pool := OrdinaryLocalWordPool.roundPool d R tag width t hWidth g
    let refPool := StartWindows.roundPool Q width t hWidth (g.map (CutMark.decode d tag))
    let picked := OrdinaryWordAgenda.windowCuts d R tag table pool.out
    let refPicked := OrdinaryWordAgenda.window d R tag table width t refPool.out
    let rest := runGroups d R tag table width t hWidth gs
    let refRest := StartWindows.runGroups Q (OrdinaryWordAgenda.window d R tag table) width t hWidth
      (gs.map (List.map (CutMark.decode d tag)))
    obtain ⟨hPoolOut, hPoolCost⟩ := OrdinaryLocalWordPool.roundPool_ref P R d hd tag width t hWidth g
    have hp : pool.out = refPool.out := hPoolOut
    have hPoolSteps : pool.steps ≤ 100000*refPool.steps := hPoolCost
    have ⟨hOut, hFee⟩ := OrdinaryWordAgenda.windowCuts_ref d R tag table width t pool.out
    have hPick : picked.out.map (CutMark.decode d tag) = refPicked.out := by
      calc
        _ = (OrdinaryWordAgenda.window d R tag table width t pool.out).out := hOut
        _ = _ := by rw [hp]
    have hPickFee : picked.steps ≤ refPicked.steps := by
      calc
        _ ≤ (OrdinaryWordAgenda.window d R tag table width t pool.out).steps := hFee
        _ = _ := by rw [hp]
    have hTail : rest.out.map (CutMark.decode d tag) = refRest.out := ih.1
    have hTailFee : rest.steps ≤ 200000 * refRest.steps := ih.2
    have hLen : picked.out.length = refPicked.out.length := by simpa only [List.length_map] using congrArg List.length hPick
    have hPool : 8 * g.length ≤ refPool.steps := by
      simpa only [refPool, List.length_map] using StartWindows.roundPool_charge_input Q width t hWidth (g.map (CutMark.decode d tag))
    simp only [List.map_cons, StartWindows.runGroups_cons_eq]
    change (picked.out ++ rest.out).map (CutMark.decode d tag) = refPicked.out ++ refRest.out ∧
      pool.steps + picked.steps + rest.steps + 12 * picked.out.length + 16 + 1040 * g.length ≤
        200000 * (refPool.steps + refPicked.steps + refRest.steps + 12 * refPicked.out.length + 16)
    rw [List.map_append, hPick, hTail, hLen]
    exact ⟨rfl, by omega⟩

private def pass (d : Coordinates n) {P : Input n} (R : PreparedRank P) (tag : Bool)
    (table : Array (Endpoints n)) (width t : ℕ) (hWidth : 0 < width) (marks : List (CutMark n)) :
    Counted (List (CutMark n)) :=
  let gs := cutBlocks width marks
  let next := runGroups d R tag table width t hWidth gs.out
  let final := unique d tag next.out
  ⟨final.out, gs.steps + next.steps + final.steps + 8⟩

private theorem pass_ref (d : Coordinates n) {P : Input n} (hd : d.Realizes P) (R : PreparedRank P) (tag : Bool)
    (table : Array (Endpoints n)) (width t : ℕ) (hWidth : 0 < width) (marks : List (CutMark n)) :
    let ref := StartWindows.startPass (StartWindows.inRun R.input tag) (OrdinaryWordAgenda.window d R tag table)
      width t hWidth (marks.map (CutMark.decode d tag))
    (pass d R tag table width t hWidth marks).out.map (CutMark.decode d tag) = ref.out ∧
      (pass d R tag table width t hWidth marks).steps ≤ 200000 * ref.steps := by
  let gs := cutBlocks width marks
  let refGs := StartWindows.blockGroups width (marks.map (CutMark.decode d tag))
  let next := runGroups d R tag table width t hWidth gs.out
  let refNext := StartWindows.runGroups (StartWindows.inRun R.input tag) (OrdinaryWordAgenda.window d R tag table) width t hWidth refGs.out
  have hG : gs.out.map (List.map (CutMark.decode d tag)) = refGs.out := (cutBlocks_ref d tag width marks).1
  have hGC : gs.steps ≤ refGs.steps := (cutBlocks_ref d tag width marks).2
  obtain ⟨hN, hNC⟩ := runGroups_ref d hd R tag table width t hWidth gs.out
  rw [hG] at hN hNC
  have hNext : next.out.map (CutMark.decode d tag) = refNext.out := hN
  have hNextCost : next.steps ≤ 200000 * refNext.steps := hNC
  obtain ⟨hU, hUC⟩ := unique_ref d tag next.out
  rw [hNext] at hU hUC
  change (unique d tag next.out).out.map (CutMark.decode d tag) = (StartWindows.uniqueMarks refNext.out).out ∧
    gs.steps + next.steps + (unique d tag next.out).steps + 8 ≤
      200000 * (refGs.steps + refNext.steps + (StartWindows.uniqueMarks refNext.out).steps + 8)
  exact ⟨hU, by omega⟩

private def iterate (d : Coordinates n) {P : Input n} (R : PreparedRank P) (tag : Bool)
    (table : Array (Endpoints n)) (load : ℕ) (hLoad : 0 < load) (marks : List (CutMark n)) : ℕ → Counted (List (CutMark n))
  | 0 => pass d R tag table (scaleWidth load 0) (scale 0) (scaleWidth_pos hLoad 0) marks
  | k + 1 =>
    let prior := iterate d R tag table load hLoad marks k
    let next := pass d R tag table (scaleWidth load (k + 1)) (scale (k + 1)) (scaleWidth_pos hLoad _) prior.out
    ⟨next.out, prior.steps + next.steps + 12⟩

private theorem iterate_ref (d : Coordinates n) {P : Input n} (hd : d.Realizes P) (R : PreparedRank P) (tag : Bool)
    (table : Array (Endpoints n)) (load : ℕ) (hLoad : 0 < load) (marks : List (CutMark n)) (last : ℕ) :
    let ref := StartWindows.iteratePasses (StartWindows.inRun R.input tag) (OrdinaryWordAgenda.window d R tag table)
      load hLoad (marks.map (CutMark.decode d tag)) last
    (iterate d R tag table load hLoad marks last).out.map (CutMark.decode d tag) = ref.out ∧
      (iterate d R tag table load hLoad marks last).steps ≤ 200000 * ref.steps := by
  induction last with
  | zero => exact pass_ref d hd R tag table _ _ _ _
  | succ k ih =>
    let prior := iterate d R tag table load hLoad marks k
    let refPrior := StartWindows.iteratePasses (StartWindows.inRun R.input tag) (OrdinaryWordAgenda.window d R tag table)
      load hLoad (marks.map (CutMark.decode d tag)) k
    have hPrev : prior.out.map (CutMark.decode d tag) = refPrior.out := ih.1
    have hPrevCost : prior.steps ≤ 200000 * refPrior.steps := ih.2
    obtain ⟨hStep, hStepCost⟩ := pass_ref d hd R tag table (scaleWidth load (k + 1)) (scale (k + 1)) (scaleWidth_pos hLoad _) prior.out
    rw [hPrev] at hStep hStepCost
    let next := pass d R tag table (scaleWidth load (k + 1)) (scale (k + 1)) (scaleWidth_pos hLoad _) prior.out
    let refNext := StartWindows.startPass (StartWindows.inRun R.input tag) (OrdinaryWordAgenda.window d R tag table)
      (scaleWidth load (k + 1)) (scale (k + 1)) (scaleWidth_pos hLoad _) refPrior.out
    have hNextCost : next.steps ≤ 200000 * refNext.steps := hStepCost
    change next.out.map (CutMark.decode d tag) = refNext.out ∧
      prior.steps + next.steps + 12 ≤ 200000 * (refPrior.steps + refNext.steps + 12)
    exact ⟨hStep, by omega⟩

def selectOne (d : Coordinates n) {P : Input n} (R : PreparedRank P) (tag : Bool)
    (table : Array (Endpoints n)) (load last : ℕ) (hLoad : 0 < load) : Counted (List (CutMark n)) :=
  let first := initial d R tag table (scaleWidth load 0)
  let result := iterate d R tag table load hLoad first.out last
  ⟨result.out, first.steps + result.steps + 12⟩

theorem selectOne_ref (d : Coordinates n) {P : Input n} (hd : d.Realizes P) (R : PreparedRank P) (tag : Bool)
    (table : Array (Endpoints n)) (load last : ℕ) (hLoad : 0 < load) :
    let first := StartWindows.initialMarksWith (legacyGap d R tag table) (scaleWidth load 0)
    let ref := StartWindows.iteratePasses (StartWindows.inRun R.input tag) (OrdinaryWordAgenda.window d R tag table)
      load hLoad first.out last
    (selectOne d R tag table load last hLoad).out.map (CutMark.decode d tag) = ref.out ∧
      (selectOne d R tag table load last hLoad).steps ≤ 200000 * (first.steps + ref.steps + 12) := by
  let first := initial d R tag table (scaleWidth load 0)
  let refFirst := StartWindows.initialMarksWith (legacyGap d R tag table) (scaleWidth load 0)
  obtain ⟨hFirst, hFee⟩ := initial_ref d R tag table (scaleWidth load 0)
  have hInitialCost : first.steps ≤ refFirst.steps := hFee
  obtain ⟨hOut, hCost⟩ := iterate_ref d hd R tag table load hLoad first.out last
  change first.out.map (CutMark.decode d tag) = refFirst.out at hFirst
  rw [hFirst] at hOut hCost
  let result := iterate d R tag table load hLoad first.out last
  let ref := StartWindows.iteratePasses (StartWindows.inRun R.input tag) (OrdinaryWordAgenda.window d R tag table) load hLoad refFirst.out last
  have hResult : result.steps ≤ 200000 * ref.steps := hCost
  change result.out.map (CutMark.decode d tag) = ref.out ∧ first.steps + result.steps + 12 ≤ 200000 * (refFirst.steps + ref.steps + 12)
  exact ⟨hOut, by omega⟩

def selectBoth (d : Coordinates n) {P : Input n} (R : PreparedRank P)
    (table : Bool → Array (Endpoints n)) (load last : ℕ) (hLoad : 0 < load) : Counted (List (TaggedCutMark n)) :=
  let up := selectOne d R false (table false) load last hLoad
  let down := selectOne d R true (table true) load last hLoad
  ⟨up.out.map (TaggedCutMark.mk false) ++ down.out.map (TaggedCutMark.mk true),
    up.steps + down.steps + 16 * up.out.length + 12 * down.out.length + 16⟩

end

end ConvexLean.OrdinaryCutSelection

namespace ConvexLean.OrdinaryCutSelection

open GeometricWordSize
open ShortWordBridge (PreparedRank)
open OrdinaryWordAgenda (CutMark)
open OrdinaryCutTrials (TaggedCutMark)
open StartWindows

variable {n : ℕ}

theorem selectOne_global (P : Input n) (d : Coordinates n) (hd : d.Realizes P) (R : PreparedRank P)
    (tag : Bool) (table : Array (Endpoints n))
    (hTable : table.map (OrdinaryPairTable.decode d tag) = (SlopeTable.run (inRun R.input tag)).out)
    (load last : ℕ) (hLoad : 0 < load) {mark : CutMark n}
    (hMark : mark ∈ (selectOne d R tag table load last hLoad).out) :
    mark.decode d tag ∈ globalMarks (inRun R.input tag) := by
  let Q := inRun R.input tag
  let selector := OrdinaryWordAgenda.window d R tag table
  let first := initialMarksWith (legacyGap d R tag table) (scaleWidth load 0)
  let ref := iteratePasses Q selector load hLoad first.out last
  have hOut : (selectOne d R tag table load last hLoad).out.map (CutMark.decode d tag) = ref.out :=
    (selectOne_ref d hd R tag table load last hLoad).1
  have hX : Function.Injective fun i => (Q.pt i).1 := by simpa only [Q, inRun_x] using R.input_x_injective
  have hGlobal : SelectsGlobal Q selector := by
    intro width t hT hWidth group hSame selected hm
    let pool := (roundPool Q width t hWidth group).out
    have hRef : (selector width t pool).out =
        (IntervalEndpoints.fastWindowSelector Q (table.map (OrdinaryPairTable.decode d tag)) width t pool).out :=
      (OrdinaryWordAgenda.window_ref P d hd R tag table width t pool).1
    change selected ∈ (selector width t pool).out at hm
    rw [hRef, hTable, SlopeTable.run_out] at hm
    exact fastWindowSelector_selectsGlobal Q hX width t hT hWidth group hSame selected hm
  have hMem : mark.decode d tag ∈ ref.out := hOut ▸ List.mem_map.mpr ⟨mark, hMark, rfl⟩
  change mark.decode d tag ∈ stageInput Q selector load hLoad first.out (last+1) at hMem
  rw [stageInput_out] at hMem
  exact startPass_global hGlobal _ _ (scale_ge_four last) _ _ hMem

theorem selectBoth_global (P : Input n) (d : Coordinates n) (hd : d.Realizes P) (R : PreparedRank P)
    (table : Bool → Array (Endpoints n))
    (hTable : ∀ tag, (table tag).map (OrdinaryPairTable.decode d tag) = (SlopeTable.run (inRun R.input tag)).out)
    (load last : ℕ) (hLoad : 0 < load) {mark : TaggedCutMark n}
    (hMark : mark ∈ (selectBoth d R table load last hLoad).out) :
    mark.mark.decode d mark.tag ∈ globalMarks (inRun R.input mark.tag) := by
  simp only [selectBoth, List.mem_append] at hMark
  rcases hMark with hUp | hDown
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hUp
    exact selectOne_global P d hd R false (table false) (hTable false) load last hLoad hm
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hDown
    exact selectOne_global P d hd R true (table true) (hTable true) load last hLoad hm

end ConvexLean.OrdinaryCutSelection
