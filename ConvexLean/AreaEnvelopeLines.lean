import ConvexLean.AreaCellBands
import ConvexLean.AreaPlanarPrepare
import ConvexLean.AreaCellEnvelope

/-! Sort the affine constraints by slope and retain the largest intercept
among equal slopes before building a counted intercept directory. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)
open scoped Classical

private def lineKey (line : AffineLine) : ℝ ×ₗ ℝ := toLex (line.slope, line.intercept)

private def lineLE (a b : AffineLine) : Bool := decide (lineKey a ≤ lineKey b)

private def compactLines : List AffineLine → Counted (List AffineLine)
  | [] => ⟨[], 4⟩
  | a :: rows =>
    let rest := compactLines rows
    let kept := match rest.out with
      | [] => [a]
      | b :: tail => if a.slope = b.slope then b :: tail else a :: b :: tail
    ⟨kept, rest.steps + 12⟩

private theorem compactLines_steps (rows : List AffineLine) :
    (compactLines rows).steps = 12 * rows.length + 4 := by
  induction rows with
  | nil => rfl
  | cons a tail ih =>
    simp only [compactLines, ih, List.length_cons, Nat.mul_succ]

private theorem compactLines_spec (rows : List AffineLine)
    (hSorted : rows.Pairwise (fun a b => lineKey a ≤ lineKey b)) :
    (compactLines rows).out.Pairwise (fun a b => a.slope < b.slope) ∧
      (compactLines rows).out.Sublist rows ∧
      ∀ l ∈ rows, ∃ r ∈ (compactLines rows).out, r.slope = l.slope ∧ l.intercept ≤ r.intercept := by
  induction rows with
  | nil => simp [compactLines]
  | cons a rows ih =>
    obtain ⟨hFirst, hTail⟩ := List.pairwise_cons.mp hSorted
    have hRestSpec := ih hTail
    cases hRest : (compactLines rows).out with
    | nil =>
      rw [hRest] at hRestSpec
      have hEmpty : rows = [] := List.eq_nil_iff_forall_not_mem.mpr fun l hl => by
        obtain ⟨r, hr, _⟩ := hRestSpec.2.2 l hl
        exact (List.not_mem_nil hr).elim
      subst rows
      simp [compactLines]
    | cons b tail =>
      rw [hRest] at hRestSpec
      obtain ⟨hStrict, hSub, hRep⟩ := hRestSpec
      have hOrdered := Prod.Lex.toLex_le_toLex'.mp
        (hFirst b (hSub.subset List.mem_cons_self))
      by_cases he : a.slope = b.slope
      · simp only [compactLines, hRest, ite_eq_left he]
        refine ⟨hStrict, hSub.cons a, ?_⟩
        intro l hl
        rcases List.mem_cons.mp hl with rfl | hl
        · exact ⟨b, List.mem_cons_self, he.symm, hOrdered.2 he⟩
        · exact hRep l hl
      · simp only [compactLines, hRest, ite_eq_right he]
        have hab : a.slope < b.slope := hOrdered.1.lt_of_ne he
        refine ⟨List.pairwise_cons.mpr ⟨?_, hStrict⟩, hSub.cons_cons a, ?_⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact hab
          · exact hab.trans ((List.pairwise_cons.mp hStrict).1 c hc)
        · intro l hl
          rcases List.mem_cons.mp hl with rfl | hl
          · exact ⟨l, List.mem_cons_self, rfl, le_rfl⟩
          · obtain ⟨r, hr, hR⟩ := hRep l hl
            exact ⟨r, List.mem_cons_of_mem a hr, hR⟩

structure RankedAffineLines (input : List AffineLine) where
  rows : Array AffineLine
  ordered : rows.toList.Pairwise (fun a b => a.slope < b.slope)
  size_le : rows.size ≤ input.length
  fromInput : ∀ r ∈ rows.toList, r ∈ input
  representative : ∀ l ∈ input, ∃ r ∈ rows.toList, r.slope = l.slope ∧ l.intercept ≤ r.intercept

def rankAffineLines (input : List AffineLine) : Counted (RankedAffineLines input) := by
  let sorted := Cost.sort lineLE 16 input
  let kept := compactLines sorted.out
  have hPerm : sorted.out.Perm input := Cost.sort_perm lineLE 16 input
  have hSorted : sorted.out.Pairwise (fun a b => lineKey a ≤ lineKey b) := by
    apply (Cost.sort_pairwise lineLE 16 input ?_ ?_).imp
    · simpa [lineLE]
    · intro a b c ha hb
      exact decide_eq_true (le_trans (of_decide_eq_true ha) (of_decide_eq_true hb) : lineKey a ≤ lineKey c)
    · intro a b
      rcases le_total (lineKey a) (lineKey b) with h | h <;> simp [lineLE, h]
  obtain ⟨hOrder, hSub, hRep⟩ := compactLines_spec sorted.out hSorted
  refine ⟨⟨kept.out.toArray, ?_, ?_, ?_, ?_⟩, sorted.steps + kept.steps + 8 * input.length + 8⟩
  · simpa only [kept, List.toList_toArray] using hOrder
  · simpa only [kept, List.size_toArray] using hSub.length_le.trans_eq hPerm.length_eq
  · intro r hr
    exact hPerm.mem_iff.mp (hSub.subset (by simpa only [kept, List.toList_toArray] using hr))
  · intro l hl
    simpa only [kept, List.toList_toArray] using hRep l (hPerm.mem_iff.mpr hl)

theorem rankAffineLines_steps (input : List AffineLine) :
    (rankAffineLines input).steps ≤ 132 * ((input.length + 1) * (input.length.log2 + 2)) + 12 := by
  let sorted := Cost.sort lineLE 16 input
  let capacity := (input.length + 1) * (input.length.log2 + 2)
  have hCapacity : (input.length.log2 + 2) * max 1 input.length ≤ capacity := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.max_le.mpr ⟨Nat.succ_pos _, Nat.le_succ _⟩)
  have hSort : sorted.steps ≤ 112 * capacity := (Cost.sort_steps_log lineLE 16 input).trans
    (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hCapacity)
  have hLen := (Nat.le_succ input.length).trans (Nat.le_mul_of_pos_right _ (by omega : 0 < input.length.log2 + 2))
  change input.length ≤ capacity at hLen
  have hSame : sorted.out.length = input.length := (Cost.sort_perm lineLE 16 input).length_eq
  change sorted.steps + (compactLines sorted.out).steps + 8 * input.length + 8 ≤ 132 * capacity + 12
  rw [compactLines_steps, hSame]
  omega

theorem RankedAffineLines.upper_bound_iff {lines : List AffineLine} (r : RankedAffineLines lines) (x y : ℝ) :
    (∀ l ∈ r.rows.toList, l.eval x ≤ y) ↔ (∀ l ∈ lines, l.eval x ≤ y) := by
  constructor
  · intro h l hl
    obtain ⟨p, hp, hSlope, hOffset⟩ := r.representative l hl
    have hEval : l.eval x ≤ p.eval x := by simp [AffineLine.eval, hSlope, hOffset]
    exact hEval.trans (h p hp)
  · exact fun h l hl => h l (r.fromInput l hl)

def RankedAffineLines.line {lines : List AffineLine} (r : RankedAffineLines lines) (i : Fin r.rows.size) : AffineLine :=
  r.rows[i.val]

def RankedAffineLines.terrain {lines : List AffineLine} (r : RankedAffineLines lines) :
    RaySearch.Terrain (Fin r.rows.size) where
  pt i := ((r.line i).slope, (r.line i).intercept)
  x_strict := by
    intro i j hij
    have hi : i.val < r.rows.toList.length := by simpa only [Array.length_toList] using i.isLt
    have hj : j.val < r.rows.toList.length := by simpa only [Array.length_toList] using j.isLt
    simpa [RankedAffineLines.line] using
      List.pairwise_iff_getElem.mp r.ordered i.val j.val hi hj hij

private theorem RankedAffineLines.intercept_eq {lines : List AffineLine}
    (r : RankedAffineLines lines) (i : Fin r.rows.size) (x : ℝ) :
    RaySearch.intercept x (r.terrain.pt i) = (r.line i).eval (-x) := by
  change (r.line i).intercept - x * (r.line i).slope = (r.line i).slope * -x + (r.line i).intercept
  ring

structure PreparedAffineLines (input : List AffineLine) where
  ranked : RankedAffineLines input
  directory : RayRank.Prepared ranked.terrain Finset.univ

def prepareAffineLines (input : List AffineLine) : Counted (PreparedAffineLines input) :=
  let ranked := rankAffineLines input
  let plan := preparePlanar ranked.out.terrain
  ⟨⟨ranked.out, plan.out.upper⟩, ranked.steps + plan.steps + 8⟩

theorem prepareAffineLines_steps (input : List AffineLine) :
    (prepareAffineLines input).steps ≤ 1136 * ((input.length + 1) * (input.length.log2 + 2)) + 20 := by
  let ranked := rankAffineLines input
  let cap := (input.length + 1) * (input.length.log2 + 2)
  let k := ranked.out.rows.size
  have hK : k ≤ input.length := ranked.out.size_le
  have hLog : k.log2 ≤ input.length.log2 := by
    by_cases ne : k = 0
    · simp [ne]
    · have hn : 0 < input.length := (Nat.pos_of_ne_zero ne).trans_le hK
      exact (Nat.le_log2 hn.ne').mpr ((Nat.log2_self_le ne).trans hK)
  have hBound : (k + 1) * (k.log2 + 2) ≤ cap :=
    Nat.mul_le_mul (Nat.add_le_add_right hK 1) (Nat.add_le_add_right hLog 2)
  have hPlan := (preparePlanar_steps ranked.out.terrain).trans (Nat.mul_le_mul_left 1004 hBound)
  have hSort := rankAffineLines_steps input
  change ranked.steps + (preparePlanar ranked.out.terrain).steps + 8 ≤ 1136 * cap + 20
  change ranked.steps ≤ 132 * cap + 12 at hSort
  omega

theorem PreparedAffineLines.slab_winner {input : List AffineLine} (plan : PreparedAffineLines input)
    {lo hi : ℝ} (hRange : lo < hi) (nonempty : input ≠ [])
    (hGap : ∀ t ∈ plan.directory.table.marks, t ≤ lo ∨ hi ≤ t) :
    ∃ i, (envelopeSlabWinner plan.directory lo hi).out = some i ∧ plan.ranked.line i ∈ input ∧
      ∀ x ∈ Set.Icc lo hi, ∀ l ∈ input, l.eval (-x) ≤ (plan.ranked.line i).eval (-x) := by
  cases hw : (envelopeSlabWinner plan.directory lo hi).out with
  | none =>
    have hEmpty := envelopeSlabWinner_correct plan.directory hRange hGap lo ⟨le_rfl, hRange.le⟩
    rw [hw] at hEmpty
    obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil input nonempty
    obtain ⟨r, hr, _⟩ := plan.ranked.representative l hl
    obtain ⟨j, hj, _⟩ := List.mem_iff_getElem.mp hr
    exact ((Finset.eq_empty_iff_forall_notMem.mp hEmpty)
      (⟨j, by simpa only [Array.length_toList] using hj⟩ : Fin plan.ranked.rows.size)
      (Finset.mem_univ _)).elim
  | some i =>
    have hi : plan.ranked.line i ∈ plan.ranked.rows.toList := Array.mem_toList_iff.mpr (Array.getElem_mem i.isLt)
    refine ⟨i, rfl, plan.ranked.fromInput _ hi, ?_⟩
    intro x hx l hl
    have hMax := envelopeSlabWinner_correct plan.directory hRange hGap x hx
    rw [hw] at hMax
    obtain ⟨r, hr, hSlope, hOffset⟩ := plan.ranked.representative l hl
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hr
    let j' : Fin plan.ranked.rows.size := ⟨j, by simpa only [Array.length_toList] using hj⟩
    have hEval : l.eval (-x) ≤ (plan.ranked.line j').eval (-x) := by
      have hAccess : plan.ranked.line j' = r := by
        simpa [RankedAffineLines.line] using he
      rw [hAccess]
      simp [AffineLine.eval, hSlope, hOffset]
    have hDom := hMax.max j' (Finset.mem_univ _)
    simp only [plan.ranked.intercept_eq] at hDom
    exact hEval.trans hDom

end ConvexLean.AreaEnvelope
