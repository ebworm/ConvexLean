import ConvexLean.RayJobCharges
import ConvexLean.CutFamilyFlat

/-! Account for the actual calls of bottom-up cut preparation. -/

namespace ConvexLean.DyadicCuts

open Cost (Counted)
open CutSchedule RaySearch RayLayout RayPreprocess OrderedGraph
open scoped BigOperators

def subtreeCuts {H : ℕ} : (height : ℕ) → (hHeight : height ≤ H) →
    Fin (2 ^ (H - height)) → List (CutIndex H)
  | 0, _, _ => []
  | h + 1, hHeight, j =>
    ⟨⟨h, hHeight⟩, j⟩ :: (subtreeCuts h (by omega) (childBlock hHeight j false) ++
      subtreeCuts h (by omega) (childBlock hHeight j true))

theorem subtreeCuts_mem {H : ℕ} (height : ℕ) (hHeight : height ≤ H) (j : Fin (2 ^ (H - height)))
    (i : CutIndex H) : i ∈ subtreeCuts height hHeight j ↔
      i.1.val < height ∧ j.val * 2 ^ (height - (i.1.val + 1)) ≤ i.2.val ∧
        i.2.val < (j.val + 1) * 2 ^ (height - (i.1.val + 1)) := by
  induction height with
  | zero => simp [subtreeCuts]
  | succ h ih =>
    simp only [subtreeCuts, List.mem_cons, List.mem_append, ih, childBlock, Bool.false_eq_true, ite_false,
      ite_true, Nat.add_zero]
    by_cases hTop : i.1.val = h
    · obtain ⟨⟨d, hd⟩, k⟩ := i
      change d = h at hTop
      subst d
      simp only [Nat.lt_irrefl, Nat.sub_self, Nat.pow_zero, Nat.mul_one, Nat.lt_succ_self, true_and, false_and, or_false]
      constructor
      · intro he
        have hEq : k.val = j.val := congrArg (fun q : CutIndex H => q.2.val) he
        omega
      · rintro ⟨hLe, hLt⟩
        have hEq : k = j := Fin.ext (by omega)
        subst k
        rfl
    · have hDiff : i ≠ (⟨⟨h, hHeight⟩, j⟩ : CutIndex H) := by
        intro he
        exact hTop (congrArg (fun q : CutIndex H => q.1.val) he)
      by_cases hSm : i.1.val < h
      · have he : h + 1 - (i.1.val + 1) = h - (i.1.val + 1) + 1 := by omega
        have hj : i.1.val < h + 1 := by omega
        simp only [hDiff, false_or, hSm, hj, he, Nat.pow_succ', true_and]
        have hL : j.val * (2 * 2 ^ (h - (i.1.val + 1))) = 2 * j.val * 2 ^ (h - (i.1.val + 1)) := by ring
        have hR : (j.val + 1) * (2 * 2 ^ (h - (i.1.val + 1))) = (2 * j.val + 1 + 1) * 2 ^ (h - (i.1.val + 1)) := by ring
        rw [hL, hR]
        simp only [Nat.add_mul, Nat.one_mul]
        omega
      · have hNo : ¬ i.1.val < h + 1 := by omega
        simp [hDiff, hSm, hNo]

theorem subtreeCuts_nodup {H : ℕ} (height : ℕ) (hHeight : height ≤ H) (j : Fin (2 ^ (H - height))) :
    (subtreeCuts height hHeight j).Nodup := by
  induction height with
  | zero => simp [subtreeCuts]
  | succ h ih =>
    rw [subtreeCuts, List.nodup_cons, List.nodup_append]
    refine ⟨?_, ih _ _, ih _ _, ?_⟩
    · simp only [List.mem_append, subtreeCuts_mem, Nat.lt_irrefl, false_and, or_self, not_false_eq_true]
    · intro i hL j hR he
      subst j
      obtain ⟨_, _, hl⟩ := (subtreeCuts_mem _ _ _ _).mp hL
      obtain ⟨_, hr, _⟩ := (subtreeCuts_mem _ _ _ _).mp hR
      exact hl.not_ge hr

theorem subtreeCuts_root {H : ℕ} (i : CutIndex H) : i ∈ subtreeCuts H le_rfl (rootBlock H) := by
  rw [subtreeCuts_mem]
  simpa [rootBlock] using And.intro i.1.isLt i.2.isLt

theorem subtreeCuts_length {H : ℕ} (height : ℕ) (hHeight : height ≤ H) (j : Fin (2 ^ (H - height))) :
    (subtreeCuts height hHeight j).length + 1 = 2 ^ height := by
  induction height with
  | zero => rfl
  | succ h ih =>
    have hL := ih (by omega : h ≤ H) (childBlock hHeight j false)
    have hR := ih (by omega : h ≤ H) (childBlock hHeight j true)
    simp only [subtreeCuts, List.length_cons, List.length_append, Nat.pow_succ, Nat.mul_two]
    omega

theorem subtreeCuts_root_entries (H : ℕ) : (subtreeCuts H le_rfl (rootBlock H)).toFinset = Finset.univ := by
  classical
  exact Finset.eq_univ_of_forall fun i => List.mem_toFinset.mpr (subtreeCuts_root i)

theorem cutIndex_card_le (H : ℕ) : Fintype.card (CutIndex H) ≤ 2 ^ H := by
  classical
  rw [← Finset.card_univ, ← subtreeCuts_root_entries, List.toFinset_card_of_nodup (subtreeCuts_nodup _ _ _)]
  have h := subtreeCuts_length H le_rfl (rootBlock H)
  omega

theorem buildCrossing_steps {H : ℕ} (read : CutIndex H → Counted Arrays) (hSize : ∀ i, (read i).out.side = side i)
    (height : ℕ) (hHeight : height ≤ H) (j : Fin (2 ^ (H - height))) :
    (buildCrossing read height hHeight j).steps ≤ 260 * 2 ^ height * (height + 1) +
      ((subtreeCuts height hHeight j).map fun i => (read i).steps).sum := by
  induction height with
  | zero => simp [buildCrossing, subtreeCuts]
  | succ h ih =>
    let i : CutIndex H := ⟨⟨h, hHeight⟩, j⟩
    let L := buildCrossing read h (by omega) (childBlock hHeight j false)
    let R := buildCrossing read h (by omega) (childBlock hHeight j true)
    let input := Inside.install (read i).out L.out.inner R.out.inner
    let cut := Extremes.install input
    have hL := ih (by omega : h ≤ H) (childBlock hHeight j false)
    have hR := ih (by omega : h ≤ H) (childBlock hHeight j true)
    have hTable : input.side = 2 ^ h := hSize i
    have hInstalled : cut.out.side = 2 ^ h := hTable
    have hCut : cut.steps = 96 * 2 ^ h + 32 := by
      change (Extremes.install input).steps = _
      rw [Extremes.install_steps, hTable]
    have hJoin : (Inside.join cut.out L.out.inner R.out.inner).steps = 72 * 2 ^ h + 12 := by
      rw [Inside.join_steps, hInstalled]
    have hPower : 260 * 2 ^ (h + 1) * (h + 1 + 1) = 2 * (260 * 2 ^ h * (h + 1)) + 520 * 2 ^ h := by
      rw [Nat.pow_succ]
      ring
    have hp : 0 < (2 : ℕ) ^ h := Nat.pow_pos (by decide)
    simp only [buildCrossing, subtreeCuts, List.map_cons, List.map_append, List.sum_cons, List.sum_append]
    rw [hPower]
    change L.steps + R.steps + (read i).steps + cut.steps + (Inside.join cut.out L.out.inner R.out.inner).steps + 20 ≤
      2 * (260 * 2 ^ h * (h + 1)) + 520 * 2 ^ h + ((read i).steps + (
        ((subtreeCuts h (by omega) (childBlock hHeight j false)).map fun k => (read k).steps).sum +
        ((subtreeCuts h (by omega) (childBlock hHeight j true)).map fun k => (read k).steps).sum))
    change L.steps ≤ _ at hL
    change R.steps ≤ _ at hR
    rw [hCut, hJoin]
    omega

theorem prepareCrossing_steps {n : ℕ} (T : Terrain (Fin n)) (hX : T.visibilityGraph.Capped)
    (H : ℕ) (hPad : n ≤ 2 ^ H) : (prepareCrossing T H).steps ≤ 11000 * ((H + 1) * 2 ^ H) := by
  classical
  let dir := RayPreprocess.prepare T (atSlot n) atSlot_ordered 0 H
  let rev := RayPreprocess.prepare T.reverse (atMirror n (2 ^ H)) atMirror_ordered 0 H
  let read := readCrossing dir.out.directory rev.out.directory
  let A := (crossingFamily T hX H).arrays
  let first (v : Fin n) : Fin n := ⟨0, Nat.zero_lt_of_lt v.isLt⟩
  have hS (i : CutIndex H) := (crossingFamily T hX H).side_eq i
  have hM (i : CutIndex H) := (crossingFamily T hX H).models i
  have hEach (i : CutIndex H) := readCrossing_charge hX dir.out.directory rev.out.directory i (A i) (hS i) (hM i) first (fun _ => rfl)
  have hRead := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hEach i)
  change (∑ i, (read i).steps) ≤ ∑ i : CutIndex H, (3100 * side i + 260 *
    (VisibleGroupCosts.leftCharge (A i) + VisibleGroupCosts.rightCharge (A i) (VisibleOffset.localFirst i first)) + 24 * (H + 1)) at hRead
  have hSplit : (∑ i : CutIndex H, (3100 * side i + 260 *
      (VisibleGroupCosts.leftCharge (A i) + VisibleGroupCosts.rightCharge (A i) (VisibleOffset.localFirst i first)) + 24 * (H + 1))) =
      3100 * (∑ i : CutIndex H, side i) + 260 * VisibleHierarchyCosts.reachCharge A first +
      Fintype.card (CutIndex H) * (24 * (H + 1)) := by
    unfold VisibleHierarchyCosts.reachCharge
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rfl
  rw [hSplit] at hRead
  have hBudget := VisibleHierarchyCosts.cutList_side_budget H
  have hCharge := VisibleReachSum.all_reach_charge hPad A first hS hM
  have hReadCount := Nat.mul_le_mul_right (24 * (H + 1)) (cutIndex_card_le H)
  have hRhs : 2 ^ H * (24 * (H + 1)) = 24 * ((H + 1) * 2 ^ H) := by ring
  rw [hRhs] at hReadCount
  have hBuilt := buildCrossing_steps read (readCrossing_side _ _) H le_rfl (rootBlock H)
  rw [← List.sum_toFinset _ (subtreeCuts_nodup _ _ _), subtreeCuts_root_entries] at hBuilt
  have hDir := RayPreprocess.prepare_steps T (atSlot n) atSlot_ordered 0 H
  have hRev := RayPreprocess.prepare_steps T.reverse (atMirror n (2 ^ H)) atMirror_ordered 0 H
  have hRec : H * 2 ^ H ≤ (H + 1) * 2 ^ H := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hPos : 0 < (H + 1) * (2 : ℕ) ^ H := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide))
  have hMul : 260 * 2 ^ H * (H + 1) = 260 * ((H + 1) * 2 ^ H) := by ring
  rw [hMul] at hBuilt
  change dir.steps + rev.steps + (buildCrossing read H le_rfl (rootBlock H)).steps + 16 ≤ _
  change dir.steps ≤ 248 * (2 ^ H * (H + 1)) at hDir
  change rev.steps ≤ 248 * (2 ^ H * (H + 1)) at hRev
  rw [Nat.mul_comm (2 ^ H) (H + 1)] at hDir hRev
  omega

noncomputable def prepareFlatCrossing {n : ℕ} (T : Terrain (Fin n)) (hX : T.visibilityGraph.Capped)
    (H : ℕ) : Counted (CutFamily T.visibilityGraph H) :=
  let prepared := prepareCrossing T H
  let flat := Hierarchy.flatten H prepared.out
  let spec := Hierarchy.flatCutFamily (prepareCrossing_certified T hX H)
  ⟨⟨Hierarchy.flatAt flat.out, spec.side_eq, spec.models⟩, prepared.steps + flat.steps + 8⟩

theorem prepareFlatCrossing_steps {n : ℕ} (T : Terrain (Fin n)) (hX : T.visibilityGraph.Capped)
    (H : ℕ) (hPad : n ≤ 2 ^ H) : (prepareFlatCrossing T hX H).steps ≤ 11100 * ((H + 1) * 2 ^ H) := by
  have hCrossing := prepareCrossing_steps T hX H hPad
  have hFlat := Hierarchy.flatten_steps H (prepareCrossing T H).out
  rw [Nat.mul_assoc] at hFlat
  have hPos : 0 < (H + 1) * (2 : ℕ) ^ H := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide))
  change (prepareCrossing T H).steps + (Hierarchy.flatten H (prepareCrossing T H).out).steps + 8 ≤ _
  omega

theorem prepareFlatCrossing_steps_input {n : ℕ} (T : Terrain (Fin n)) (hX : T.visibilityGraph.Capped)
    (hn : 0 < n) : (prepareFlatCrossing T hX (n.log2 + 1)).steps ≤ 22200 * (n * (n.log2 + 2)) := by
  have h := prepareFlatCrossing_steps T hX (n.log2 + 1) Nat.lt_log2_self.le
  have hGrid : (2 : ℕ) ^ (n.log2 + 1) ≤ 2 * n := by
    rw [Nat.pow_succ, Nat.mul_comm 2 n]
    exact Nat.mul_le_mul_right _ (Nat.log2_self_le hn.ne')
  exact h.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hGrid)).trans_eq (by ring))

theorem prepareFlatCrossing_bounds {n : ℕ} (T : Terrain (Fin n)) (hX : T.visibilityGraph.Capped) (H : ℕ)
    (i : CutIndex H) : CutValuesBounded ((prepareFlatCrossing T hX H).out.arrays i) := by
  let hC := prepareCrossing_certified T hX H
  obtain ⟨A, hA, _, _⟩ := hC.lookup i.1.isLt i.2.isLt
  change CutValuesBounded (Hierarchy.flatAt (Hierarchy.flatten H (prepareCrossing T H).out).out i)
  rw [Hierarchy.flatten_at, hA, Option.getD_some]
  exact bounded_lookup (prepareCrossing_bounded T hX H) H i.1.val i.2.val hA

noncomputable def visibleSuffixCounts {n : ℕ} (T : Terrain (Fin n)) (hX : T.visibilityGraph.Capped)
    (first : Fin n → Fin n) : Counted (Array ℕ) :=
  let setup := prepareFlatCrossing T hX (n.log2 + 1)
  let query := VisibleHierarchy.run setup.out.arrays first
  ⟨query.out, setup.steps + query.steps + 4⟩

theorem visibleSuffixCounts_spec {n : ℕ} (T : Terrain (Fin n)) (hX : T.visibilityGraph.Capped)
    (first : Fin n → Fin n) (y : Fin n) :
    (visibleSuffixCounts T hX first).out.getD y.val 0 = (T.visibilityGraph.visiblePredecessors (first y) y).card := by
  let S := (prepareFlatCrossing T hX (n.log2 + 1)).out
  exact VisibleHierarchy.run_verified T.visibilityGraph hX Nat.lt_log2_self.le S.arrays S.side_eq S.models
    (fun i _ _ hy hg => (prepareFlatCrossing_bounds T hX _ i).last hy hg) first y

theorem visibleSuffixCounts_steps {n : ℕ} (T : Terrain (Fin n)) (hX : T.visibilityGraph.Capped)
    (hn : 0 < n) (first : Fin n → Fin n) :
    (visibleSuffixCounts T hX first).steps ≤ 12100000 * (n * (n.log2 + 2)) := by
  let S := (prepareFlatCrossing T hX (n.log2 + 1)).out
  have hA := prepareFlatCrossing_steps_input T hX hn
  have hQ := VisibleReachSum.run_steps_input_size hX hn S.arrays first S.side_eq S.models
    (fun i _ _ hx hr => (prepareFlatCrossing_bounds T hX _ i).internalLeft hx hr)
  have hx : 0 < n * (n.log2 + 2) := Nat.mul_pos hn (by omega)
  change (prepareFlatCrossing T hX (n.log2 + 1)).steps + (VisibleHierarchy.run S.arrays first).steps + 4 ≤ _
  omega

end ConvexLean.DyadicCuts
