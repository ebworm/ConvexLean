import ConvexLean.CutMarkCover
import ConvexLean.VisibleReachSum

/-! Occupied cells of the complete cut program and the measured all-cut rate. -/
namespace ConvexLean.CutSchedule.CutGridCosts

open OrderedGraph OccupiedCells CutMarkGeometry CutMarkOrder CutMarkCover
open VisibleGroupCosts OfflineTimeTree DyadicCuts
open scoped BigOperators

private theorem left_trace {G : OrderedGraph ℕ} {base : ℕ} {A : Arrays} (hX : G.Capped)
    (hM : Offset.Models G base A) (hR : ∀ x r, x < A.side → A.r x = some r → r < A.side)
    (hG : ∀ y x, A.g y = some x → x < A.side) (h j : ℕ) (i : Fin 2) :
    (leftMarks A h j i).length ≤ (group A (leftActive A) (leftReach A) h j).card ∧
      Inside (2 ^ VisibleSweep.height A) (leftMarks A h j i) ∧ ∃ dir, Monotone dir (leftMarks A h j i) := by
  let s := group A (leftActive A) (leftReach A) h j
  have ho : s.sort.Pairwise (fun x z => x ≤ z ∧ F A x ≤ F A z ∧ R A z ≤ R A x) := by
    apply (sorted_nat s).imp_of_mem
    intro x z hx hz he
    exact ⟨he.le,left_order hX hM hR (Finset.mem_sort _ |>.mp hx) (Finset.mem_sort _ |>.mp hz) he⟩
  have hBoth := initialization_and_C1 id (F A) (R A) ho
  fin_cases i
  · exact ⟨source_length ..,trace_inside hG _ _,true,trace_monotone (kind := .initial) hBoth.1⟩
  · exact ⟨source_length ..,trace_inside hG _ _,false,trace_monotone (kind := .change) hBoth.2⟩

private theorem right_trace {G : OrderedGraph ℕ} {base : ℕ} {A : Arrays} (hX : G.Capped)
    (hM : Offset.Models G base A) (hG : ∀ y x, A.g y = some x → x < A.side) (h j : ℕ) (i : Fin 3) :
    (rightMarks A h j i).length ≤ (group A (right A) (rightReach A) h j).card ∧
      Inside (2 ^ VisibleSweep.height A) (rightMarks A h j i) ∧ ∃ dir, Monotone dir (rightMarks A h j i) := by
  let s := group A (right A) (rightReach A) h j
  have ho : s.sort.Pairwise (fun x z => x < z ∧ G' A x ≤ G' A z ∧ L A z ≤ L A x) := by
    apply (sorted_nat s).imp_of_mem
    intro x z hx hz he
    exact ⟨he,right_order hX hM (Finset.mem_sort _ |>.mp hx) (Finset.mem_sort _ |>.mp hz) he⟩
  have hUp : s.sort.Pairwise (fun x z => x ≤ z ∧ G' A x ≤ G' A z) :=
    ho.imp fun hp => ⟨hp.1.le,hp.2.1⟩
  have hDown : s.sort.Pairwise (fun x z => L A z ≤ L A x ∧ G' A x ≤ G' A z) :=
    ho.imp fun hp => ⟨hp.2.2,hp.2.1⟩
  have hStrict : (s.sort.map (fun x => (x,G' A x))).Pairwise (fun x z => x.1 < z.1) :=
    (sorted_nat s).map _ (fun _ _ hp => hp)
  have hAtUp := right_endpoints id (G' A) hUp
  have hAtL := S1_endpoints (L A) (G' A) hDown 0
  have hAtR := S1_endpoints (L A) (G' A) hDown 1
  fin_cases i
  · exact ⟨source_length ..,trace_inside hG _ _,true,trace_strict_positions hStrict hAtUp⟩
  · exact ⟨source_length ..,trace_inside hG _ _,false,trace_monotone (kind := .split) (by
      simpa [sourceOrder,s,ascending] using hAtL)⟩
  · exact ⟨source_length ..,trace_inside hG _ _,false,trace_monotone (kind := .split) hAtR⟩

private theorem extra_trace {G : OrderedGraph ℕ} {base : ℕ} {A : Arrays}
    (hM : Offset.Models G base A) (hG : ∀ y x, A.g y = some x → x < A.side) (i : Fin 4) :
    (extraMarks A i).length ≤ 2 ^ VisibleSweep.height A ∧
      Inside (2 ^ VisibleSweep.height A) (extraMarks A i) ∧ ∃ dir, Monotone dir (extraMarks A i) := by
  have hA : (c2Sources A).card ≤ 2 ^ VisibleSweep.height A :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simpa using side_le A)
  have hB : (s2Sources A).card ≤ 2 ^ VisibleSweep.height A :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simpa using side_le A)
  have hRange : (Finset.range A.side).card ≤ 2 ^ VisibleSweep.height A := by simpa using side_le A
  have ho : (c2Sources A).sort.Pairwise
      (fun x z => x ≤ z ∧ (A.a z).getD A.side ≤ (A.a x).getD A.side) := by
    apply (sorted_nat _).imp_of_mem
    intro x z hx hz hlt
    exact ⟨hlt.le,c2_order hM (Finset.mem_sort _ |>.mp hx) (Finset.mem_sort _ |>.mp hz) hlt.le⟩
  have hBOrder : (s2Sources A).sort.Pairwise
      (fun x z => x ≤ z ∧ (A.b z).getD A.side ≤ (A.b x).getD A.side) := by
    apply (sorted_nat _).imp_of_mem
    intro x z hx hz hlt
    exact ⟨hlt.le,s2_order hM (Finset.mem_sort _ |>.mp hx) (Finset.mem_sort _ |>.mp hz) hlt.le⟩
  have hFixed : Monotone false ((Finset.range A.side).sort.map fun y => (y,0)) :=
    (sorted_nat _).map _ (fun _ _ hp => ⟨hp.le,le_rfl⟩)
  fin_cases i
  · exact ⟨(source_length ..).trans hA,trace_inside hG _ _,false,
      trace_monotone (kind := .change) (C2_marks id _ ho)⟩
  · exact ⟨(source_length ..).trans hB,trace_inside hG _ _,false,
      trace_monotone (kind := .split) (S2_endpoints id _ hBOrder 1)⟩
  · exact ⟨(source_length ..).trans hB,trace_inside hG _ _,false,trace_monotone (kind := .split) (by
      simpa [sourceOrder,ascending] using S2_endpoints id _ hBOrder 0)⟩
  · exact ⟨(source_length ..).trans hRange,trace_inside hG _ _,false,trace_monotone (kind := .split) hFixed⟩

private theorem left_charge_subset {A : Arrays} {whole : List Mark}
    (hCov : ∀ x ∈ whole, Grouped A (leftMarks A) x)
    (hT : ∀ h j i, (leftMarks A h j i).length ≤ (group A (leftActive A) (leftReach A) h j).card ∧
      Inside (2 ^ VisibleSweep.height A) (leftMarks A h j i) ∧ ∃ dir, Monotone dir (leftMarks A h j i)) :
    total (VisibleSweep.height A) whole ≤ 2 * (leftCharge A + 4 * 2 ^ VisibleSweep.height A) := by
  let H := VisibleSweep.height A
  have hG : leftActive A ⊆ Finset.range (2^H) := fun x hx => Finset.mem_range.mpr
    ((leftPair_valid hx).2.1.trans_le (side_le A))
  have hC := active_vertex_grid_bound H 2 0 (leftActive A) (leftReach A) id (leftMarks A) Fin.elim0 whole
    ((Finset.card_le_card hG).trans_eq (Finset.card_range _)) (fun x hx => Finset.mem_range.mp (hG hx))
    (fun h j i _ => hT h j i) (fun i => Fin.elim0 i) (fun x hx => Or.inl (hCov x hx))
  simpa [H,leftCharge] using hC

private theorem right_charge_subset {A : Arrays} {whole : List Mark}
    (hCov : ∀ x ∈ whole, Grouped A (rightMarks A) x)
    (hT : ∀ h j i, (rightMarks A h j i).length ≤ (group A (right A) (rightReach A) h j).card ∧
      Inside (2 ^ VisibleSweep.height A) (rightMarks A h j i) ∧ ∃ dir, Monotone dir (rightMarks A h j i)) :
    total (VisibleSweep.height A) whole ≤ 3 * (rightCharge A (fun _ => 0) + 4 * 2 ^ VisibleSweep.height A) := by
  let H := VisibleSweep.height A
  have hG : right A ⊆ Finset.range (2^H) := fun x hx => Finset.mem_range.mpr
    ((rightPair_valid hx).1.trans_le (side_le A))
  have hC := active_vertex_grid_bound H 3 0 (right A) (rightReach A) id (rightMarks A) Fin.elim0 whole
    ((Finset.card_le_card hG).trans_eq (Finset.card_range _)) (fun x hx => Finset.mem_range.mp (hG hx))
    (fun h j i _ => hT h j i) (fun i => Fin.elim0 i) (fun x hx => Or.inl (hCov x hx))
  simpa [H,rightCharge,right] using hC

theorem cutPlan_occupied {G : OrderedGraph ℕ} {base : ℕ} (A : Arrays) (hX : G.Capped)
    (hM : Offset.Models G base A) (hR : ∀ x r, x < A.side → A.r x = some r → r < A.side)
    (hG : ∀ y x, A.g y = some x → x < A.side) :
    (cutPlan A).out.q ≤ 3 * (leftCharge A + rightCharge A (fun _ => 0)) +
      32 * 2 ^ VisibleSweep.height A := by
  classical
  let H := VisibleSweep.height A
  let whole := marks (fun i => (program A).out.toArray[i]?) 0 H
  let left := whole.filter fun p => decide (Grouped A (leftMarks A) p)
  let right := whole.filter fun p => decide (Grouped A (rightMarks A) p)
  let extra := whole.filter fun p => decide (∃ i, p ∈ extraMarks A i)
  have hL := left_charge_subset (whole := left) (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2)
    (left_trace hX hM hR hG)
  have hR' := right_charge_subset (whole := right) (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2)
    (right_trace hX hM hG)
  have hE := active_vertex_grid_bound H 0 4 (∅ : Finset ℕ) id id (fun _ _ i => Fin.elim0 i)
    (extraMarks A) extra (by simp) (by simp) (fun _ _ i => Fin.elim0 i) (extra_trace hM hG)
    (fun x hx => Or.inr (of_decide_eq_true (List.mem_filter.mp hx).2))
  have hCov : ∀ p ∈ whole, p ∈ left ++ right ++ extra := by
    intro p hp
    rcases cover hG hp with h | h | h
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.mpr ⟨hp,decide_eq_true h⟩))
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨hp,decide_eq_true h⟩))
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hp,decide_eq_true h⟩)
  have hW := total_mono H hCov
  have hLR := total_append_le H left right
  have hAll := total_append_le H (left ++ right) extra
  have hQ : (cutPlan A).out.q = total H whole :=
    q_eq_total (fun i => (program A).out.toArray[i]?) 0 H
  change total H left ≤ 2 * (leftCharge A + 4 * 2 ^ H) at hL
  change total H right ≤ 3 * (rightCharge A (fun _ => 0) + 4 * 2 ^ H) at hR'
  change total H extra ≤ 0 * _ + 4 * (3 * 2 ^ H) at hE
  change (cutPlan A).out.q ≤ 3 * (leftCharge A + rightCharge A (fun _ => 0)) + 32 * 2 ^ H
  omega

theorem rightActive_zero {n H : ℕ} {G : OrderedGraph (Fin n)} (zero : Fin n) (hZero : zero.val = 0)
    (i : CutIndex H) (A : Arrays) (hs : A.side = side i) (hM : Offset.Models G.padNat (base i) A) :
    rightActive A (VisibleOffset.localFirst i (fun _ => zero)) = right A := by
  ext y
  constructor
  · intro hy
    obtain ⟨hY,_,hg⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hY,Nat.zero_le _,hg⟩
  · intro hy
    have hY := rightPair_valid hy
    have hg := (hM.last hY.2.2.2 hY.1).mp hY.2.1
    obtain ⟨_,hEdge⟩ := G.padNat.lastAcross_mem hg
    obtain ⟨_,hReal,_⟩ := hEdge
    change base i + A.side + y < n at hReal
    have hLocal : VisibleOffset.localFirst i (fun _ => zero) y = 0 := by
      rw [hs] at hReal
      simp [VisibleOffset.localFirst,hReal,hZero]
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hY.1, ?_, hY.2.2.2⟩
    rw [hLocal]
    exact Nat.zero_le _

theorem all_cutPlan_occupied {n H : ℕ} {G : OrderedGraph (Fin n)} (hn : 0 < n) (hX : G.Capped)
    (hPad : n ≤ 2^H) (tables : CutIndex H → Arrays) (hs : ∀ i, (tables i).side = side i)
    (hM : ∀ i, Offset.Models G.padNat (base i) (tables i))
    (hR : ∀ i x r, x < (tables i).side → (tables i).r x = some r → r < (tables i).side)
    (hG : ∀ i y x, (tables i).g y = some x → x < (tables i).side) :
    (∑ i, (cutPlan (tables i)).out.q) ≤ 494*(H*2^H) := by
  let zero : Fin n := ⟨0,hn⟩
  let first : Fin n → Fin n := fun _ => zero
  have hReach := VisibleReachSum.all_reach_charge hPad tables first hs hM
  have hDepth := VisibleHierarchyCosts.cutList_height_budget tables hs
  calc
    _ ≤ ∑ i, (3*(leftCharge (tables i) + rightCharge (tables i) (fun _ => 0)) +
        32*2^VisibleSweep.height (tables i)) := Finset.sum_le_sum fun i _ =>
        cutPlan_occupied (tables i) (OrderedGraph.padNat_capped hX) (hM i) (hR i) (hG i)
    _ = 3 * VisibleHierarchyCosts.reachCharge tables first + 32 * ∑ i, 2^VisibleSweep.height (tables i) := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
      unfold VisibleHierarchyCosts.reachCharge
      congr 1
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [rightCharge,rightCharge,rightActive_zero zero rfl i (tables i) (hs i) (hM i)]
      rfl
    _ ≤ _ := by rw [Nat.mul_assoc] at hDepth; omega

theorem all_runCut_steps {n H : ℕ} {G : OrderedGraph (Fin n)} (hn : 0 < n) (hX : G.Capped)
    (hPad : n ≤ 2^H) (tables : CutIndex H → Arrays) (hs : ∀ i, (tables i).side = side i)
    (hM : ∀ i, Offset.Models G.padNat (base i) (tables i))
    (hR : ∀ i x r, x < (tables i).side → (tables i).r x = some r → r < (tables i).side)
    (hG : ∀ i y x, (tables i).g y = some x → x < (tables i).side) :
    (∑ i, (runCut (tables i)).steps) ≤ 280000*(H*2^H) := by
  have hOccupied := all_cutPlan_occupied hn hX hPad tables hs hM hR hG
  have hSide := VisibleHierarchyCosts.cutList_side_budget H
  calc
    _ ≤ ∑ i, (544 * (cutPlan (tables i)).out.q + 9376 * side i) := Finset.sum_le_sum fun i _ => by
      have hRun := runCut_steps (tables i)
      have hPos : 0 < side i := Nat.pow_pos (by decide)
      rw [hs i] at hRun
      omega
    _ = 544 * (∑ i, (cutPlan (tables i)).out.q) + 9376 * ∑ i, side i := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by omega

theorem sparse_registry_steps {n H : ℕ} {G : OrderedGraph (Fin n)} (hn : 0 < n) (hX : G.Capped)
    (hPad : n ≤ 2^H) (tables : CutIndex H → Arrays) (hs : ∀ i, (tables i).side = side i)
    (hM : ∀ i, Offset.Models G.padNat (base i) (tables i))
    (hR : ∀ i x r, x < (tables i).side → (tables i).r x = some r → r < (tables i).side)
    (hG : ∀ i y x, (tables i).g y = some x → x < (tables i).side) :
    (SparseCutRuns.prepare n tables).steps ≤ 281000*(H*2^H) + 8*n+28 := by
  have h := SparseCutRuns.prepare_steps n tables hs hG
  have hRun := all_runCut_steps hn hX hPad tables hs hM hR hG
  omega

end ConvexLean.CutSchedule.CutGridCosts
