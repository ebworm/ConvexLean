import ConvexLean.VisibleVertexCharges

/-! Sum the per-vertex reach ledger across the two sibling orientations.
    Every initial or upper-endpoint mark is charged to a real vertex. -/

namespace ConvexLean.CutSchedule.VisibleReachSum

open DyadicCuts OrderedGraph CutAmortization OccupiedCells VisibleGroupCosts VisibleVertexCharges
open scoped BigOperators

private theorem active_real {n H : ℕ} {G : OrderedGraph (Fin n)}
    (tables : CutIndex H → Arrays) (first : Fin n → Fin n)
    (hs : ∀ i, (tables i).side = side i) (hM : ∀ i, Offset.Models G.padNat (base i) (tables i))
    (b : Side) (i : CutIndex H) (x : ℕ)
    (hx : x ∈ active b (tables i) (VisibleOffset.localFirst i first)) : origin b i+x < n := by
  have hSeen : Seen tables first b (origin b i+x) i :=
    ⟨Nat.le_add_right .., by simpa using hx⟩
  cases b with
  | left =>
    obtain ⟨_,_,hE⟩ := seen_left_edge (hs i) (hM i) hSeen
    obtain ⟨hu,_,_⟩ := hE
    exact hu
  | right =>
    obtain ⟨_,_,hE⟩ := seen_right_edge (hs i) (hM i) hSeen
    obtain ⟨_,hu,_⟩ := hE
    exact hu

theorem charge_reorder {n H : ℕ} {G : OrderedGraph (Fin n)}
    (tables : CutIndex H → Arrays) (first : Fin n → Fin n)
    (hs : ∀ i, (tables i).side = side i) (hM : ∀ i, Offset.Models G.padNat (base i) (tables i))
    (b : Side) (f : CutIndex H → ℕ → ℕ) :
    (∑ i, ∑ x ∈ active b (tables i) (VisibleOffset.localFirst i first), f i x) =
      ∑ u : Fin n, ((activeCuts tables first b u.val).map fun i => f i (u.val-origin b i)).sum := by
  classical
  have hCut (i : CutIndex H) :
      (∑ x ∈ active b (tables i) (VisibleOffset.localFirst i first), f i x) =
        ∑ u : Fin n, if Seen tables first b u.val i then f i (u.val-origin b i) else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun x hx => ⟨origin b i+x, active_real tables first hs hM b i x hx⟩) ?_ ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right .., by simpa using hx⟩
    · intro x hx z hz he
      exact Nat.add_left_cancel (congrArg Fin.val he)
    · intro u hu
      obtain ⟨hLo,hA⟩ := (Finset.mem_filter.mp hu).2
      exact ⟨u.val-origin b i,hA,Fin.ext (Nat.add_sub_of_le hLo)⟩
    · intro x _
      rw [Nat.add_sub_cancel_left]
  simp_rw [hCut]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  have hN : (activeCuts tables first b u.val).Nodup := (VisibleHierarchy.cutList_nodup H).filter _
  rw [← Finset.sum_filter, ← List.sum_toFinset _ hN]
  congr 1
  ext i
  simp [mem_activeCuts]

private theorem visit_residual {n H : ℕ} (tables : CutIndex H → Arrays) (first : Fin n → Fin n)
    (hs : ∀ i, (tables i).side = side i) {b : Side} {u : ℕ} {i : CutIndex H} (h : Seen tables first b u i) :
    (visit tables b u i).residual = spanClass i.1.val (distance b (side i) (u-origin b i)) := by
  let x := u-origin b i
  have hx : x < side i := by rw [← hs i]; exact active_lt h.2
  have hD : 1 ≤ distance b (side i) x ∧ distance b (side i) x ≤ side i := by
    cases b <;> simp only [distance] <;> omega
  change spanClass i.1.val (min (side i) (max 1 (distance b (side i) x))) = _
  rw [max_eq_right hD.1,min_eq_right hD.2]

private theorem distance_sum (b : Side) (h : ℕ) :
    (∑ x ∈ Finset.range (2^h), spanClass h (distance b (2^h) x)) ≤ 2 * 2^h := by
  cases b with
  | left =>
    refine Eq.trans_le ?_ (distance_charge_sum h)
    refine Finset.sum_bij' (fun x _ => 2^h-1-x) (fun x _ => 2^h-1-x) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      have hX := Finset.mem_range.mp hx
      exact Finset.mem_range.mpr (by omega)
    · intro x hx
      have hX := Finset.mem_range.mp hx
      exact Finset.mem_range.mpr (by omega)
    · intro x hx
      have hX := Finset.mem_range.mp hx
      omega
    · intro x hx
      have hX := Finset.mem_range.mp hx
      omega
    · intro x hx
      have hX := Finset.mem_range.mp hx
      congr 1
      simp only [distance]
      omega
  | right => exact distance_charge_sum h

private theorem distance_charge_core {H : ℕ} (b : Side) :
    (∑ i : CutIndex H, ∑ x ∈ Finset.range (side i), spanClass i.1.val (distance b (side i) x)) ≤ H*2^H := by
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ _h : Fin H, 2 ^ H := by
      apply Finset.sum_le_sum
      intro h _
      simp only [side, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      apply (Nat.mul_le_mul_left _ (distance_sum b h.val)).trans
      have he : (H - (h.val+1)) + (h.val+1) = H := by have := h.isLt; omega
      rw [← Nat.pow_succ', ← Nat.pow_add, he]
    _ = _ := by simp

theorem count_cuts_bound {n H : ℕ} {G : OrderedGraph (Fin n)}
    (tables : CutIndex H → Arrays) (first : Fin n → Fin n)
    (hs : ∀ i, (tables i).side = side i) (hM : ∀ i, Offset.Models G.padNat (base i) (tables i))
    (b : Side) :
    (∑ u : Fin n, (activeCuts tables first b u.val).length) ≤ H*2^H := by
  calc
    _ = ∑ i, (active b (tables i) (VisibleOffset.localFirst i first)).card := by
      simpa using (charge_reorder tables first hs hM b (fun _ _ => 1)).symm
    _ ≤ ∑ i, side i := by
      apply Finset.sum_le_sum
      intro i _
      exact (Finset.card_le_card (t := Finset.range (side i)) fun x hx =>
        Finset.mem_range.mpr (hs i ▸ active_lt hx)).trans_eq (Finset.card_range _)
    _ ≤ _ := VisibleHierarchyCosts.cutList_side_budget H

theorem residuals_total {n H : ℕ} {G : OrderedGraph (Fin n)}
    (tables : CutIndex H → Arrays) (first : Fin n → Fin n)
    (hs : ∀ i, (tables i).side = side i) (hM : ∀ i, Offset.Models G.padNat (base i) (tables i))
    (b : Side) :
    (∑ u : Fin n, ((activeCuts tables first b u.val).map fun i => (visit tables b u i).residual).sum) ≤ H*2^H := by
  calc
    _ = ∑ u : Fin n, ((activeCuts tables first b u.val).map fun i =>
      spanClass i.1.val (distance b (side i) (u.val-origin b i))).sum := by
      apply Finset.sum_congr rfl
      intro u _
      congr 1
      apply List.map_congr_left
      intro i hi
      exact visit_residual tables first hs (mem_activeCuts.mp hi)
    _ = ∑ i, ∑ x ∈ active b (tables i) (VisibleOffset.localFirst i first),
      spanClass i.1.val (distance b (side i) x) :=
      (charge_reorder tables first hs hM b (fun i x => spanClass i.1.val (distance b (side i) x))).symm
    _ ≤ ∑ i, ∑ x ∈ Finset.range (side i), spanClass i.1.val (distance b (side i) x) := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.sum_le_sum_of_subset (fun x hx => Finset.mem_range.mpr (hs i ▸ active_lt hx))
    _ ≤ _ := distance_charge_core b

theorem span_total {n H : ℕ} {G : OrderedGraph (Fin n)} (hPad : n ≤ 2 ^ H)
    (tables : CutIndex H → Arrays) (first : Fin n → Fin n)
    (hs : ∀ i, (tables i).side = side i) (hM : ∀ i, Offset.Models G.padNat (base i) (tables i))
    (b : Side) :
    (∑ i, ∑ x ∈ active b (tables i) (VisibleOffset.localFirst i first),
      spanClass (VisibleSweep.height (tables i)) (reach b (tables i) x)) ≤ 5*(H*2^H) := by
  rw [charge_reorder tables first hs hM b]
  have hSum : ∑ u : Fin n, ((activeCuts tables first b u.val).map fun i =>
      spanClass (VisibleSweep.height (tables i)) (reach b (tables i) (u.val-origin b i))).sum ≤
      ∑ u : Fin n, (H+3*(activeCuts tables first b u.val).length+
        ((activeCuts tables first b u.val).map fun i => (visit tables b u i).residual).sum) :=
    Finset.sum_le_sum fun u _ => per_vertex tables first hs hM b u.val
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hSum
  rw [← Finset.mul_sum] at hSum
  have hCount := count_cuts_bound tables first hs hM b
  have hResidual := residuals_total tables first hs hM b
  have hN : n*H ≤ H*2^H := by rw [Nat.mul_comm n H]; exact Nat.mul_le_mul_left _ hPad
  omega

theorem all_reach_charge {n H : ℕ} {G : OrderedGraph (Fin n)} (hPad : n ≤ 2 ^ H)
    (tables : CutIndex H → Arrays) (first : Fin n → Fin n)
    (hs : ∀ i, (tables i).side = side i) (hM : ∀ i, Offset.Models G.padNat (base i) (tables i)) :
    VisibleHierarchyCosts.reachCharge tables first ≤ 26*(H*2^H) := by
  have hL := span_total hPad tables first hs hM .left
  have hR := span_total hPad tables first hs hM .right
  have hLCount := count_cuts_bound tables first hs hM .left
  have hRCount := count_cuts_bound tables first hs hM .right
  have hCountEq (b : Side) : (∑ u : Fin n, (activeCuts tables first b u.val).length) =
      ∑ i, (active b (tables i) (VisibleOffset.localFirst i first)).card := by
    simpa using (charge_reorder tables first hs hM b (fun _ _ => 1)).symm
  rw [hCountEq] at hLCount hRCount
  change (∑ i, (leftActive (tables i)).card) ≤ _ at hLCount
  change (∑ i, (rightActive (tables i) (VisibleOffset.localFirst i first)).card) ≤ _ at hRCount
  change (∑ i, ∑ x ∈ leftActive (tables i), spanClass (VisibleSweep.height (tables i)) (leftReach (tables i) x)) ≤ _ at hL
  change (∑ i, ∑ x ∈ rightActive (tables i) (VisibleOffset.localFirst i first),
    spanClass (VisibleSweep.height (tables i)) (rightReach (tables i) x)) ≤ _ at hR
  unfold VisibleHierarchyCosts.reachCharge leftCharge rightCharge
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Nat.mul_comm _ 3]
  simp_rw [← Finset.mul_sum]
  omega

theorem run_steps {n H : ℕ} {G : OrderedGraph (Fin n)} (hX : G.Capped) (hPad : n ≤ 2 ^ H)
    (tables : CutIndex H → Arrays) (first : Fin n → Fin n)
    (hs : ∀ i, (tables i).side = side i) (hM : ∀ i, Offset.Models G.padNat (base i) (tables i))
    (hR : ∀ i x r, x < (tables i).side → (tables i).r x = some r → r < (tables i).side) :
    (VisibleHierarchy.run tables first).steps ≤ 6000000*((H+1)*2^H) := by
  have h := VisibleHierarchyCosts.run_steps_modeled hX hPad tables hs hM hR first
  have hReach := all_reach_charge hPad tables first hs hM
  rw [Nat.add_mul] at h ⊢
  omega

theorem run_steps_input_size {n : ℕ} {G : OrderedGraph (Fin n)} (hX : G.Capped) (hn : 0 < n)
    (tables : CutIndex (n.log2+1) → Arrays) (first : Fin n → Fin n)
    (hs : ∀ i, (tables i).side = side i) (hM : ∀ i, Offset.Models G.padNat (base i) (tables i))
    (hR : ∀ i x r, x < (tables i).side → (tables i).r x = some r → r < (tables i).side) :
    (VisibleHierarchy.run tables first).steps ≤ 12000000*(n*(n.log2+2)) := by
  have hPad : n ≤ 2^(n.log2+1) := Nat.lt_log2_self.le
  have hGrid : (2 : ℕ)^(n.log2+1) ≤ 2*n := by
    rw [Nat.pow_succ,Nat.mul_comm 2 n]
    exact Nat.mul_le_mul_right _ (Nat.log2_self_le hn.ne')
  exact (run_steps hX hPad tables first hs hM hR).trans (by
    calc
      _ ≤ 6000000*((n.log2+2)*(2*n)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hGrid)
      _ = (6000000*2)*(n*(n.log2+2)) := by ac_rfl
      _ = _ := by rw [show 6000000*2 = (12000000 : ℕ) by decide])

end ConvexLean.CutSchedule.VisibleReachSum
