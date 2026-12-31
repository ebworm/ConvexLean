import ConvexLean.VisibleHierarchy
import ConvexLean.VisibleGroupCosts
import ConvexLean.VisibleOffsetGroupCosts

/-! The lower endpoints requiring their own mark are charged to real
    terrain vertices, once over all dyadic cuts. -/

namespace ConvexLean.CutSchedule.VisibleHierarchyCosts

open scoped BigOperators
open DyadicCuts VisibleGroupCosts OccupiedCells

theorem lowerExceptions_count {n H : ℕ} {A : Arrays} (i : CutIndex H) (first : Fin n → Fin n)
    (hSide : A.side = side i) :
    (lowerExceptions A (VisibleOffset.localFirst i first)).length ≤
      (VisibleAmortization.exceptional first i).card := by
  classical
  let first' := VisibleOffset.localFirst i first
  let active := (rightActive A first').filter fun y => 0 < first' y
  rw [lowerExceptions_length]
  change active.card ≤ _
  let origin := base i+side i
  have hInfo (y : ℕ) (hy : y ∈ active) :
      y < A.side ∧ origin+y < n ∧
      ∀ hy' : origin+y < n, 0 < (first ⟨origin+y,hy'⟩).val - base i ∧
        (first ⟨origin+y,hy'⟩).val - base i < A.side := by
    obtain ⟨hp, hPos⟩ := Finset.mem_filter.mp hy
    obtain ⟨hY, hF⟩ := Finset.mem_filter.mp hp
    have hLocal : first' y < A.side := hF.1.trans_lt hF.2
    have hGlobal : origin+y < n := by
      by_contra hn
      have hn' : ¬ base i+side i+y < n := hn
      have he : first' y = side i := by simp [first',VisibleOffset.localFirst,hn']
      rw [he] at hLocal
      omega
    refine ⟨Finset.mem_range.mp hY, hGlobal, fun hy' => ?_⟩
    simpa [first',VisibleOffset.localFirst,origin,hy'] using And.intro hPos hLocal
  let lift : {y : ℕ // y ∈ active} → Fin n := fun y => ⟨origin+y.val,(hInfo y.val y.property).2.1⟩
  have hInj : Function.Injective lift := by
    intro a b h
    exact Subtype.ext (Nat.add_left_cancel (congrArg Fin.val h))
  let map : {y : ℕ // y ∈ active} ↪ Fin n := ⟨lift,hInj⟩
  have hSub : active.attach.map map ⊆ VisibleAmortization.exceptional first i := by
    intro v hv
    obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨hy,hy',hF⟩ := hInfo y.val y.property
    obtain ⟨hLo,hHi⟩ := hF hy'
    have hPos : (first (map y)).val ∈ (Offset.cut (base i) (side i)).left := by
      change (first ⟨origin+y.val,hy'⟩).val ∈ Finset.Ico (base i) (base i+side i)
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hRight : (map y).val ∈ (Offset.cut (base i) (side i)).right :=
      Offset.right_mem.mpr (hSide ▸ hy)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (padded_left_iff i _).mp hPos, (padded_right_iff i _).mp hRight⟩
  exact (by simp : active.card = (active.attach.map map).card).trans_le (Finset.card_le_card hSub)

theorem exceptional_cut_cost {n H : ℕ} (hPad : n ≤ 2 ^ H) (tables : CutIndex H → Arrays)
    (first : Fin n → Fin n) (hSide : ∀ i, (tables i).side = side i) :
    (∑ i, total (VisibleSweep.height (tables i)) (lowerExceptions (tables i) (VisibleOffset.localFirst i first))) ≤
      (H+4)*n := by
  apply VisibleAmortization.extra_marks_cost hPad first
  · intro i
    simpa [VisibleSweep.height,hSide,side] using VisibleAmortization.cut_depth_le i
  · intro i
    exact lowerExceptions_count i first (hSide i)

theorem cutList_side_budget (H : ℕ) : (∑ i : CutIndex H, side i) ≤ H * 2 ^ H := by
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ h : Fin H, (2 : ℕ) ^ H := by
      apply Finset.sum_le_sum
      intro h _
      simp only [side, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Nat.pow_add]
      apply Nat.pow_le_pow_right (by decide)
      have hLt := h.isLt
      omega
    _ = _ := by simp

theorem cutList_height_budget {H : ℕ} (tables : CutIndex H → Arrays) (hSide : ∀ i, (tables i).side = side i) :
    (∑ i, (2 : ℕ) ^ VisibleSweep.height (tables i)) ≤ 13 * H * 2 ^ H := by
  calc
    _ ≤ ∑ i, 13 * side i := Finset.sum_le_sum fun i _ => by
      have hBound : (2 : ℕ) ^ VisibleSweep.height (tables i) ≤ 12 * side i + 1 := by
        rw [← hSide i]
        exact OfflineTimeTree.padHeight_size (tables i).side
      have hp : 0 < side i := Nat.pow_pos (by decide)
      omega
    _ ≤ _ := by
      rw [← Finset.mul_sum, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (cutList_side_budget H)

def reachCharge {n H : ℕ} (tables : CutIndex H → Arrays) (first : Fin n → Fin n) : ℕ :=
  ∑ i, (leftCharge (tables i) + rightCharge (tables i) (VisibleOffset.localFirst i first))

theorem run_steps_modeled {n H : ℕ} {G : OrderedGraph (Fin n)} (hX : G.Capped) (hPad : n ≤ 2 ^ H)
    (tables : CutIndex H → Arrays) (hSide : ∀ i, (tables i).side = side i)
    (hModel : ∀ i, Offset.Models G.padNat (base i) (tables i))
    (hR : ∀ i x r, x < (tables i).side → (tables i).r x = some r → r < (tables i).side)
    (first : Fin n → Fin n) :
    (VisibleHierarchy.run tables first).steps ≤ 25504 * reachCharge tables first +
      5000000 * ((H+1) * 2 ^ H) := by
  let first' := fun i : CutIndex H => VisibleOffset.localFirst i first
  let depths := fun i => VisibleSweep.height (tables i)
  let sideSize := fun i => (tables i).side
  let q := fun i => total (depths i) (VisibleSweep.marks (tables i) (first' i))
  let extras := fun i => total (depths i) (lowerExceptions (tables i) (first' i))
  have hSweep := VisibleHierarchy.run_steps tables first
  have hStep : ∑ i, ((VisibleSweep.run (tables i) (first' i)).steps+12*sideSize i+12) ≤
      ∑ i, (25504*q i+396424*sideSize i) := by
    apply Finset.sum_le_sum
    intro i _
    have h := VisibleSweep.run_steps_occupied (tables i) (first' i)
    have hPos : 0 < sideSize i := by rw [show sideSize i = side i from hSide i]; exact Nat.pow_pos (by decide)
    change (VisibleSweep.run (tables i) (first' i)).steps ≤ 25504*q i+366000*sideSize i+30400 at h
    omega
  have hStep' : ∑ i, ((VisibleSweep.run (tables i) (first' i)).steps+12*sideSize i+12) ≤
      25504 * (∑ i, q i) + 396424 * (∑ i, sideSize i) :=
    hStep.trans_eq (by simp [Finset.sum_add_distrib,Finset.mul_sum])
  have hQ : (∑ i, q i) ≤
      ∑ i, ((leftCharge (tables i) + rightCharge (tables i) (first' i)) + 11 * 2 ^ depths i + extras i) := by
    apply Finset.sum_le_sum
    intro i _
    exact VisibleOffsetGroupCosts.marks_total (tables i) (first' i) (OrderedGraph.padNat_capped hX)
      (hModel i) (hR i)
  have hQ' : (∑ i, q i) ≤ reachCharge tables first + 11 * (∑ i, 2 ^ depths i) + ∑ i, extras i :=
    hQ.trans_eq (by simp [reachCharge,first',Finset.sum_add_distrib,Finset.mul_sum])
  have hDepth : (∑ i, (2 : ℕ) ^ depths i) ≤ 13 * H * 2 ^ H := cutList_height_budget tables hSide
  have hExtra : (∑ i, extras i) ≤ (H+4)*n := exceptional_cut_cost hPad tables first hSide
  have hSideSum : (∑ i, sideSize i) ≤ H*2^H := by simpa only [sideSize,hSide] using cutList_side_budget H
  have hExtra' : H*n ≤ H*2^H := Nat.mul_le_mul_left _ hPad
  have hPow : 0 < (2 : ℕ) ^ H := Nat.pow_pos (by decide)
  rw [Nat.add_mul]
  rw [Nat.add_mul] at hExtra
  change (VisibleHierarchy.run tables first).steps ≤ 4*n+8 +
    ∑ i, ((VisibleSweep.run (tables i) (first' i)).steps+12*sideSize i+12) at hSweep
  rw [Nat.mul_assoc] at hDepth
  omega

end ConvexLean.CutSchedule.VisibleHierarchyCosts
