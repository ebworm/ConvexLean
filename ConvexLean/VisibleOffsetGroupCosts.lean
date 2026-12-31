import ConvexLean.VisibleGroupCosts
import ConvexLean.CutOffset

/-! The reach-group order proof in arbitrary dyadic cut coordinates. -/

namespace ConvexLean.CutSchedule.VisibleOffsetGroupCosts

open OccupiedCells VisibleTraces VisibleGroupCosts QueryAggregates
open OrderedGraph

private theorem left_first {G : OrderedGraph ℕ} {A : Arrays} {base : ℕ} (hX : G.Capped)
    (hM : Offset.Models G base A) (hR : ∀ x r, x < A.side → A.r x = some r → r < A.side)
    {h j x z : ℕ} (hx : x ∈ group A (leftActive A) (leftReach A) h j)
    (hz : z ∈ group A (leftActive A) (leftReach A) h j) (hLt : x < z) :
    (leftPair A x).1 ≤ (leftPair A z).1 := by
  have hPX := leftPair_valid (group_active hx)
  have hPZ := leftPair_valid (group_active hz)
  let r := (A.r x).getD x
  have hRBound : r < A.side := by
    cases e : A.r x with
    | none => simpa [r,e,leftPair] using hPX.2.1
    | some k => simpa [r,e] using hR x k hPX.2.1 e
  have hShare : x / blockWidth (VisibleSweep.height A) h = z / blockWidth (VisibleSweep.height A) h :=
    ((Finset.mem_filter.mp hx).2).trans ((Finset.mem_filter.mp hz).2).symm
  have hClass : spanClass (VisibleSweep.height A) (leftReach A x) = h :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
  have hSide : A.side ≤ 2 ^ VisibleSweep.height A :=
    (by omega : A.side ≤ 6 * A.side).trans (OfflineTimeTree.padHeight_fits A.side)
  have hReach : leftReach A x ≤ 2 ^ VisibleSweep.height A := by
    change max 1 (r-x) ≤ _
    omega
  have hSmall := blockWidth_spanClass_le (H := VisibleSweep.height A) (by simp [leftReach]) hReach
  rw [hClass] at hSmall
  have hzR : z < r := same_dyadic_block_lt_reach hLt (Nat.pow_pos (by decide)) hShare hSmall
  have hRSome : A.r x = some r := by
    cases e : A.r x with
    | none =>
      have he : r = x := by simp [r,e]
      omega
    | some k => simp [r,e]
  let cut := Offset.cut base A.side
  have hFX : G.firstAcross cut (base+x) = ((base+A.side+(leftPair A x).1 : ℕ) : WithTop ℕ) :=
    (hM.first hPX.2.1 hPX.1).mp hPX.2.2
  have hFZ : G.firstAcross cut (base+z) = ((base+A.side+(leftPair A z).1 : ℕ) : WithTop ℕ) :=
    (hM.first hPZ.2.1 hPZ.1).mp hPZ.2.2
  have hInt : G.lastInsideLeft cut (base+x) = ((base+r : ℕ) : WithBot ℕ) :=
    (hM.internalLeft hRBound hPX.2.1).mp hRSome
  have hF := (G.left_group_order hX (Nat.add_lt_add_left hLt base) (Nat.add_lt_add_left hzR base) hInt hFZ).1
  rw [hFX, hFZ] at hF
  exact Nat.le_of_add_le_add_left (WithTop.coe_le_coe.mp hF)

private theorem right_last {G : OrderedGraph ℕ} {A : Arrays} {base : ℕ} (hX : G.Capped)
    (hM : Offset.Models G base A) {first : ℕ → ℕ} {h j x z : ℕ}
    (hx : x ∈ group A (rightActive A first) (rightReach A) h j)
    (hz : z ∈ group A (rightActive A first) (rightReach A) h j) (hLt : x < z) :
    (rightPair A x).2 ≤ (rightPair A z).2 := by
  have hPX := rightPair_valid (group_active hx)
  have hPZ := rightPair_valid (group_active hz)
  let l := (A.l z).getD z
  have hShare : x / blockWidth (VisibleSweep.height A) h = z / blockWidth (VisibleSweep.height A) h :=
    ((Finset.mem_filter.mp hx).2).trans ((Finset.mem_filter.mp hz).2).symm
  have hClass : spanClass (VisibleSweep.height A) (rightReach A z) = h :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
  have hSide : A.side ≤ 2 ^ VisibleSweep.height A :=
    (by omega : A.side ≤ 6 * A.side).trans (OfflineTimeTree.padHeight_fits A.side)
  have hReach : rightReach A z ≤ 2 ^ VisibleSweep.height A := by
    have hZ : z < A.side := hPZ.1
    change max 1 (z-l) ≤ _
    omega
  have hSmall := blockWidth_spanClass_le (H := VisibleSweep.height A) (by simp [rightReach]) hReach
  rw [hClass] at hSmall
  have hlx : l < x := same_dyadic_block_gt_reach hLt (Nat.pow_pos (by decide)) hShare hSmall
  have hLSome : A.l z = some l := by
    cases e : A.l z with
    | none =>
      have he : l = z := by simp [l,e]
      omega
    | some k => simp [l,e]
  let cut := Offset.cut base A.side
  have hGX : G.lastAcross cut (base+A.side+x) = ((base+(rightPair A x).2 : ℕ) : WithBot ℕ) :=
    (hM.last hPX.2.2.2 hPX.1).mp hPX.2.1
  have hGZ : G.lastAcross cut (base+A.side+z) = ((base+(rightPair A z).2 : ℕ) : WithBot ℕ) :=
    (hM.last hPZ.2.2.2 hPZ.1).mp hPZ.2.1
  have hInt : G.firstInsideRight cut (base+A.side+z) = ((base+A.side+l : ℕ) : WithTop ℕ) :=
    (hM.internalRight (hlx.trans hPX.1) hPZ.1).mp hLSome
  have hG := (G.right_group_order_original hX (Nat.add_lt_add_left hLt _) (Nat.add_lt_add_left hlx _) hInt hGX).1
  rw [hGX,hGZ] at hG
  exact Nat.le_of_add_le_add_left (WithBot.coe_le_coe.mp hG)

theorem marks_total {G : OrderedGraph ℕ} {base : ℕ} (A : Arrays) (first : ℕ → ℕ) (hX : G.Capped)
    (hM : Offset.Models G base A) (hR : ∀ x r, x < A.side → A.r x = some r → r < A.side) :
    total (VisibleSweep.height A) (VisibleSweep.marks A first) ≤ leftCharge A + rightCharge A first +
      11 * 2 ^ VisibleSweep.height A + total (VisibleSweep.height A) (lowerExceptions A first) :=
  marks_total_at_cut A first
    (fun _ _ _ _ _ hx _ hz hlt => left_first hX hM hR hx hz hlt)
    (fun _ _ _ _ _ hx _ hz hlt => right_last hX hM hx hz hlt)

end ConvexLean.CutSchedule.VisibleOffsetGroupCosts
