import ConvexLean.CellGroupCharge

/-! The discrete logarithmic charges in Lemma 3.10. The reach-transfer
    hypothesis states that an edge crossing one active cut is internal
    at the next active ancestor. -/
namespace ConvexLean.CutAmortization

open scoped BigOperators
open OccupiedCells (spanClass)

private theorem log2_mono {a b : ℕ} (ha : 0 < a) (h : a ≤ b) : a.log2 ≤ b.log2 := by
  apply (Nat.le_log2 (ha.trans_le h).ne').mpr
  exact (Nat.log2_self_le ha.ne').trans h

structure Visit where
  height : ℕ
  reach : ℕ
  distance : ℕ
  reach_pos : 0 < reach
  reach_le : reach ≤ 2 ^ height
  distance_pos : 0 < distance
  distance_le : distance ≤ 2 ^ height

def Visit.cost (v : Visit) : ℕ := spanClass v.height v.reach

def Visit.residual (v : Visit) : ℕ := spanClass v.height v.distance

def distanceCharges : List Visit → ℕ
  | [] | [_] => 0
  | v :: w :: vs => v.residual + distanceCharges (w :: vs)

theorem vertex_charge_telescopes (v : Visit) (vs : List Visit)
    (hTransfer : (v :: vs).IsChain fun a b => a.distance ≤ b.reach) :
    ((v :: vs).map Visit.cost).sum + v.reach.log2 ≤
      ((v :: vs).getLast (by simp)).height + distanceCharges (v :: vs) := by
  induction vs generalizing v with
  | nil =>
    have hv := log2_mono v.reach_pos v.reach_le
    simp only [Nat.log2_two_pow] at hv
    simp [Visit.cost, spanClass, distanceCharges]
    omega
  | cons w ws ih =>
    have hD := log2_mono v.distance_pos v.distance_le
    have hR := log2_mono v.reach_pos v.reach_le
    simp only [Nat.log2_two_pow] at hD hR
    have hdw := log2_mono v.distance_pos (List.isChain_cons_cons.mp hTransfer).1
    have ht := ih w (List.isChain_cons_cons.mp hTransfer).2
    simp only [List.map_cons, List.sum_cons, List.getLast_cons_cons, distanceCharges, Visit.cost,
      Visit.residual, spanClass] at ht ⊢
    omega

theorem vertex_charge_le (H : ℕ) (vs : List Visit)
    (hHeight : ∀ v ∈ vs, v.height ≤ H) (hTransfer : vs.IsChain fun a b => a.distance ≤ b.reach) :
    (vs.map Visit.cost).sum ≤ H + distanceCharges vs := by
  cases vs with
  | nil => simp [distanceCharges]
  | cons v vs =>
    have hLast := hHeight ((v :: vs).getLast (by simp)) (List.getLast_mem (by simp))
    have h := vertex_charge_telescopes v vs hTransfer
    omega

theorem distance_charge_sum (H : ℕ) :
    (∑ d ∈ Finset.range (2 ^ H), spanClass H (d + 1)) ≤ 2 * 2 ^ H := by
  induction H with
  | zero => simp [spanClass]
  | succ H ih =>
    rw [Nat.pow_succ, Nat.mul_two, Finset.sum_range_add]
    have hLo : (∑ d ∈ Finset.range (2 ^ H), spanClass (H+1) (d + 1)) =
        (∑ d ∈ Finset.range (2 ^ H), spanClass H (d + 1)) + 2 ^ H := by
      have hEq (d : ℕ) (hd : d ∈ Finset.range (2 ^ H)) :
          spanClass (H+1) (d + 1) = spanClass H (d + 1) + 1 := by
        have h := log2_mono (Nat.succ_pos d) (Nat.succ_le_of_lt (Finset.mem_range.mp hd))
        rw [Nat.log2_two_pow] at h
        change (d + 1).log2 ≤ H at h
        change H + 1 - (d + 1).log2 = H - (d + 1).log2 + 1
        omega
      rw [Finset.sum_congr rfl hEq, Finset.sum_add_distrib]
      simp
    have hHi : (∑ d ∈ Finset.range (2 ^ H), spanClass (H+1) (2 ^ H + d + 1)) ≤ 2 ^ H := by
      have hEach (d : ℕ) : spanClass (H+1) (2 ^ H + d + 1) ≤ 1 := by
        have h := log2_mono (Nat.pow_pos (by decide : 0 < (2 : ℕ))) (show 2 ^ H ≤ 2 ^ H + d + 1 by omega)
        rw [Nat.log2_two_pow] at h
        unfold spanClass
        omega
      simpa using Finset.sum_le_sum (s := Finset.range (2 ^ H)) (g := fun _ => 1) (fun d _ => hEach d)
    omega

/-- There are `2^(H-h-1)` cuts of side `2^h`. Charging every left position
    at every cut costs at most `H * 2^H`; the reflected side has the same bound. -/
theorem all_cut_distance_charge (H : ℕ) :
    (∑ h ∈ Finset.range H, 2 ^ (H - (h+1)) * (∑ d ∈ Finset.range (2 ^ h), spanClass h (d+1))) ≤
      H * 2 ^ H := by
  calc
    _ ≤ ∑ _h ∈ Finset.range H, 2 ^ H := by
      apply Finset.sum_le_sum
      intro h hh
      apply (Nat.mul_le_mul_left _ (distance_charge_sum h)).trans
      have he : (H - (h+1)) + (h+1) = H := by have := Finset.mem_range.mp hh; omega
      rw [← Nat.pow_succ', ← Nat.pow_add, he]
    _ = _ := by simp

theorem summed_vertex_charges {U : Type*} (H : ℕ) (vertices : Finset U) (visits : U → List Visit)
    (hHeight : ∀ u ∈ vertices, ∀ v ∈ visits u, v.height ≤ H)
    (hTransfer : ∀ u ∈ vertices, (visits u).IsChain fun a b => a.distance ≤ b.reach) :
    (∑ u ∈ vertices, ((visits u).map Visit.cost).sum) ≤
      vertices.card * H + ∑ u ∈ vertices, distanceCharges (visits u) := by
  have hSum := Finset.sum_le_sum (s := vertices) (fun u hu =>
    vertex_charge_le H (visits u) (hHeight u hu) (hTransfer u hu))
  simpa [Finset.sum_add_distrib] using hSum

/-- Once the small right half lies in a larger left half, a crossing
    edge witnesses the next internal reach in the original vertex order. -/
theorem crossing_distance_le_next_reach (G : OrderedGraph ℕ) (small large : OrderedGraph.Cut ℕ)
    {u boundary successor r : ℕ} (hs : successor ∈ small.right) (he : G.edge u successor)
    (hStart : ∀ z ∈ small.right, boundary ≤ z) (hNest : small.right ⊆ large.left)
    (hLast : G.lastInsideLeft large u = (r : WithBot ℕ)) :
    boundary - u ≤ max 1 (r - u) := by
  have h := G.le_lastInsideLeft (hNest hs) he
  rw [hLast, WithBot.coe_le_coe] at h
  exact (Nat.sub_le_sub_right ((hStart successor hs).trans h) u).trans (le_max_right _ _)

def blockBase (u width : ℕ) : ℕ := (u / width) * width

theorem blockBase_bounds (u : ℕ) {width : ℕ} (hw : 0 < width) :
    blockBase u width ≤ u ∧ u < blockBase u width + width := by
  refine ⟨Nat.div_mul_le_self u width, ?_⟩
  have h := (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self (u / width))
  simpa only [blockBase, Nat.succ_mul] using h

theorem blockBase_eq_of_interval {u width b : ℕ} (hw : 0 < width)
    (hLo : b * width ≤ u) (hHi : u < b * width + width) : blockBase u width = b * width := by
  have hq := (Nat.le_div_iff_mul_le hw).mpr hLo
  have hr := (Nat.div_lt_iff_lt_mul hw).mpr (show u < (b+1) * width by simpa [Nat.add_mul] using hHi)
  unfold blockBase
  rw [show u / width = b by omega]

theorem blockBase_nest (u a k : ℕ) (hk : 0 < k) :
    blockBase u (a * k) ≤ blockBase u a ∧ blockBase u a + a ≤ blockBase u (a * k) + a * k := by
  let i := (u / a) / k
  have hI : i = u / (a * k) := Nat.div_div_eq_div_mul _ _ _
  have hl : i * k ≤ u / a := Nat.div_mul_le_self _ _
  have hr := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self i)
  have h₁ := Nat.mul_le_mul_right a hl
  have h₂ := Nat.mul_le_mul_right a (Nat.succ_le_of_lt hr)
  rw [hI, Nat.mul_assoc, Nat.mul_comm k a] at h₁
  rw [hI, Nat.succ_mul, Nat.mul_assoc, Nat.mul_comm k a, Nat.succ_mul] at h₂
  exact ⟨h₁, h₂⟩

/-- A dyadic cut containing `u` lies wholly inside the left half of any
    larger cut where `u` is in the left half. -/
theorem smaller_cut_in_larger_left (u h H : ℕ) (hh : h < H)
    (hLeft : u < blockBase u (2 ^ (H+1)) + 2 ^ H) :
    blockBase u (2 ^ (H+1)) ≤ blockBase u (2 ^ (h+1)) ∧
      blockBase u (2 ^ (h+1)) + 2 ^ (h+1) ≤ blockBase u (2 ^ (H+1)) + 2 ^ H := by
  let b := (u / 2 ^ (H + 1)) * 2
  have hParent : blockBase u (2 ^ (H+1)) = b * 2 ^ H := by
    dsimp [b, blockBase]
    conv => lhs; rhs; rw [Nat.pow_succ']
    rw [Nat.mul_assoc]
  have hBase : blockBase u (2 ^ H) = blockBase u (2 ^ (H+1)) := by
    rw [hParent] at hLeft ⊢
    have hLo := (blockBase_bounds u (show 0 < (2 : ℕ) ^ (H+1) from Nat.pow_pos (by decide))).1
    rw [hParent] at hLo
    exact blockBase_eq_of_interval (Nat.pow_pos (by decide)) hLo hLeft
  have hN := blockBase_nest u (2 ^ (h+1)) (2 ^ (H - (h+1))) (Nat.pow_pos (by decide))
  have he : (h+1) + (H-(h+1)) = H := by omega
  rwa [← Nat.pow_add, he, hBase] at hN

end ConvexLean.CutAmortization
