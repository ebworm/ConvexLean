import ConvexLean.OccupiedCells
import ConvexLean.CutGroups

/-! The dyadic class sum and the order constraints generating the grouped
    monotone mark sequences at a cut. -/
namespace ConvexLean.OccupiedCells

open scoped BigOperators

def allowance (h m : ℕ) : ℕ := m * (3 + h - m.log2)

def spanClass (H reach : ℕ) : ℕ := H - reach.log2

def blockWidth (H h : ℕ) : ℕ := 2 ^ (H - h)

theorem blockWidth_spanClass_le {H reach : ℕ} (hPos : 0 < reach) (hReach : reach ≤ 2 ^ H) :
    blockWidth H (spanClass H reach) ≤ reach := by
  have hLog : reach.log2 ≤ H := (Nat.pow_le_pow_iff_right (by decide)).mp
    ((Nat.log2_self_le hPos.ne').trans hReach)
  have he : H - (H - reach.log2) = reach.log2 := by omega
  simpa only [spanClass, blockWidth, he] using Nat.log2_self_le hPos.ne'

theorem block_index_lt {H h z : ℕ} (hh : h ≤ H) (hz : z < 2 ^ H) :
    z / blockWidth H h < 2 ^ h := by
  apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
  simpa only [blockWidth, ← Nat.pow_add, Nat.add_sub_of_le hh] using hz

def classMembers {U : Type*} (H h : ℕ) (active : Finset U) (reach : U → ℕ) : Finset U :=
  active.filter fun u => spanClass H (reach u) = h

def blockMembers {U : Type*} (H h j : ℕ) (active : Finset U) (reach pos : U → ℕ) : Finset U :=
  (classMembers H h active reach).filter fun u => pos u / blockWidth H h = j

/-- Group sizes count each active vertex at its own class and block.
    The range of block identifiers has cardinality `2^h`. -/
theorem group_charge_eq_vertices {U : Type*} (H : ℕ) (active : Finset U) (reach pos : U → ℕ)
    (hPos : ∀ u ∈ active, pos u < 2 ^ H) :
    (∑ h ∈ Finset.range (H+1), ∑ j ∈ Finset.range (2 ^ h),
      (3 + 2 * h) * (blockMembers H h j active reach pos).card) =
      ∑ u ∈ active, (3 + 2 * spanClass H (reach u)) := by
  have hClass : ∀ u ∈ active, spanClass H (reach u) ∈ Finset.range (H+1) := by
    intro u hu
    exact Finset.mem_range.mpr ((Nat.sub_le H _).trans_lt (Nat.lt_succ_self H))
  rw [← Finset.sum_fiberwise_of_maps_to' hClass (fun h => 3 + 2 * h)]
  refine Finset.sum_congr rfl (fun h hh => ?_)
  have hBlock : ∀ u ∈ classMembers H h active reach, pos u / blockWidth H h ∈ Finset.range (2 ^ h) := by
    intro u hu
    exact Finset.mem_range.mpr (block_index_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hh))
      (hPos u (Finset.mem_filter.mp hu).1))
  have h := Finset.sum_fiberwise_of_maps_to hBlock (fun _ => 3 + 2 * h)
  simpa [blockMembers, classMembers, Nat.mul_comm] using h

theorem allowance_class_le (H h m : ℕ) :
    allowance H m ≤ (3 + 2 * h) * m + if 2 * h ≤ H then 2 * 2 ^ (H - 2 * h) else 0 := by
  unfold allowance
  by_cases hle : H ≤ m.log2 + 2 * h
  · have hc : 3 + H - m.log2 ≤ 3 + 2 * h := by omega
    exact (Nat.mul_le_mul_left m hc).trans (by rw [Nat.mul_comm m]; exact Nat.le_add_right _ _)
  · have hh : 2 * h ≤ H := by omega
    simp only [ite_eq_left hh]
    by_cases hm : m = 0
    · simp [hm]
    let d := H - (m.log2 + 2 * h)
    have hd : d ≤ 2 ^ d := Nat.le_of_lt (Nat.lt_two_pow_self (n := d))
    have hm' : m ≤ 2 ^ (m.log2 + 1) := (Nat.lt_log2_self (n := m)).le
    have he : m.log2 + 1 + d = H - 2 * h + 1 := by dsimp [d]; omega
    have ht : m * d ≤ 2 * 2 ^ (H - 2 * h) := by
      calc
        _ ≤ 2 ^ (m.log2 + 1) * 2 ^ d := Nat.mul_le_mul hm' hd
        _ = _ := by rw [← Nat.pow_add, he, Nat.pow_succ, Nat.mul_comm]
    have hSplit : 3 + H - m.log2 = (3 + 2 * h) + d := by dsimp [d]; omega
    rw [hSplit, Nat.mul_add, Nat.mul_comm m (3 + 2 * h)]
    exact Nat.add_le_add_left ht _

private theorem class_residue_le (H h n : ℕ) (hCard : n ≤ 2 ^ h) :
    n * (if 2 * h ≤ H then 2 * 2 ^ (H - 2 * h) else 0) ≤ 2 * 2 ^ (H - h) := by
  by_cases hh : 2 * h ≤ H
  · simp only [ite_eq_left hh]
    calc
      _ ≤ 2 ^ h * (2 * 2 ^ (H - 2 * h)) := Nat.mul_le_mul_right _ hCard
      _ = 2 * (2 ^ h * 2 ^ (H - 2 * h)) := Nat.mul_left_comm _ _ _
      _ = _ := by
        have he : h + (H - 2 * h) = H - h := by omega
        rw [← Nat.pow_add, he]
  · simp [hh]

private theorem dyadic_residue_sum (H : ℕ) :
    (∑ h ∈ Finset.range (H + 1), 2 * 2 ^ (H - h)) ≤ 4 * 2 ^ H := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.pow_succ']
    omega

theorem class_allowances_le {G : Type*} (H : ℕ) (groups : ℕ → Finset G) (size : G → ℕ)
    (hCard : ∀ h, (groups h).card ≤ 2 ^ h) :
    (∑ h ∈ Finset.range (H + 1), ∑ g ∈ groups h, allowance H (size g)) ≤
      (∑ h ∈ Finset.range (H + 1), ∑ g ∈ groups h, (3 + 2 * h) * size g) + 4 * 2 ^ H := by
  have hEach (h : ℕ) : (∑ g ∈ groups h, allowance H (size g)) ≤
      (∑ g ∈ groups h, (3 + 2 * h) * size g) + 2 * 2 ^ (H - h) := by
    have h := Finset.sum_le_sum (s := groups h) (fun g _ => allowance_class_le H h (size g))
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h
    exact h.trans (Nat.add_le_add_left (class_residue_le H _ _ (hCard _)) _)
  have hSum := Finset.sum_le_sum (s := Finset.range (H + 1)) (fun h _ => hEach h)
  rw [Finset.sum_add_distrib] at hSum
  exact hSum.trans (Nat.add_le_add_left (dyadic_residue_sum H) _)

theorem total_allowance {H m : ℕ} {increasing : Bool} {marks : List Mark}
    (hSmall : marks.length ≤ m) (hBig : m ≤ 2 ^ H)
    (hInside : Inside (2 ^ H) marks) (hMono : Monotone increasing marks) :
    total H marks ≤ allowance H m := by
  by_cases hm : m = 0
  · simp only [hm, Nat.le_zero, List.length_eq_zero_iff] at hSmall
    simp [hSmall, allowance, total, scaleCells, cells, hm]
  · exact total_bound (Nat.pos_of_ne_zero hm) hSmall hBig hInside hMono

theorem total_cover_le {ι : Type*} (H : ℕ) (ids : Finset ι) (marks : ι → List Mark) (whole : List Mark)
    (hCover : ∀ x ∈ whole, ∃ i ∈ ids, x ∈ marks i) :
    total H whole ≤ ∑ i ∈ ids, total H (marks i) := by
  simp only [total]
  rw [Finset.sum_comm (s := ids)]
  apply Finset.sum_le_sum
  intro i _
  classical
  have hSub : cells (2 ^ (H - i)) whole ⊆ ids.biUnion (fun j => cells (2 ^ (H - i)) (marks j)) := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    obtain ⟨j, hj, hx'⟩ := hCover x hx
    exact Finset.mem_biUnion.mpr ⟨j, hj, List.mem_toFinset.mpr (List.mem_map_of_mem hx')⟩
  exact (Finset.card_le_card hSub).trans Finset.card_biUnion_le

theorem total_append_le (H : ℕ) (l r : List Mark) : total H (l ++ r) ≤ total H l + total H r := by
  unfold total
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _ => ?_)
  simp only [scaleCells, cells, List.map_append, List.toFinset_append]
  exact Finset.card_union_le _ _

theorem total_mono (H : ℕ) {l r : List Mark} (hs : ∀ x ∈ l, x ∈ r) : total H l ≤ total H r := by
  apply Finset.sum_le_sum
  intro i _
  apply Finset.card_le_card
  intro p hp
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
  exact List.mem_toFinset.mpr (List.mem_map_of_mem (hs x hx))

/-- The occupied-cell bound for at most `c` monotone traces per dyadic
    class group and at most `e` additional full-width traces. Covering
    permits ties, duplicate marks and removal of duplicate events. -/
theorem cut_total_le {G : Type*} (H c e : ℕ) (groups : ℕ → Finset G) (size : G → ℕ)
    (traces : ℕ → G → Fin c → List Mark) (extra : Fin e → List Mark) (whole : List Mark)
    (hCard : ∀ h, (groups h).card ≤ 2 ^ h)
    (hTrace : ∀ h g j, g ∈ groups h → size g ≤ 2 ^ H ∧ (traces h g j).length ≤ size g ∧
      Inside (2 ^ H) (traces h g j) ∧ ∃ dir, Monotone dir (traces h g j))
    (hExtra : ∀ j, (extra j).length ≤ 2 ^ H ∧ Inside (2 ^ H) (extra j) ∧ ∃ dir, Monotone dir (extra j))
    (hCover : ∀ x ∈ whole, (∃ h ≤ H, ∃ g ∈ groups h, ∃ j, x ∈ traces h g j) ∨ ∃ j, x ∈ extra j) :
    total H whole ≤ c * ((∑ h ∈ Finset.range (H + 1), ∑ g ∈ groups h, (3 + 2 * h) * size g) +
      4 * 2 ^ H) + e * (3 * 2 ^ H) := by
  classical
  let family := fun h => (groups h).toList.flatMap fun g => (List.ofFn (traces h g)).flatten
  let main := (List.range (H + 1)).flatMap family
  let rem := (List.ofFn extra).flatten
  have hMem : ∀ x ∈ whole, x ∈ main ++ rem := by
    intro x hx
    rcases hCover x hx with ⟨h, hh, g, hg, j, hj⟩ | ⟨j, hj⟩
    · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨h, List.mem_range.mpr (by omega),
        List.mem_flatMap.mpr ⟨g, Finset.mem_toList.mpr hg, List.mem_flatten.mpr
          ⟨traces h g j, List.mem_ofFn.mpr ⟨j, rfl⟩, hj⟩⟩⟩)
    · exact List.mem_append_right _ (List.mem_flatten.mpr ⟨extra j, List.mem_ofFn.mpr ⟨j, rfl⟩, hj⟩)
  have hMain : total H main ≤ ∑ h ∈ Finset.range (H + 1), ∑ g ∈ groups h, c * allowance H (size g) := by
    apply (total_cover_le H _ family main ?_).trans
    · apply Finset.sum_le_sum
      intro h _
      apply (total_cover_le H (groups h) (fun g => (List.ofFn (traces h g)).flatten) (family h) ?_).trans
      · apply Finset.sum_le_sum
        intro g hg
        apply (total_cover_le H Finset.univ (traces h g) (List.ofFn (traces h g)).flatten ?_).trans
        · have hEach : ∀ j ∈ (Finset.univ : Finset (Fin c)), total H (traces h g j) ≤ allowance H (size g) := by
            intro j _
            obtain ⟨hSize, hShort, hGrid, dir, hMono⟩ := hTrace h g j hg
            exact total_allowance hShort hSize hGrid hMono
          simpa using Finset.sum_le_sum (g := fun _ => allowance H (size g)) hEach
        · intro x hx
          obtain ⟨ys, hy, hxy⟩ := List.mem_flatten.mp hx
          obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
          exact ⟨j, Finset.mem_univ _, hxy⟩
      · intro x hx
        obtain ⟨g, hg, hxy⟩ := List.mem_flatMap.mp hx
        exact ⟨g, Finset.mem_toList.mp hg, hxy⟩
    · intro x hx
      obtain ⟨h, hh, hxy⟩ := List.mem_flatMap.mp hx
      exact ⟨h, Finset.mem_range.mpr (List.mem_range.mp hh), hxy⟩
  have hRem : total H rem ≤ e * (3 * 2 ^ H) := by
    apply (total_cover_le H Finset.univ extra rem ?_).trans
    · have hEach : ∀ j ∈ (Finset.univ : Finset (Fin e)), total H (extra j) ≤ 3 * 2 ^ H := by
        intro j _
        obtain ⟨hShort, hGrid, dir, hMono⟩ := hExtra j
        have h := total_allowance hShort le_rfl hGrid hMono
        have he : 3 + H - (2 ^ H).log2 = 3 := by rw [Nat.log2_two_pow]; omega
        simpa [allowance, he, Nat.mul_comm] using h
      simpa using Finset.sum_le_sum (g := fun _ => 3 * 2 ^ H) hEach
    · intro x hx
      obtain ⟨ys, hy, hxy⟩ := List.mem_flatten.mp hx
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
      exact ⟨j, Finset.mem_univ _, hxy⟩
  simp only [← Finset.mul_sum] at hMain
  exact (total_mono H hMem).trans ((total_append_le H main rem).trans
    (Nat.add_le_add ((hMain.trans (Nat.mul_le_mul_left c (class_allowances_le H groups size hCard)))) hRem))

end ConvexLean.OccupiedCells

namespace ConvexLean.OrderedGraph

variable {V : Type*} [LinearOrder V] (G : OrderedGraph V)

theorem lastInsideLeft_mem {cut : Cut V} {z r : V}
    (h : G.lastInsideLeft cut z = (r : WithBot V)) : r ∈ cut.left ∧ G.edge z r := by
  classical
  exact Finset.mem_filter.mp (Finset.mem_of_max h)

theorem le_lastInsideLeft {cut : Cut V} {z r : V} (hr : r ∈ cut.left) (he : G.edge z r) :
    (r : WithBot V) ≤ G.lastInsideLeft cut z := by
  classical
  exact Finset.le_max (Finset.mem_filter.mpr ⟨hr, he⟩)

/-- Two active vertices in the same left group use the cap property twice.
    The first across-cut target grows, and the last internal target falls. -/
theorem left_group_order (hX : G.Capped) {cut : Cut V} {z z' r f' : V}
    (hzz' : z < z') (hz'r : z' < r) (hr : G.lastInsideLeft cut z = (r : WithBot V))
    (hf' : G.firstAcross cut z' = (f' : WithTop V)) :
    G.firstAcross cut z ≤ G.firstAcross cut z' ∧ G.lastInsideLeft cut z' ≤ G.lastInsideLeft cut z := by
  classical
  obtain ⟨hrL, hzr⟩ := G.lastInsideLeft_mem hr
  obtain ⟨hfR, hz'f⟩ := G.firstAcross_mem hf'
  constructor
  · rw [hf']
    exact G.firstAcross_le hfR (hX hzz' hz'r (cut.separated r hrL f' hfR) hzr hz'f)
  · rw [hr]
    apply Finset.max_le
    intro t ht
    obtain ⟨htL, hz't⟩ := Finset.mem_filter.mp ht
    by_contra! hlt
    have hrt : r < t := WithBot.coe_lt_coe.mp hlt
    have hMax := G.le_lastInsideLeft htL (hX hzz' hz'r hrt hzr hz't)
    exact hlt.not_ge (hr ▸ hMax)

theorem same_dyadic_block_lt_reach {z z' r w : ℕ}
    (hzz' : z < z') (hWidth : 0 < w) (hGroup : z / w = z' / w)
    (hReach : w ≤ max 1 (r - z)) : z' < r := by
  have hLower := Nat.div_mul_le_self z w
  have hUpper := (Nat.div_lt_iff_lt_mul hWidth).mp (Nat.lt_succ_self (z' / w))
  rw [← hGroup, Nat.succ_mul] at hUpper
  omega

theorem qualifyingLeft_min_antitone {cut : Cut V} {y y' : V} (hy : y ≤ y') :
    (G.qualifyingLeft cut y').min ≤ (G.qualifyingLeft cut y).min := by
  apply Finset.le_min
  intro a ha
  obtain ⟨hL, hF⟩ := G.mem_qualifyingLeft.mp ha
  exact Finset.min_le (G.mem_qualifyingLeft.mpr ⟨hL, hF.trans (WithTop.coe_le_coe.mpr hy)⟩)

theorem qualifyingRight_max_antitone {cut : Cut V} {x x' : V} (hx : x ≤ x') :
    (G.qualifyingRight cut x').max ≤ (G.qualifyingRight cut x).max := by
  apply Finset.max_le
  intro b hb
  obtain ⟨hR, hG⟩ := G.mem_qualifyingRight.mp hb
  exact Finset.le_max (G.mem_qualifyingRight.mpr ⟨hR, (WithBot.coe_le_coe.mpr hx).trans hG⟩)

/-- The reflected first-across and last-internal arrays have the same
    group-order law in descending source order. -/
theorem right_group_order (hX : G.Capped) {cut : Cut V} {u u' l' g : V}
    (huu' : u < u') (hlu : l' < u)
    (hl : G.reverse.lastInsideLeft cut.reverse (OrderDual.toDual u') =
      ((OrderDual.toDual l' : Vᵒᵈ) : WithBot Vᵒᵈ))
    (hg : G.reverse.firstAcross cut.reverse (OrderDual.toDual u) =
      ((OrderDual.toDual g : Vᵒᵈ) : WithTop Vᵒᵈ)) :
    G.reverse.firstAcross cut.reverse (OrderDual.toDual u') ≤
      G.reverse.firstAcross cut.reverse (OrderDual.toDual u) ∧
    G.reverse.lastInsideLeft cut.reverse (OrderDual.toDual u) ≤
      G.reverse.lastInsideLeft cut.reverse (OrderDual.toDual u') :=
  left_group_order G.reverse (G.reverse_capped hX) huu' hlu hl hg

noncomputable def firstInsideRight (cut : Cut V) (u : V) : WithTop V :=
  open Classical in (cut.right.filter (G.edge · u)).min

theorem right_group_order_original (hX : G.Capped) {cut : Cut V} {u u' l' g : V}
    (huu' : u < u') (hlu : l' < u)
    (hl : G.firstInsideRight cut u' = (l' : WithTop V))
    (hg : G.lastAcross cut u = (g : WithBot V)) :
    G.lastAcross cut u ≤ G.lastAcross cut u' ∧ G.firstInsideRight cut u' ≤ G.firstInsideRight cut u := by
  classical
  obtain ⟨hgL, hgu⟩ := G.lastAcross_mem hg
  obtain ⟨hlR, hlu'⟩ := Finset.mem_filter.mp (Finset.mem_of_min hl)
  constructor
  · rw [hg]
    exact G.le_lastAcross hgL (hX (cut.separated g hgL l' hlR) hlu huu' hgu hlu')
  · rw [hl]
    apply Finset.le_min
    intro t ht
    obtain ⟨htR, htu⟩ := Finset.mem_filter.mp ht
    by_contra! hlt
    have htl : t < l' := WithTop.coe_lt_coe.mp hlt
    have hMin : G.firstInsideRight cut u' ≤ (t : WithTop V) :=
      Finset.min_le (Finset.mem_filter.mpr ⟨htR, hX htl hlu huu' htu hlu'⟩)
    exact hlt.not_ge (hl ▸ hMin)

theorem same_dyadic_block_gt_reach {u u' l w : ℕ}
    (huu' : u < u') (hWidth : 0 < w) (hGroup : u / w = u' / w)
    (hReach : w ≤ max 1 (u' - l)) : l < u := by
  have hLower := Nat.div_mul_le_self u w
  have hUpper := (Nat.div_lt_iff_lt_mul hWidth).mp (Nat.lt_succ_self (u' / w))
  rw [← hGroup, Nat.succ_mul] at hUpper
  omega

end ConvexLean.OrderedGraph
