import ConvexLean.CutCoordinates
import ConvexLean.CutAmortization
import ConvexLean.CutActiveGroups

/-! A crossing edge of a smaller active cut supplies the internal reach
    at a larger cut that contains the same endpoint on that side. -/

namespace ConvexLean.CutSchedule.VisibleReach

open DyadicCuts CutAmortization OrderedGraph

theorem base_eq {H : ℕ} (i : CutIndex H) {u : ℕ}
    (hu : base i ≤ u ∧ u < base i + side i + side i) :
    blockBase u (2 ^ (i.1.val+1)) = base i := by
  have hEq : base i = i.2.val * (2 ^ (i.1.val+1)) := by
    unfold base side
    rw [Nat.pow_succ]
    ac_rfl
  have hSide : 2 ^ (i.1.val+1) = side i + side i := by
    rw [side,Nat.pow_succ,Nat.mul_two]
  apply (blockBase_eq_of_interval (Nat.pow_pos (by decide : 0 < (2 : ℕ))) ?_ ?_).trans hEq.symm
  · rw [← hEq]
    exact hu.1
  · rw [← hEq,hSide]
    omega

theorem left_nesting {H : ℕ} {i j : CutIndex H} {u : ℕ} (hIJ : i.1.val < j.1.val)
    (hi : u ∈ (Offset.cut (base i) (side i)).left)
    (hj : u ∈ (Offset.cut (base j) (side j)).left) :
    (Offset.cut (base i) (side i)).right ⊆ (Offset.cut (base j) (side j)).left := by
  obtain ⟨hLo,hHi⟩ := Finset.mem_Ico.mp hi
  obtain ⟨hLo',hHi'⟩ := Finset.mem_Ico.mp hj
  have hBaseI := base_eq i ⟨hLo,by omega⟩
  have hBaseJ := base_eq j ⟨hLo',by omega⟩
  have hLeft : u < blockBase u (2 ^ (j.1.val+1)) + 2 ^ j.1.val := by
    rw [hBaseJ]
    exact hHi'
  obtain ⟨hB,hB'⟩ := smaller_cut_in_larger_left u i.1.val j.1.val hIJ hLeft
  rw [hBaseI,hBaseJ] at hB hB'
  have hPow : 2 ^ (i.1.val+1) = side i+side i := by rw [side,Nat.pow_succ,Nat.mul_two]
  rw [hPow] at hB'
  intro v hv
  obtain ⟨hvLo,hvHi⟩ := Finset.mem_Ico.mp hv
  apply Finset.mem_Ico.mpr
  change base j ≤ v ∧ v < base j+2^j.1.val
  omega

theorem right_nesting {H : ℕ} {i j : CutIndex H} {u : ℕ} (hIJ : i.1.val < j.1.val)
    (hi : u ∈ (Offset.cut (base i) (side i)).right)
    (hj : u ∈ (Offset.cut (base j) (side j)).right) :
    (Offset.cut (base i) (side i)).left ⊆ (Offset.cut (base j) (side j)).right := by
  obtain ⟨hLo,hHi⟩ := Finset.mem_Ico.mp hi
  obtain ⟨hLo',hHi'⟩ := Finset.mem_Ico.mp hj
  have hBaseI := base_eq i ⟨by omega,hHi⟩
  have hBaseJ' : blockBase u (2 ^ j.1.val) = base j+side j := by
    have e : base j+side j = (2*j.2.val+1)*side j := by simp [base,Nat.add_mul]
    rw [e]
    apply blockBase_eq_of_interval (Nat.pow_pos (by decide : 0 < (2 : ℕ)))
    · exact e ▸ hLo'
    · change u < (2*j.2.val+1)*side j + side j
      rw [← e]
      exact hHi'
  have hk : (i.1.val+1) + (j.1.val-(i.1.val+1)) = j.1.val := by omega
  obtain ⟨hB,hB'⟩ := blockBase_nest u (2^(i.1.val+1)) (2^(j.1.val-(i.1.val+1)))
    (Nat.pow_pos (by decide : 0 < (2 : ℕ)))
  rw [← Nat.pow_add,hk,hBaseI,hBaseJ'] at hB
  rw [← Nat.pow_add,hk,hBaseI,hBaseJ'] at hB'
  have hPow : 2 ^ (i.1.val+1) = side i+side i := by rw [side,Nat.pow_succ,Nat.mul_two]
  rw [hPow] at hB'
  intro v hv
  obtain ⟨hvLo,hvHi⟩ := Finset.mem_Ico.mp hv
  apply Finset.mem_Ico.mpr
  change base j+side j ≤ v ∧ v < base j+side j+side j
  omega

theorem left_transfer {H : ℕ} {i j : CutIndex H} {G : OrderedGraph ℕ} {A : Arrays}
    (hIJ : i.1.val < j.1.val) (hSide : A.side = side j) (hM : Offset.Models G (base j) A)
    {u v : ℕ} (hi : u ∈ (Offset.cut (base i) (side i)).left)
    (hj : u ∈ (Offset.cut (base j) (side j)).left)
    (hv : v ∈ (Offset.cut (base i) (side i)).right) (he : G.edge u v) :
    base i + side i - u ≤ leftReach A (u-base j) := by
  have hvj := left_nesting hIJ hi hj hv
  have hL := G.le_lastInsideLeft hvj he
  have hFinite : G.lastInsideLeft (Offset.cut (base j) (side j)) u ≠ ⊥ := by
    intro h
    rw [h] at hL
    exact WithBot.not_coe_le_bot _ hL
  obtain ⟨r,hr⟩ := WithBot.ne_bot_iff_exists.mp hFinite
  obtain ⟨rl,hrl,rfl⟩ := Offset.left_coord (G.lastInsideLeft_mem hr.symm).1
  obtain ⟨ul,hul,heU⟩ := Offset.left_coord hj
  have hGet : A.r ul = some rl := by
    apply (hM.internalLeft (hSide.symm ▸ hrl) (hSide.symm ▸ hul)).mpr
    rw [hSide,← heU]
    exact hr.symm
  have hLe : v ≤ base j + rl := WithBot.coe_le_coe.mp (hr ▸ hL)
  have hV := (Finset.mem_Ico.mp hv).1
  have hUl : u - base j = ul := by omega
  rw [hUl,leftReach,hGet]
  simp only [Option.getD_some]
  omega

theorem right_transfer {H : ℕ} {i j : CutIndex H} {G : OrderedGraph ℕ} {A : Arrays}
    (hIJ : i.1.val < j.1.val) (hSide : A.side = side j) (hM : Offset.Models G (base j) A)
    {u v : ℕ} (hi : u ∈ (Offset.cut (base i) (side i)).right)
    (hj : u ∈ (Offset.cut (base j) (side j)).right)
    (hv : v ∈ (Offset.cut (base i) (side i)).left) (he : G.edge v u) :
    u - (base i + side i) + 1 ≤ rightReach A (u-(base j + side j)) := by
  classical
  have hvj := right_nesting hIJ hi hj hv
  have hm : v ∈ ((Offset.cut (base j) (side j)).right.filter (G.edge · u)) := by
    classical
    exact Finset.mem_filter.mpr ⟨hvj,he⟩
  have hL : G.firstInsideRight (Offset.cut (base j) (side j)) u ≤ (v : WithTop ℕ) :=
    Finset.min_le hm
  have hFinite : G.firstInsideRight (Offset.cut (base j) (side j)) u ≠ ⊤ := by
    intro h
    rw [h] at hL
    exact WithTop.not_top_le_coe _ hL
  obtain ⟨l,hl⟩ := WithTop.ne_top_iff_exists.mp hFinite
  have hMem : l ∈ (Offset.cut (base j) (side j)).right := by
    classical
    have hl' : (((Offset.cut (base j) (side j)).right.filter (G.edge · u)).min : WithTop ℕ) = l := hl.symm
    exact (Finset.mem_filter.mp (Finset.mem_of_min hl')).1
  obtain ⟨ll,hll,rfl⟩ := Offset.right_coord hMem
  obtain ⟨ul,hul,heU⟩ := Offset.right_coord hj
  have hGet : A.l ul = some ll := by
    apply (hM.internalRight (hSide.symm ▸ hll) (hSide.symm ▸ hul)).mpr
    rw [hSide,← heU]
    exact hl.symm
  have hLe : base j + side j + ll ≤ v := WithTop.coe_le_coe.mp (hl ▸ hL)
  have hV := (Finset.mem_Ico.mp hv).2
  have hUl : u - (base j + side j) = ul := by omega
  rw [hUl,rightReach,hGet]
  simp only [Option.getD_some]
  omega

end ConvexLean.CutSchedule.VisibleReach
