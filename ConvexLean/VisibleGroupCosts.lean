import ConvexLean.VisibleTraces
import Mathlib.Data.Finset.Sort

/-! Per-cut occupied-cell accounting for visible suffix queries. Grouping
    is used in the proof and the executable sweep retains its original times. -/

namespace ConvexLean.CutSchedule.VisibleGroupCosts

open scoped BigOperators
open OccupiedCells VisibleTraces VisibleOrder

def leftActive (A : Arrays) : Finset ℕ :=
  (Finset.range A.side).filter fun x => (A.f x).getD A.side < A.side

def rightActive (A : Arrays) (first : ℕ → ℕ) : Finset ℕ :=
  (Finset.range A.side).filter fun y =>
    let g := (A.g y).getD A.side
    first y ≤ g ∧ g < A.side

def leftPair (A : Arrays) (x : ℕ) : Mark := ((A.f x).getD A.side, x)

def rightPair (A : Arrays) (y : ℕ) : Mark := (y, (A.g y).getD A.side)

def group (A : Arrays) (active : Finset ℕ) (reach : ℕ → ℕ) (h j : ℕ) : Finset ℕ :=
  blockMembers (VisibleSweep.height A) h j active reach id

theorem group_active {A : Arrays} {active : Finset ℕ} {reach : ℕ → ℕ} {h j x : ℕ}
    (hx : x ∈ group A active reach h j) : x ∈ active :=
  (Finset.mem_filter.mp ((Finset.mem_filter.mp hx).1)).1

private theorem sort_mem {s : Finset ℕ} {x : ℕ} : x ∈ s.sort ↔ x ∈ s := Finset.mem_sort (· ≤ ·)

theorem sorted_nat (s : Finset ℕ) : s.sort.Pairwise (· < ·) :=
  ((s.pairwise_sort (· ≤ ·)).and (s.sort_nodup (· ≤ ·))).imp fun h => lt_of_le_of_ne h.1 h.2

theorem group_cover (A : Arrays) (active : Finset ℕ) (reach : ℕ → ℕ) {x : ℕ}
    (hInside : x < 2 ^ VisibleSweep.height A) (hx : x ∈ active) :
    ∃ h ≤ VisibleSweep.height A, ∃ j < 2 ^ h, x ∈ group A active reach h j := by
  let H := VisibleSweep.height A
  let h := spanClass H (reach x)
  let j := x / blockWidth H h
  have hh : h ≤ H := Nat.sub_le .. 
  exact ⟨h, hh, j, block_index_lt hh hInside, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hx, rfl⟩, rfl⟩⟩

theorem leftPair_valid {A : Arrays} {x : ℕ} (hx : x ∈ leftActive A) :
    ValidInsertion A (leftPair A x) := by
  obtain ⟨hX, hF⟩ := Finset.mem_filter.mp hx
  cases hf : A.f x with
  | none => simp [hf] at hF
  | some y => exact ⟨by simpa [leftPair, hf] using hF, Finset.mem_range.mp hX, by simp [leftPair, hf]⟩

theorem rightPair_valid {A : Arrays} {first : ℕ → ℕ} {y : ℕ} (hy : y ∈ rightActive A first) :
    ValidQuery A first (rightPair A y) := by
  obtain ⟨hY, hG⟩ := Finset.mem_filter.mp hy
  cases hg : A.g y with
  | none => simp [hg] at hG
  | some x => exact ⟨Finset.mem_range.mp hY, by simp [rightPair, hg],
      by simpa [rightPair] using hG.1, by simpa [rightPair] using hG.2⟩

theorem leftPair_active {A : Arrays} {p : Mark} (h : ValidInsertion A p) :
    p.2 ∈ leftActive A ∧ leftPair A p.2 = p :=
  ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h.2.1, by simp [h.2.2, h.1]⟩,
    Prod.ext (by simp [leftPair,h.2.2]) rfl⟩

theorem rightPair_active {A : Arrays} {first : ℕ → ℕ} {p : Mark} (h : ValidQuery A first p) :
    p.1 ∈ rightActive A first ∧ rightPair A p.1 = p :=
  ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h.1, by simp [h.2.1, h.2.2]⟩,
    Prod.ext rfl (by simp [rightPair,h.2.1])⟩

def lowerBoundary (A : Arrays) (first : ℕ → ℕ) : List Mark :=
  (((rightActive A first).filter fun y => first y = 0).sort.map (rightPair A)).map (lower A first)

def lowerExceptions (A : Arrays) (first : ℕ → ℕ) : List Mark :=
  (((rightActive A first).filter fun y => 0 < first y).sort.map (rightPair A)).map (lower A first)

theorem lowerExceptions_length (A : Arrays) (first : ℕ → ℕ) :
    (lowerExceptions A first).length = ((rightActive A first).filter fun y => 0 < first y).card := by
  simp [lowerExceptions]

private theorem time_and_key (A : Arrays) (first : ℕ → ℕ) :
    (VisibleArrays.program A first).out.length ≤ 2 ^ VisibleSweep.height A ∧ A.side ≤ 2 ^ VisibleSweep.height A := by
  have hFit := OfflineTimeTree.padHeight_fits A.side
  exact ⟨(VisibleArrays.program_length_le A first).trans ((by omega : 2*A.side ≤ 6*A.side).trans hFit),
    (by omega : A.side ≤ 6*A.side).trans hFit⟩

theorem insertion_inside {A : Arrays} {first : ℕ → ℕ} {p : Mark} (h : ValidInsertion A p) :
    (insertion A first p).1 < 2 ^ VisibleSweep.height A ∧ (insertion A first p).2 < 2 ^ VisibleSweep.height A :=
  ⟨(time_lt_length (insertion_mem h)).trans_le (time_and_key A first).1,
    h.2.1.trans_le (time_and_key A first).2⟩

theorem upper_inside {A : Arrays} {first : ℕ → ℕ} {p : Mark} (h : ValidQuery A first p) :
    (upper A first p).1 < 2 ^ VisibleSweep.height A ∧ (upper A first p).2 < 2 ^ VisibleSweep.height A :=
  ⟨(time_lt_length (query_mem h)).trans_le (time_and_key A first).1, h.2.2.2.trans_le (time_and_key A first).2⟩

theorem lower_inside {A : Arrays} {first : ℕ → ℕ} {p : Mark} (h : ValidQuery A first p) :
    (lower A first p).1 < 2 ^ VisibleSweep.height A ∧ (lower A first p).2 < 2 ^ VisibleSweep.height A :=
  ⟨(time_lt_length (query_mem h)).trans_le (time_and_key A first).1,
    (h.2.2.1.trans_lt h.2.2.2).trans_le (time_and_key A first).2⟩

theorem lowerBoundary_total (A : Arrays) (first : ℕ → ℕ) :
    total (VisibleSweep.height A) (lowerBoundary A first) ≤ 3 * 2 ^ VisibleSweep.height A := by
  let s := (rightActive A first).filter fun y => first y = 0
  let ps := s.sort.map (rightPair A)
  have hSet : s ⊆ Finset.range A.side := fun _ h =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
  have hLen : (ps.map (lower A first)).length ≤ 2 ^ VisibleSweep.height A := by
    simp only [ps, List.length_map, Finset.length_sort]
    exact (Finset.card_le_card hSet).trans (by simpa using (time_and_key A first).2)
  have hP (p : Mark) (hp : p ∈ ps) : ValidQuery A first p := by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
    exact rightPair_valid (Finset.mem_filter.mp (sort_mem.mp hy)).1
  have hInside : Inside (2 ^ VisibleSweep.height A) (ps.map (lower A first)) := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact lower_inside (hP q hq)
  have hSorted : ps.Pairwise (fun p q => p.1 < q.1) :=
    (sorted_nat s).map _ fun _ _ h => h
  have hFixed (p : Mark) (hp : p ∈ ps) : first p.1 = 0 := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hp
    exact (Finset.mem_filter.mp (sort_mem.mp hy)).2
  have hBound := total_allowance hLen (by rfl) hInside (lower_fixed_monotone hP hSorted hFixed)
  change total (VisibleSweep.height A) (ps.map (lower A first)) ≤ _
  exact hBound.trans (by simp [allowance, Nat.log2_two_pow, Nat.mul_comm])

theorem grouped_total (A : Arrays) (active : Finset ℕ) (reach : ℕ → ℕ) (mark : ℕ → Mark)
    (hKey : ∀ x ∈ active, x < 2 ^ VisibleSweep.height A)
    (hInside : ∀ x ∈ active, (mark x).1 < 2 ^ VisibleSweep.height A ∧ (mark x).2 < 2 ^ VisibleSweep.height A)
    (hMono : ∀ h j, h ≤ VisibleSweep.height A → j < 2 ^ h →
      Monotone true ((group A active reach h j).sort.map mark)) :
    total (VisibleSweep.height A) (active.sort.map mark) ≤
      (∑ x ∈ active, (3 + 2 * spanClass (VisibleSweep.height A) (reach x))) + 4 * 2 ^ VisibleSweep.height A := by
  let H := VisibleSweep.height A
  let trace := fun h j (_ : Fin 1) => (group A active reach h j).sort.map mark
  have hCard : active.card ≤ 2 ^ H :=
    (Finset.card_le_card (t := Finset.range (2 ^ H)) (fun x hx => Finset.mem_range.mpr (hKey x hx))).trans_eq
      (Finset.card_range _)
  have hT : ∀ h j i, j < 2 ^ h →
      (trace h j i).length ≤ (blockMembers H h j active reach id).card ∧
        Inside (2 ^ H) (trace h j i) ∧ ∃ dir, Monotone dir (trace h j i) := by
    intro h j i hj
    refine ⟨by simp [trace, group, H], ?_, ?_⟩
    · intro p hp
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
      exact hInside x (group_active (sort_mem.mp hx))
    · by_cases hh : h ≤ H
      · exact ⟨true, hMono h j hh hj⟩
      · have hEmpty : group A active reach h j = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro x hx
          have hc := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
          exact hh (hc ▸ Nat.sub_le H _)
        exact ⟨true, by simp [trace,hEmpty,OccupiedCells.Monotone]⟩
  have hCov : ∀ p ∈ active.sort.map mark,
      (∃ h ≤ H, ∃ j < 2 ^ h, ∃ i, p ∈ trace h j i) ∨ ∃ i : Fin 0, p ∈ (Fin.elim0 i : List Mark) := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    have hx' := sort_mem.mp hx
    obtain ⟨h,hh,j,hj,hxG⟩ := group_cover A active reach (hKey x hx') hx'
    exact Or.inl ⟨h, hh, j, hj, 0, List.mem_map_of_mem (sort_mem.mpr hxG)⟩
  simpa [H] using active_vertex_grid_bound H 1 0 active reach id trace Fin.elim0 (active.sort.map mark)
    hCard hKey hT (fun i => Fin.elim0 i) hCov

def leftCharge (A : Arrays) : ℕ :=
  ∑ x ∈ leftActive A, (3 + 2 * spanClass (VisibleSweep.height A) (leftReach A x))

def rightCharge (A : Arrays) (first : ℕ → ℕ) : ℕ :=
  ∑ y ∈ rightActive A first, (3 + 2 * spanClass (VisibleSweep.height A) (rightReach A y))

theorem marks_total_at_cut (A : Arrays) (first : ℕ → ℕ)
    (hLeft : ∀ h j, h ≤ VisibleSweep.height A → j < 2 ^ h →
      ∀ x ∈ group A (leftActive A) (leftReach A) h j, ∀ z ∈ group A (leftActive A) (leftReach A) h j,
        x < z → (leftPair A x).1 ≤ (leftPair A z).1)
    (hRight : ∀ h j, h ≤ VisibleSweep.height A → j < 2 ^ h →
      ∀ x ∈ group A (rightActive A first) (rightReach A) h j,
      ∀ z ∈ group A (rightActive A first) (rightReach A) h j,
        x < z → (rightPair A x).2 ≤ (rightPair A z).2) :
    total (VisibleSweep.height A) (VisibleSweep.marks A first) ≤ leftCharge A + rightCharge A first +
      11 * 2 ^ VisibleSweep.height A + total (VisibleSweep.height A) (lowerExceptions A first) := by
  let left := (leftActive A).sort.map (insertion A first ∘ leftPair A)
  let right := (rightActive A first).sort.map (upper A first ∘ rightPair A)
  let H := VisibleSweep.height A
  have hL : total H left ≤ leftCharge A + 4*2^H := by
    apply grouped_total A (leftActive A) (leftReach A) (insertion A first ∘ leftPair A)
    · intro x hx
      exact (Finset.mem_range.mp (Finset.mem_filter.mp hx).1).trans_le (time_and_key A first).2
    · exact fun _ hx => insertion_inside (leftPair_valid hx)
    · intro h j hh hj
      let s := group A (leftActive A) (leftReach A) h j
      let ps := s.sort.map (leftPair A)
      rw [← List.map_map]
      apply insertion_monotone
      · intro p hp
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
        exact leftPair_valid (group_active (sort_mem.mp hx))
      · rw [List.pairwise_map]
        apply (sorted_nat s).imp_of_mem
        intro x z hx hz hLt
        exact hLeft h j hh hj x (sort_mem.mp hx) z (sort_mem.mp hz) hLt
      · exact (sorted_nat s).map _ fun _ _ h => h
  have hR : total H right ≤ rightCharge A first + 4*2^H := by
    apply grouped_total A (rightActive A first) (rightReach A) (upper A first ∘ rightPair A)
    · intro x hx
      exact (Finset.mem_range.mp (Finset.mem_filter.mp hx).1).trans_le (time_and_key A first).2
    · exact fun _ hx => upper_inside (rightPair_valid hx)
    · intro h j hh hj
      let s := group A (rightActive A first) (rightReach A) h j
      let ps := s.sort.map (rightPair A)
      rw [← List.map_map]
      apply upper_monotone
      · intro p hp
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
        exact rightPair_valid (group_active (sort_mem.mp hx))
      · exact (sorted_nat s).map _ fun _ _ h => h
      · rw [List.pairwise_map]
        apply (sorted_nat s).imp_of_mem
        intro x z hx hz hLt
        exact hRight h j hh hj x (sort_mem.mp hx) z (sort_mem.mp hz) hLt
  have hCov : ∀ p ∈ VisibleSweep.marks A first,
      p ∈ left ++ right ++ lowerBoundary A first ++ lowerExceptions A first := by
    intro p hp
    rcases mark_iff.mp hp with ⟨q,hq,rfl⟩ | ⟨q,hq,h⟩
    · obtain ⟨hx,hPair⟩ := leftPair_active hq
      apply List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ _))
      exact List.mem_map.mpr ⟨q.2, sort_mem.mpr hx, congrArg (insertion A first) hPair⟩
    · rcases h with rfl | rfl
      · obtain ⟨hx,hPair⟩ := rightPair_active hq
        apply List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ _))
        exact List.mem_map.mpr ⟨q.1, sort_mem.mpr hx, congrArg (upper A first) hPair⟩
      · obtain ⟨hx,hPair⟩ := rightPair_active hq
        by_cases h0 : first q.1 = 0
        · apply List.mem_append_left _ (List.mem_append_right _ _)
          exact List.mem_map.mpr ⟨q, List.mem_map.mpr ⟨q.1,
            sort_mem.mpr (Finset.mem_filter.mpr ⟨hx,h0⟩), hPair⟩, rfl⟩
        · apply List.mem_append_right
          exact List.mem_map.mpr ⟨q, List.mem_map.mpr ⟨q.1,
            sort_mem.mpr (Finset.mem_filter.mpr ⟨hx,Nat.pos_of_ne_zero h0⟩), hPair⟩, rfl⟩
  have hm := total_mono H hCov
  have hBoth := total_append_le H left right
  have hWithBoundary := total_append_le H (left ++ right) (lowerBoundary A first)
  have hAll := total_append_le H (left ++ right ++ lowerBoundary A first) (lowerExceptions A first)
  have hBound := lowerBoundary_total A first
  change total H (lowerBoundary A first) ≤ 3*2^H at hBound
  change total H (VisibleSweep.marks A first) ≤ leftCharge A + rightCharge A first +
    11 * 2^H + total H (lowerExceptions A first)
  omega

open OrderedGraph in
theorem left_group_first {G : OrderedGraph ℕ} {A : Arrays} (hX : G.Capped) (hM : Models G A)
    (hR : ∀ x r, A.r x = some r → r < A.side)
    {h j x z : ℕ} (hx : x ∈ group A (leftActive A) (leftReach A) h j)
    (hz : z ∈ group A (leftActive A) (leftReach A) h j) (hLt : x < z) :
    (leftPair A x).1 ≤ (leftPair A z).1 := by
  have hPX := leftPair_valid (group_active hx)
  have hPZ := leftPair_valid (group_active hz)
  let r := (A.r x).getD x
  have hRBound : r < A.side := by
    cases e : A.r x with
    | none => simpa [r,e,leftPair] using hPX.2.1
    | some k => simpa [r,e] using hR x k e
  have hShare : x / blockWidth (VisibleSweep.height A) h = z / blockWidth (VisibleSweep.height A) h :=
    ((Finset.mem_filter.mp hx).2).trans ((Finset.mem_filter.mp hz).2).symm
  have hClass : spanClass (VisibleSweep.height A) (leftReach A x) = h :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
  have hReach : leftReach A x ≤ 2 ^ VisibleSweep.height A := by
    have hSide := (time_and_key A (fun _ => 0)).2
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
  have hFX : G.firstAcross (graphCut A.side) x = ((A.side + (leftPair A x).1 : ℕ) : WithTop ℕ) :=
    (hM.first hPX.2.1 hPX.1).mp hPX.2.2
  have hFZ : G.firstAcross (graphCut A.side) z = ((A.side + (leftPair A z).1 : ℕ) : WithTop ℕ) :=
    (hM.first hPZ.2.1 hPZ.1).mp hPZ.2.2
  have hF := (G.left_group_order hX (cut := graphCut A.side) hLt hzR
    ((hM.internalLeft hRBound hPX.2.1).mp hRSome) hFZ).1
  rw [hFX, hFZ] at hF
  exact Nat.le_of_add_le_add_left (WithTop.coe_le_coe.mp hF)

open OrderedGraph in
theorem right_group_last {G : OrderedGraph ℕ} {A : Arrays} (hX : G.Capped) (hM : Models G A)
    {first : ℕ → ℕ} {h j x z : ℕ} (hx : x ∈ group A (rightActive A first) (rightReach A) h j)
    (hz : z ∈ group A (rightActive A first) (rightReach A) h j) (hLt : x < z) :
    (rightPair A x).2 ≤ (rightPair A z).2 := by
  have hPX := rightPair_valid (group_active hx)
  have hPZ := rightPair_valid (group_active hz)
  let l := (A.l z).getD z
  have hShare : x / blockWidth (VisibleSweep.height A) h = z / blockWidth (VisibleSweep.height A) h :=
    ((Finset.mem_filter.mp hx).2).trans ((Finset.mem_filter.mp hz).2).symm
  have hClass : spanClass (VisibleSweep.height A) (rightReach A z) = h :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
  have hReach : rightReach A z ≤ 2 ^ VisibleSweep.height A := by
    have hSide := (time_and_key A first).2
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
  have hGX := (hM.last hPX.2.2.2 hPX.1).mp hPX.2.1
  have hGZ := (hM.last hPZ.2.2.2 hPZ.1).mp hPZ.2.1
  change G.lastAcross (graphCut A.side) (A.side + x) = ((rightPair A x).2 : WithBot ℕ) at hGX
  change G.lastAcross (graphCut A.side) (A.side + z) = ((rightPair A z).2 : WithBot ℕ) at hGZ
  have hInternal := (hM.internalRight (hlx.trans hPX.1) hPZ.1).mp hLSome
  have hG := (G.right_group_order_original hX (Nat.add_lt_add_left hLt _) (Nat.add_lt_add_left hlx _) hInternal hGX).1
  rw [hGX,hGZ] at hG
  exact WithBot.coe_le_coe.mp hG

theorem marks_total_modeled {G : OrderedGraph ℕ} (A : Arrays) (first : ℕ → ℕ) (hX : G.Capped)
    (hM : Models G A) (hR : ∀ x r, A.r x = some r → r < A.side) :
    total (VisibleSweep.height A) (VisibleSweep.marks A first) ≤ leftCharge A + rightCharge A first +
      11 * 2 ^ VisibleSweep.height A + total (VisibleSweep.height A) (lowerExceptions A first) :=
  marks_total_at_cut A first
    (fun _ _ _ _ _ hx _ hz hlt => left_group_first hX hM hR hx hz hlt)
    (fun _ _ _ _ _ hx _ hz hlt => right_group_last hX hM hx hz hlt)

end ConvexLean.CutSchedule.VisibleGroupCosts
