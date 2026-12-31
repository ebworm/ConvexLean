import ConvexLean.RayCutForward

/-! Charge the observed batch lengths to the active ray origins. -/

namespace ConvexLean.RaySearch

open scoped BigOperators
open RayGroups OccupiedCells

variable {V : Type*} [LinearOrder V]

theorem job_allowances (h : ℕ) (pos : V → ℕ) (jobs : List (Job V))
    (hNo : jobs.Nodup) (hPos : ∀ J ∈ jobs, pos J.origin < 2 ^ h)
    (hReach : ∀ J ∈ jobs, J.reach pos ≤ 2 ^ h) :
    (∑ i : Fin (2 * 2 ^ h), allowance h (jobsIn h pos jobs i).length) ≤
      (jobs.map fun J => 3 + 2 * spanClass h (J.reach pos)).sum + 4 * 2 ^ h := by
  classical
  let keyNat (J : Job V) := groupId (shape h (J.reach pos)) (pos J.origin)
  have hKey (J : Job V) (hJ : J ∈ jobs) : keyNat J < 2 * 2 ^ h :=
    groupId_range (by unfold Job.reach; omega) (hReach J hJ) (hPos J hJ)
  let key (J : Job V) : Fin (2 * 2 ^ h) := ⟨keyNat J % (2 * 2 ^ h), Nat.mod_lt _ (by positivity)⟩
  have hKeyVal (J : Job V) (hJ : J ∈ jobs) : (key J).val = keyNat J := Nat.mod_eq_of_lt (hKey J hJ)
  let size (i : Fin (2 * 2 ^ h)) := (jobsIn h pos jobs i).length
  let cls (i : Fin (2 * 2 ^ h)) := (i.val + 1).log2
  have hc (J : Job V) (hJ : J ∈ jobs) : cls (key J) = spanClass h (J.reach pos) := by
    change ((key J).val + 1).log2 = _
    rw [hKeyVal J hJ]
    exact groupId_class (by unfold Job.reach; omega) (hReach J hJ) (hPos J hJ)
  have hFiber (i : Fin (2 * 2 ^ h)) : size i = (jobs.toFinset.filter (fun J => key J = i)).card := by
    have he : jobsIn h pos jobs i = jobs.filter (fun J => decide (key J = i)) := by
      rw [jobsIn, groupJobs, groupRows_lookup h _ _ jobs i.isLt hReach]
      apply List.filter_congr
      intro J hJ
      change decide (keyNat J = i.val) = decide (key J = i)
      simp [Fin.ext_iff, hKeyVal J hJ]
    change (jobsIn h pos jobs i).length = _
    rw [he, ← List.toFinset_card_of_nodup (hNo.filter _)]
    congr 1
    ext J
    simp
  let used := (Finset.univ : Finset (Fin (2 * 2 ^ h))).filter fun i => 0 < size i
  let groups (c : ℕ) := used.filter fun i => cls i = c
  have hMap : ∀ i ∈ used, cls i ∈ Finset.range (h + 1) := by
    intro i hi
    have hp := (Finset.mem_filter.mp hi).2
    obtain ⟨J, hJ⟩ := Finset.card_pos.mp (hFiber i ▸ hp)
    obtain ⟨hMem, rfl⟩ := Finset.mem_filter.mp hJ
    rw [hc J (List.mem_toFinset.mp hMem), Finset.mem_range]
    exact (Nat.sub_le _ _).trans_lt (Nat.lt_succ_self _)
  have hCard (c : ℕ) : (groups c).card ≤ 2 ^ c := by
    let index (i : Fin (2 * 2 ^ h)) := i.val + 1 - 2 ^ c
    have hBounds (i : Fin (2 * 2 ^ h)) (hi : i ∈ groups c) : 2 ^ c ≤ i.val + 1 ∧ i.val + 1 < 2 ^ c + 2 ^ c := by
      have he : (i.val + 1).log2 = c := (Finset.mem_filter.mp hi).2
      constructor
      · rw [← he]
        exact Nat.log2_self_le (by omega)
      · rw [← Nat.mul_two, ← Nat.pow_succ, ← he]
        exact Nat.lt_log2_self
    have hInject := Finset.card_le_card_of_injOn (s := groups c) (t := Finset.range (2 ^ c)) index
      (fun i hi => Finset.mem_range.mpr (by have := (hBounds i hi).2; unfold index; omega))
      (fun i hi j hj he => by
        have hI := (hBounds i hi).1
        have hJ := (hBounds j hj).1
        apply Fin.ext
        unfold index at he
        omega)
    simpa using hInject
  have hWeight (f : ℕ → ℕ → ℕ) (h0 : ∀ c, f c 0 = 0) :
      (∑ c ∈ Finset.range (h + 1), ∑ i ∈ groups c, f c (size i)) = ∑ i, f (cls i) (size i) := by
    rw [show (∑ c ∈ Finset.range (h + 1), ∑ i ∈ groups c, f c (size i)) =
        ∑ c ∈ Finset.range (h + 1), ∑ i ∈ groups c, f (cls i) (size i) by
      apply Finset.sum_congr rfl
      intro c _
      exact Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2])]
    rw [show (∑ c ∈ Finset.range (h + 1), ∑ i ∈ groups c, f (cls i) (size i)) =
      ∑ i ∈ used, f (cls i) (size i) from Finset.sum_fiberwise_of_maps_to hMap _]
    simp only [used, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 < size i
    · simp [hi]
    · simp [hi, show size i = 0 by omega, h0]
  have hSum : (∑ i : Fin (2 * 2 ^ h), (3 + 2 * cls i) * size i) =
      (jobs.map fun J => 3 + 2 * spanClass h (J.reach pos)).sum := by
    rw [← List.sum_toFinset _ hNo, ← Finset.sum_fiberwise_of_maps_to (g := key) (fun _ _ => Finset.mem_univ _) ]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hFiber i]
    calc
      _ = ∑ _J ∈ jobs.toFinset.filter (fun J => key J = i), (3 + 2 * cls i) := by
        simp [Nat.mul_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro J hJ
        obtain ⟨hMem, hEq⟩ := Finset.mem_filter.mp hJ
        rw [← hc J (List.mem_toFinset.mp hMem), hEq]
  have hBound := class_allowances_le h groups size hCard
  rw [hWeight (fun _ m => allowance h m) (by simp [allowance]),
    hWeight (fun c m => (3 + 2 * c) * m) (by simp), hSum] at hBound
  exact hBound

theorem planJobs_valid (T : Terrain V) (cut : OrderedGraph.Cut V) (left right : List V)
    (hL : left.toFinset = cut.left) (hR : right.toFinset = cut.right) (hOrd : (left ++ right).Pairwise (· < ·))
    (hCut : ∀ p ∈ cut.left, Cut p cut.left cut.right) (inRight : V → Bool)
    (hIn : ∀ v, inRight v ↔ v ∈ cut.right) :
    let jobs := (planLists T left right inRight).out.filterMap activeJob
    jobs.Pairwise (fun a b => a.origin < b.origin) ∧
      ∀ J ∈ jobs, J.origin ∈ cut.left ∧ (CutChoice.fire J.contact).Valid T cut J.origin := by
  let plan := (planLists T left right inRight).out
  obtain ⟨hPlan, hCorrect⟩ := planLists_verified T cut left right hL hR hOrd hCut inRight hIn
  have hPlanOrd : plan.Pairwise (fun a b => a.1 < b.1) := by
    rw [← List.pairwise_map, hPlan]
    exact hOrd.sublist (List.sublist_append_left left right)
  constructor
  · change (plan.filterMap activeJob).Pairwise _
    rw [List.pairwise_filterMap]
    apply hPlanOrd.imp
    intro a b hab J hJ K hK
    rw [activeJob_some hJ, activeJob_some hK] at hab
    exact hab
  · intro J hJ
    obtain ⟨row, hr, hJ⟩ := List.mem_filterMap.mp hJ
    rw [activeJob_some hJ] at hr
    refine ⟨?_, hCorrect _ _ hr⟩
    rw [← hL, List.mem_toFinset, ← hPlan]
    exact List.mem_map.mpr ⟨_, hr, rfl⟩

end ConvexLean.RaySearch
