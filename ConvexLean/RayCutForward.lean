import ConvexLean.RayGroupRun

/-! Generate every first crossing record of one cut. -/

namespace ConvexLean.RaySearch

open Cost (Counted)
open RayLayout (padded)
open RayPreprocess (Directory)
open RayGroups
open scoped BigOperators

variable {V : Type*} [LinearOrder V]

def firstRecord (row : V × CutChoice V) : Option (V × V) :=
  match row.2 with
  | .takeFirst v => some (row.1, v)
  | _ => none

theorem firstRecord_some {row : V × CutChoice V} {p v : V} (h : firstRecord row = some (p, v)) :
    row = (p, .takeFirst v) := by
  obtain ⟨a, choice⟩ := row
  cases choice <;> simp_all [firstRecord]

def joinGroups {A : Type*} : List (Counted (List A)) → Counted (List A)
  | [] => ⟨[], 4⟩
  | group :: groups =>
    let rest := joinGroups groups
    ⟨group.out ++ rest.out, group.steps + 4 * group.out.length + 8 + rest.steps⟩

theorem joinGroups_eq {A : Type*} (groups : List (Counted (List A))) :
    (joinGroups groups).out = (groups.map Counted.out).flatten ∧
      (joinGroups groups).steps = (groups.map (fun g => g.steps + 4 * g.out.length + 8)).sum + 4 := by
  induction groups with
  | nil => simp [joinGroups]
  | cons g gs ih => simp only [joinGroups, List.map_cons, List.flatten_cons, List.sum_cons, ih.1, ih.2, Nat.add_assoc, and_self]

def groupJobs (h : ℕ) (pos : V → ℕ) (jobs : List (Job V)) :=
  groupRows (table h).out (pos ∘ Job.origin) (fun J => J.reach pos) jobs

def jobsIn (h : ℕ) (pos : V → ℕ) (jobs : List (Job V)) (i : Fin (2 * 2 ^ h)) : List (Job V) :=
  (groupJobs h pos jobs).out.getD i.val []

noncomputable def runForward {T : Terrain V} (atSlot : ℕ → Option V) (base h : ℕ)
    (dir : Directory T (padded atSlot base h)) (pos : V → ℕ) (left right : List V)
    (inRight : V → Bool) : Counted (List (V × V)) :=
  let plan := planLists T left right inRight
  let jobs := plan.out.filterMap activeJob
  let direct := plan.out.filterMap firstRecord
  let groups := groupJobs h pos jobs
  let batches := joinGroups (List.ofFn (fun i : Fin (2 * 2 ^ h) =>
    runGroup atSlot base h dir (groups.out.getD i.val [])))
  ⟨direct ++ batches.out, plan.steps + (table h).steps + groups.steps + batches.steps + 24 * left.length + 12⟩

theorem runForward_verified {T : Terrain V} (atSlot : ℕ → Option V)
    (hSlot : ∀ {i j u v}, i < j → atSlot i = some u → atSlot j = some v → u < v)
    (base h : ℕ) (dir : Directory T (padded atSlot base h)) (cut : OrderedGraph.Cut V)
    (hRight : (padded atSlot base h).vertices = cut.right) (hCap : T.visibilityGraph.Capped)
    (pos : V → ℕ) (coords : LeftCoordinates cut pos h) (left right : List V)
    (hL : left.toFinset = cut.left) (hR : right.toFinset = cut.right) (hOrd : (left ++ right).Pairwise (· < ·))
    (hSizeL : left.length ≤ 2 ^ h) (hSizeR : right.length ≤ 2 ^ h)
    (hCut : ∀ p ∈ cut.left, Cut p cut.left cut.right) (inRight : V → Bool)
    (hIn : ∀ v, inRight v ↔ v ∈ cut.right) :
    let plan := (planLists T left right inRight).out
    let jobs := plan.filterMap activeJob
    (∀ p v, (p, v) ∈ (runForward atSlot base h dir pos left right inRight).out ↔
      p ∈ cut.left ∧ T.visibilityGraph.firstAcross cut p = (v : WithTop V)) ∧
    ((runForward atSlot base h dir pos left right inRight).steps ≤ 400 * 2 ^ h +
      ∑ i : Fin (2 * 2 ^ h), 260 * OccupiedCells.allowance h (jobsIn h pos jobs i).length) ∧
    (runForward atSlot base h dir pos left right inRight).out.length ≤ 2 * left.length := by
  classical
  dsimp only
  let plan := (planLists T left right inRight).out
  let jobs := plan.filterMap activeJob
  have hPlan := planLists_verified T cut left right hL hR hOrd hCut inRight hIn
  have hPlanOrd : plan.Pairwise (fun a b => a.1 < b.1) := by
    rw [← List.pairwise_map, hPlan.1]
    exact hOrd.sublist (List.sublist_append_left left right)
  have hList (a : V) (c : CutChoice V) (ha : (a, c) ∈ plan) : a ∈ cut.left ∧ c.Valid T cut a := by
    refine ⟨?_, hPlan.2 a c ha⟩
    rw [← hL, List.mem_toFinset, ← hPlan.1]
    exact List.mem_map.mpr ⟨(a, c), ha, rfl⟩
  have hJobs (J : Job V) (hJ : J ∈ jobs) : J.origin ∈ cut.left ∧ (CutChoice.fire J.contact).Valid T cut J.origin := by
    obtain ⟨row, hr, hJ⟩ := List.mem_filterMap.mp hJ
    rw [activeJob_some hJ] at hr
    exact hList _ _ hr
  have hJobsOrd : jobs.Pairwise (fun a b => a.origin < b.origin) := by
    change (plan.filterMap activeJob).Pairwise (fun a b => a.origin < b.origin)
    rw [List.pairwise_filterMap]
    apply hPlanOrd.imp
    intro a b hab J hJ K hK
    rw [activeJob_some hJ, activeJob_some hK] at hab
    exact hab
  have hLen : plan.length = left.length := by
    simpa [plan] using congrArg List.length hPlan.1
  have hJobsLen : jobs.length ≤ left.length := by
    rw [← hLen]
    exact List.length_filterMap_le activeJob plan
  have hReach (J : Job V) (hJ : J ∈ jobs) := jobs_reach_bound coords J (hJobs J hJ).2
  have hBucket (i : Fin (2 * 2 ^ h)) : jobsIn h pos jobs i =
      jobs.filter fun J => decide (groupId (shape h (J.reach pos)) (pos J.origin) = i.val) :=
    groupRows_lookup h _ _ jobs i.isLt hReach
  have hMem (i : Fin (2 * 2 ^ h)) {J : Job V} (hJ : J ∈ jobsIn h pos jobs i) : J ∈ jobs := by
    rw [hBucket] at hJ
    exact (List.mem_filter.mp hJ).1
  let key (J : Job V) := groupId (shape h (J.reach pos)) (pos J.origin)
  have hk (J : Job V) (hJ : J ∈ jobs) : key J < 2 * 2 ^ h := groupId_range (by unfold Job.reach; omega)
    (hReach J hJ) (coords.bound _ (hJobs J hJ).1)
  have hCovered (J : Job V) (hJ : J ∈ jobs) : ∃ i : Fin (2 * 2 ^ h), J ∈ jobsIn h pos jobs i :=
    ⟨⟨key J, hk J hJ⟩, by rw [hBucket]; exact List.mem_filter.mpr ⟨hJ, by simp [key]⟩⟩
  let batches := fun i : Fin (2 * 2 ^ h) => runGroup atSlot base h dir (jobsIn h pos jobs i)
  have hBatch (i : Fin (2 * 2 ^ h)) := runGroup_verified atSlot hSlot base h dir cut hRight (jobsIn h pos jobs i)
    ((by rw [hBucket]; exact List.length_filter_le _ _ : (jobsIn h pos jobs i).length ≤ jobs.length).trans (hJobsLen.trans hSizeL))
    (fun J hJ => (hJobs J (hMem i hJ)).2) (grouped_monotone T cut hCap coords jobs hJobsOrd hJobs i.isLt)
  have hJoined := joinGroups_eq (List.ofFn batches)
  refine ⟨?_, ?_, ?_⟩
  · intro p v
    change (p, v) ∈ plan.filterMap firstRecord ++ (joinGroups (List.ofFn batches)).out ↔ _
    rw [List.mem_append, hJoined.1, List.map_ofFn, List.mem_flatten]
    constructor
    · rintro (hDirect | ⟨xs, hXs, hPair⟩)
      · obtain ⟨row, hr, he⟩ := List.mem_filterMap.mp hDirect
        rw [firstRecord_some he] at hr
        exact hList p (.takeFirst v) hr
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hXs
        change (p, v) ∈ (runGroup atSlot base h dir (jobsIn h pos jobs i)).out at hPair
        rw [(hBatch i).1] at hPair
        obtain ⟨J, hJ, he⟩ := List.mem_map.mp hPair
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact ⟨(hJobs J (hMem i hJ)).1, (J.correct T cut (hJobs J (hMem i hJ)).2).2⟩
    · rintro ⟨hp, hv⟩
      have hOrigin : p ∈ plan.map Prod.fst := by rw [hPlan.1, ← List.mem_toFinset, hL]; exact hp
      obtain ⟨⟨u, choice⟩, hRow, rfl⟩ := List.mem_map.mp hOrigin
      have hc := (hList u choice hRow).2
      cases choice with
      | inactive => exact False.elim (WithTop.coe_ne_top (hv.symm.trans hc))
      | takeFirst w =>
        have hEq : w = v := WithTop.coe_injective (hc.symm.trans hv)
        subst w
        exact Or.inl (List.mem_filterMap.mpr ⟨(u, .takeFirst v), hRow, rfl⟩)
      | fire r =>
        let J : Job V := ⟨u, r⟩
        have hJ : J ∈ jobs := List.mem_filterMap.mpr ⟨(u, .fire r), hRow, rfl⟩
        obtain ⟨i, hI⟩ := hCovered J hJ
        have hEq : J.answer T cut = v := WithTop.coe_injective ((J.correct T cut hc).2.symm.trans hv)
        refine Or.inr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, ?_⟩
        change (u, v) ∈ (runGroup atSlot base h dir (jobsIn h pos jobs i)).out
        rw [(hBatch i).1]
        exact List.mem_map.mpr ⟨J, hI, by simp [J, hEq]⟩
  · have hSteps := planLists_steps T left right inRight
    have hTable := table_steps h
    have hStable := groupRows_steps (table h).out (pos ∘ Job.origin) (fun J => J.reach pos) jobs
    rw [table_size] at hStable
    have hEach (i : Fin (2 * 2 ^ h)) :
        (batches i).steps + 4 * (batches i).out.length + 8 ≤
          260 * OccupiedCells.allowance h (jobsIn h pos jobs i).length + 24 := by
      obtain ⟨hOut, hCost⟩ := hBatch i
      have hK : (jobsIn h pos jobs i).length ≤ 2 ^ h := by
        rw [hBucket]
        exact (List.length_filter_le _ _).trans (hJobsLen.trans hSizeL)
      have hLog : (jobsIn h pos jobs i).length.log2 ≤ h := by
        by_cases hz : (jobsIn h pos jobs i).length = 0
        · simp [hz]
        · exact (Nat.pow_le_pow_iff_right (by decide)).mp ((Nat.log2_self_le hz).trans hK)
      have hSmall : (jobsIn h pos jobs i).length ≤ OccupiedCells.allowance h (jobsIn h pos jobs i).length :=
        Nat.le_mul_of_pos_right _ (by omega)
      change (runGroup atSlot base h dir (jobsIn h pos jobs i)).steps +
        4 * (runGroup atSlot base h dir (jobsIn h pos jobs i)).out.length + 8 ≤ _
      rw [hOut, List.length_map]
      omega
    have hSum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hEach i)
    have hJoin := hJoined.2
    rw [List.map_ofFn, List.sum_ofFn] at hJoin
    change (joinGroups (List.ofFn batches)).steps =
      (∑ i, ((batches i).steps + 4 * (batches i).out.length + 8)) + 4 at hJoin
    have hJoinSteps : (joinGroups (List.ofFn batches)).steps ≤
        (∑ i : Fin (2 * 2 ^ h), 260 * OccupiedCells.allowance h (jobsIn h pos jobs i).length) + 48 * 2 ^ h + 4 := by
      rw [hJoin]
      apply (Nat.add_le_add_right hSum 4).trans
      have hFixed : (∑ _ : Fin (2 * 2 ^ h), (24 : ℕ)) = 48 * 2 ^ h := by
        simp [Nat.mul_comm, Nat.mul_assoc] <;> omega
      rw [Finset.sum_add_distrib, hFixed]
    have hPos : 0 < (2 : ℕ) ^ h := Nat.pow_pos (by decide)
    change (planLists T left right inRight).steps + (table h).steps + (groupJobs h pos jobs).steps +
      (joinGroups (List.ofFn batches)).steps + 24 * left.length + 12 ≤ 400 * 2 ^ h +
        ∑ i : Fin (2 * 2 ^ h), 260 * OccupiedCells.allowance h (jobsIn h pos jobs i).length
    change (groupJobs h pos jobs).steps = _ at hStable
    omega
  · have hSorted := (CutSchedule.arrange_perm (2 * 2 ^ h) key jobs hk).length_eq
    rw [CutSchedule.arrange_out, List.length_flatten, List.map_ofFn, List.sum_ofFn] at hSorted
    have hSizes : (∑ i : Fin (2 * 2 ^ h), (jobsIn h pos jobs i).length) = jobs.length := by
      rw [← hSorted]
      exact Finset.sum_congr rfl (fun i _ => by rw [hBucket]; rfl)
    have hBatchLen : (joinGroups (List.ofFn batches)).out.length = jobs.length := by
      rw [hJoined.1, List.map_ofFn, List.length_flatten, List.map_ofFn, List.sum_ofFn, ← hSizes]
      exact Finset.sum_congr rfl (fun i _ => by
        change (runGroup atSlot base h dir (jobsIn h pos jobs i)).out.length = _
        rw [(hBatch i).1, List.length_map])
    have hDirect : (plan.filterMap firstRecord).length ≤ left.length := by
      rw [← hLen]
      exact List.length_filterMap_le firstRecord plan
    change ((plan.filterMap firstRecord) ++ (joinGroups (List.ofFn batches)).out).length ≤ _
    rw [List.length_append, hBatchLen]
    omega

end ConvexLean.RaySearch
