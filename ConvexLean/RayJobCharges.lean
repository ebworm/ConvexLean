import ConvexLean.RayCrossHierarchy
import ConvexLean.RayGroupCost
import ConvexLean.VisibleReachSum

/-! Link the ray bill to the same dyadic reach charges as the visibility sweep. -/

namespace ConvexLean.DyadicCuts

open RaySearch RayLayout RayPreprocess CutSchedule OrderedGraph OccupiedCells
open OrderDual
open scoped BigOperators

theorem pad_lastInsideLeft {n H : ℕ} (G : OrderedGraph (Fin n)) (i : CutIndex H) (p r : Fin n)
    (hr : G.lastInsideLeft (cut i) p = (r : WithBot (Fin n))) :
    G.padNat.lastInsideLeft (Offset.cut (base i) (side i)) p.val = (r.val : WithBot ℕ) := by
  classical
  obtain ⟨hL, hE⟩ := G.lastInsideLeft_mem hr
  refine le_antisymm ?_ (G.padNat.le_lastInsideLeft ((padded_left_iff i r).mpr hL) ((padNat_edge G).mpr hE))
  apply Finset.max_le
  intro w hw
  obtain ⟨hwL, hwE⟩ := Finset.mem_filter.mp hw
  have hW := hwE
  obtain ⟨_, hn, _⟩ := hW
  let v : Fin n := ⟨w, hn⟩
  have hv := G.le_lastInsideLeft ((padded_left_iff i v).mp hwL) ((padNat_edge G).mp hwE)
  rw [hr] at hv
  have hv' : v ≤ r := WithBot.coe_le_coe.mp hv
  exact WithBot.coe_le_coe.mpr (show v.val ≤ r.val from hv')

theorem pad_firstInsideRight {n H : ℕ} (T : Terrain (Fin n)) (i : CutIndex H) (p r : Fin n)
    (hr : T.reverse.visibilityGraph.lastInsideLeft (cut i).reverse (toDual p) = ((toDual r : (Fin n)ᵒᵈ) : WithBot (Fin n)ᵒᵈ)) :
    T.visibilityGraph.padNat.firstInsideRight (Offset.cut (base i) (side i)) p.val = (r.val : WithTop ℕ) := by
  classical
  rw [T.reverse_graph] at hr
  obtain ⟨hR, hE⟩ := T.visibilityGraph.reverse.lastInsideLeft_mem hr
  refine le_antisymm (Finset.min_le (Finset.mem_filter.mpr ⟨(padded_right_iff i r).mpr hR, (padNat_edge _).mpr hE⟩)) ?_
  apply Finset.le_min
  intro w hw
  obtain ⟨hwR, hwE⟩ := Finset.mem_filter.mp hw
  have hW := hwE
  obtain ⟨hn, _, _⟩ := hW
  let v : Fin n := ⟨w, hn⟩
  have hEdge : T.visibilityGraph.edge v p := (padNat_edge T.visibilityGraph).mp hwE
  have hv := T.visibilityGraph.reverse.le_lastInsideLeft (cut := (cut i).reverse)
    (z := toDual p) (r := toDual v) ((padded_right_iff i v).mp hwR) hEdge
  rw [hr] at hv
  have hv' : (toDual v : (Fin n)ᵒᵈ) ≤ (toDual r : (Fin n)ᵒᵈ) := WithBot.coe_le_coe.mp hv
  exact WithTop.coe_le_coe.mpr (show r.val ≤ v.val from hv')

theorem side_le_sweep_height {H : ℕ} (i : CutIndex H) {A : Arrays} (hS : A.side = side i) :
    i.1.val ≤ VisibleSweep.height A := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
  have h := OfflineTimeTree.padHeight_fits A.side
  change 2 ^ i.1.val ≤ 2 ^ OfflineTimeTree.padHeight A.side
  rw [← show A.side = 2 ^ i.1.val from hS]
  omega

theorem forward_job_active {n H : ℕ} (T : Terrain (Fin n)) (i : CutIndex H) (A : Arrays)
    (hS : A.side = side i) (hM : Offset.Models T.visibilityGraph.padNat (base i) A)
    (J : Job (Fin n)) (hOrigin : J.origin ∈ (cut i).left)
    (hJ : (CutChoice.fire J.contact).Valid T (cut i) J.origin) :
    let x := J.origin.val - base i
    x ∈ VisibleGroupCosts.leftActive A ∧
      J.reach (fun v => v.val - base i) = leftReach A x := by
  let x := J.origin.val - base i
  let r := J.contact.val - base i
  obtain ⟨v, _, hf⟩ := hJ.2
  let y := v.val - (base i + side i)
  have hP := (left_bounds i J.origin).mp hOrigin
  have hR := (left_bounds i J.contact).mp hJ.1.mem
  have hV := (right_bounds i v).mp (T.visibilityGraph.firstAcross_mem hf).1
  have hx : x < A.side := by dsimp [x]; omega
  have hr : r < A.side := by dsimp [r]; omega
  have hy : y < A.side := by dsimp [y]; omega
  have eP : base i + x = J.origin.val := by dsimp [x]; omega
  have eR : base i + r = J.contact.val := by dsimp [r]; omega
  have eV : base i + A.side + y = v.val := by dsimp [y]; omega
  have hF : A.f x = some y := (hM.first hx hy).mpr (by
    rw [eP, eV, hS]; exact (pad_firstAcross T.visibilityGraph i J.origin v).mpr hf)
  have hR' : A.r x = some r := (hM.internalLeft hr hx).mpr (by
    rw [hS, eP, eR]
    exact pad_lastInsideLeft _ _ _ _ (fire_lastInside T (leftCoords i).interval hOrigin hJ))
  change x ∈ VisibleGroupCosts.leftActive A ∧ J.reach (fun v => v.val - base i) = leftReach A x
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx, by simpa [hF] using hy⟩,
    by simp [Job.reach, leftReach, hR', x, r]⟩

theorem backward_job_active {n H : ℕ} (T : Terrain (Fin n)) (i : CutIndex H) (A : Arrays)
    (hS : A.side = side i) (hM : Offset.Models T.visibilityGraph.padNat (base i) A)
    (first : Fin n → Fin n) (hZero : ∀ v, (first v).val = 0)
    (J : Job (Fin n)ᵒᵈ) (hOrigin : J.origin ∈ (cut i).reverse.left)
    (hJ : (CutChoice.fire J.contact).Valid T.reverse (cut i).reverse J.origin) :
    let y := (ofDual J.origin).val - (base i + side i)
    y ∈ VisibleGroupCosts.rightActive A (VisibleOffset.localFirst i first) ∧ J.reach (mirrorPos i) = rightReach A y := by
  let p := ofDual J.origin
  let r := ofDual J.contact
  obtain ⟨v', _, hg'⟩ := hJ.2
  let v := ofDual v'
  have hg : T.visibilityGraph.lastAcross (cut i) p = (v : WithBot (Fin n)) := by
    rw [T.reverse_graph] at hg'
    exact (reverse_firstAcross_iff _ _).mp hg'
  let y := p.val - (base i + side i)
  let l := r.val - (base i + side i)
  let x := v.val - base i
  have hP := (right_bounds i p).mp hOrigin
  have hR := (right_bounds i r).mp hJ.1.mem
  have hV := (left_bounds i v).mp (T.visibilityGraph.lastAcross_mem hg).1
  have hx : x < A.side := by dsimp [x]; omega
  have hl : l < A.side := by dsimp [l]; omega
  have hy : y < A.side := by dsimp [y]; omega
  have eP : base i + A.side + y = p.val := by dsimp [y]; omega
  have eR : base i + A.side + l = r.val := by dsimp [l]; omega
  have eV : base i + x = v.val := by dsimp [x]; omega
  have hG : A.g y = some x := (hM.last hx hy).mpr (by
    rw [eP, eV, hS]; exact (pad_lastAcross T.visibilityGraph i p v).mpr hg)
  have hL : A.l y = some l := (hM.internalRight hl hy).mpr (by
    rw [eP, eR, hS]
    exact pad_firstInsideRight T i p r (fire_lastInside T.reverse (mirrorCoords i).interval hOrigin hJ))
  have hP' : base i + side i + y < n := by rw [← hS, eP]; exact p.isLt
  have hFirst : VisibleOffset.localFirst i first y = 0 := by
    simp [VisibleOffset.localFirst, hP', hZero]
  change y ∈ VisibleGroupCosts.rightActive A (VisibleOffset.localFirst i first) ∧
    J.reach (mirrorPos i) = rightReach A y
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy, by simpa [hFirst, hG] using hx⟩, ?_⟩
  change max 1 (mirrorPos i J.contact - mirrorPos i J.origin) = rightReach A y
  rw [rightReach, hL, Option.getD_some]
  have hDifference : mirrorPos i J.contact - mirrorPos i J.origin = y - l := by
    dsimp only [mirrorPos, y, l, p, r] at hP hR ⊢
    omega
  rw [hDifference]

theorem mapped_job_charge {V : Type*} [LinearOrder V] (jobs : List (Job V))
    (hOrder : jobs.Pairwise (fun a b => a.origin < b.origin)) (key : Job V → ℕ) (active : Finset ℕ)
    (hKey : ∀ J ∈ jobs, key J ∈ active)
    (hInject : ∀ J ∈ jobs, ∀ K ∈ jobs, key J = key K → J.origin = K.origin)
    (pos : V → ℕ) (d H : ℕ) (hHeight : d ≤ H) (reach : ℕ → ℕ)
    (hReach : ∀ J ∈ jobs, J.reach pos = reach (key J)) :
    (jobs.map fun J => 3 + 2 * spanClass d (J.reach pos)).sum ≤
      ∑ x ∈ active, (3 + 2 * spanClass H (reach x)) := by
  classical
  have hNo : jobs.Nodup := hOrder.imp (fun h he => h.ne (congrArg Job.origin he))
  have hInj : Set.InjOn key (↑jobs.toFinset : Set (Job V)) := by
    intro J hJ K hK eq
    have hJ' := List.mem_toFinset.mp hJ
    have hK' := List.mem_toFinset.mp hK
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hJ'
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hK'
    have hEq := hInject _ hJ' _ hK' eq
    rcases lt_trichotomy j k with hLt | rfl | hGt
    · exact ((List.pairwise_iff_getElem.mp hOrder j k hj hk hLt).ne hEq).elim
    · rfl
    · exact ((List.pairwise_iff_getElem.mp hOrder k j hk hj hGt).ne hEq.symm).elim
  rw [← List.sum_toFinset _ hNo]
  calc
    _ ≤ ∑ J ∈ jobs.toFinset, (3 + 2 * spanClass H (reach (key J))) := by
      apply Finset.sum_le_sum
      intro J hJ
      rw [hReach J (List.mem_toFinset.mp hJ), spanClass, spanClass]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hHeight _)) _
    _ = ∑ x ∈ jobs.toFinset.image key, (3 + 2 * spanClass H (reach x)) := by
      symm
      exact Finset.sum_image (f := fun x : ℕ => 3 + 2 * spanClass H (reach x)) hInj
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (by
        intro x hx
        obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hx
        exact hKey J (List.mem_toFinset.mp hJ)) (by intros; omega)

theorem forward_plan_valid {n H : ℕ} (T : Terrain (Fin n)) (i : CutIndex H) :
    let jobs := (forwardPlan T i).filterMap activeJob
    jobs.Pairwise (fun a b => a.origin < b.origin) ∧
      ∀ J ∈ jobs, J.origin ∈ (cut i).left ∧ (CutChoice.fire J.contact).Valid T (cut i) J.origin := by
  let left := slotRange (atSlot n) (base i) (side i)
  let right := slotRange (atSlot n) (base i + side i) (side i)
  have hOrd : (left ++ right).Pairwise (· < ·) := by
    apply List.pairwise_append.mpr
    refine ⟨slotRange_ordered (atSlot n) atSlot_ordered _ _, slotRange_ordered (atSlot n) atSlot_ordered _ _, ?_⟩
    intro a ha b hb
    exact (cut i).separated a (left_slots i ▸ List.mem_toFinset.mpr ha) b (right_slots i ▸ List.mem_toFinset.mpr hb)
  exact planJobs_valid T (cut i) left right (left_slots i) (right_slots i) hOrd
    (fun _ hp => isRayCut i hp) (rightTest i) (fun a => by simp [rightTest, right_bounds])

theorem backward_plan_valid {n H : ℕ} (T : Terrain (Fin n)) (i : CutIndex H) :
    let jobs := (backwardPlan T i).filterMap activeJob
    jobs.Pairwise (fun a b => a.origin < b.origin) ∧
      ∀ J ∈ jobs, J.origin ∈ (cut i).reverse.left ∧ (CutChoice.fire J.contact).Valid T.reverse (cut i).reverse J.origin := by
  let left := slotRange (atMirror n (2 ^ H)) (mirrorBase i) (side i)
  let right := slotRange (atMirror n (2 ^ H)) (mirrorBase i + side i) (side i)
  have hOrd : (left ++ right).Pairwise (· < ·) := by
    apply List.pairwise_append.mpr
    refine ⟨slotRange_ordered _ atMirror_ordered _ _, slotRange_ordered _ atMirror_ordered _ _, ?_⟩
    intro a ha b hb
    exact (cut i).reverse.separated a (mirror_left_slots i ▸ List.mem_toFinset.mpr ha) b (mirror_right_slots i ▸ List.mem_toFinset.mpr hb)
  exact planJobs_valid T.reverse (cut i).reverse left right (mirror_left_slots i) (mirror_right_slots i) hOrd
    (fun _ hp => reverseRayCut i hp) (mirrorTest i)
    (fun a => by change (mirrorTest i a = true ↔ ofDual a ∈ (cut i).left); simp [mirrorTest, left_bounds])

theorem forwardCut_charge {n H : ℕ} {T : Terrain (Fin n)} (hX : T.visibilityGraph.Capped) (i : CutIndex H)
    (dir : Directory T (padded (atSlot n) (base i + side i) i.1.val)) (A : Arrays)
    (hS : A.side = side i) (hM : Offset.Models T.visibilityGraph.padNat (base i) A) :
    (forwardCut i dir).steps ≤ 1440 * side i + 260 * VisibleGroupCosts.leftCharge A := by
  let jobs := (forwardPlan T i).filterMap activeJob
  let pos := fun p : Fin n => p.val - base i
  have hValid := forward_plan_valid T i
  have hJob (J : Job (Fin n)) (hJ : J ∈ jobs) := hValid.2 J hJ
  have hNo : jobs.Nodup := hValid.1.imp (fun h he => h.ne (congrArg Job.origin he))
  have hAllow := job_allowances i.1.val pos jobs hNo
    (fun J hJ => (leftCoords i).bound _ (hJob J hJ).1) (fun J hJ => jobs_reach_bound (leftCoords i) J (hJob J hJ).2)
  have hKey (J : Job (Fin n)) (hJ : J ∈ jobs) := forward_job_active T i A hS hM J (hJob J hJ).1 (hJob J hJ).2
  have hWeight : (jobs.map fun J => 3 + 2 * spanClass i.1.val (J.reach pos)).sum ≤ VisibleGroupCosts.leftCharge A :=
    mapped_job_charge jobs hValid.1 (fun J => pos J.origin) _ (fun J hJ => (hKey J hJ).1)
      (fun J hJ K hK hEq => Fin.ext (by
        have hJBase := ((left_bounds i J.origin).mp (hJob J hJ).1).1
        have hKBase := ((left_bounds i K.origin).mp (hJob K hK).1).1
        dsimp [pos] at hEq
        omega)) pos i.1.val (VisibleSweep.height A) (side_le_sweep_height i hS) (leftReach A) (fun J hJ => (hKey J hJ).2)
  have hCost := (forwardCut_properties hX i dir).2.1
  rw [← Finset.mul_sum] at hCost
  change (forwardCut i dir).steps ≤ 400 * side i +
    260 * ∑ k : Fin (2 * side i), allowance i.1.val (jobsIn i.1.val pos jobs k).length at hCost
  change (∑ k : Fin (2 * side i), allowance i.1.val (jobsIn i.1.val pos jobs k).length) ≤
    (jobs.map fun J => 3 + 2 * spanClass i.1.val (J.reach pos)).sum + 4 * side i at hAllow
  omega

theorem backwardCut_charge {n H : ℕ} {T : Terrain (Fin n)} (hX : T.visibilityGraph.Capped) (i : CutIndex H)
    (dir : Directory T.reverse (padded (atMirror n (2 ^ H)) (mirrorBase i + side i) i.1.val))
    (A : Arrays) (hS : A.side = side i) (hM : Offset.Models T.visibilityGraph.padNat (base i) A)
    (first : Fin n → Fin n) (hZero : ∀ v, (first v).val = 0) :
    (backwardCut i dir).steps ≤ 1440 * side i + 260 * VisibleGroupCosts.rightCharge A (VisibleOffset.localFirst i first) := by
  let jobs := (backwardPlan T i).filterMap activeJob
  let key (J : Job (Fin n)ᵒᵈ) := (ofDual J.origin).val - (base i + side i)
  have hValid := backward_plan_valid T i
  have hJob (J : Job (Fin n)ᵒᵈ) (hJ : J ∈ jobs) := hValid.2 J hJ
  have hNo : jobs.Nodup := hValid.1.imp (fun h he => h.ne (congrArg Job.origin he))
  have hAllow := job_allowances i.1.val (mirrorPos i) jobs hNo
    (fun J hJ => (mirrorCoords i).bound _ (hJob J hJ).1) (fun J hJ => jobs_reach_bound (mirrorCoords i) J (hJob J hJ).2)
  have hKey (J : Job (Fin n)ᵒᵈ) (hJ : J ∈ jobs) := backward_job_active T i A hS hM first hZero J (hJob J hJ).1 (hJob J hJ).2
  have hWeight : (jobs.map fun J => 3 + 2 * spanClass i.1.val (J.reach (mirrorPos i))).sum ≤
      VisibleGroupCosts.rightCharge A (VisibleOffset.localFirst i first) :=
    mapped_job_charge jobs hValid.1 key _ (fun J hJ => (hKey J hJ).1)
      (fun J hJ K hK hEq => congrArg toDual (Fin.ext (by
        have hJBase := ((right_bounds i (ofDual J.origin)).mp (hJob J hJ).1).1
        have hKBase := ((right_bounds i (ofDual K.origin)).mp (hJob K hK).1).1
        change (ofDual J.origin).val - (base i + side i) = (ofDual K.origin).val - (base i + side i) at hEq
        change (ofDual J.origin).val = (ofDual K.origin).val
        omega))) (mirrorPos i) i.1.val (VisibleSweep.height A) (side_le_sweep_height i hS) (rightReach A) (fun J hJ => (hKey J hJ).2)
  have hCost := (backwardCut_properties hX i dir).2.1
  rw [← Finset.mul_sum] at hCost
  change (backwardCut i dir).steps ≤ 400 * side i +
    260 * ∑ k : Fin (2 * side i), allowance i.1.val (jobsIn i.1.val (mirrorPos i) jobs k).length at hCost
  change (∑ k : Fin (2 * side i), allowance i.1.val (jobsIn i.1.val (mirrorPos i) jobs k).length) ≤
    (jobs.map fun J => 3 + 2 * spanClass i.1.val (J.reach (mirrorPos i))).sum + 4 * side i at hAllow
  omega

theorem crossingArrays_charge {n H : ℕ} {T : Terrain (Fin n)} (hX : T.visibilityGraph.Capped) (i : CutIndex H)
    (fDir : Directory T (padded (atSlot n) (base i + side i) i.1.val))
    (gDir : Directory T.reverse (padded (atMirror n (2 ^ H)) (mirrorBase i + side i) i.1.val))
    (A : Arrays) (hS : A.side = side i) (hM : Offset.Models T.visibilityGraph.padNat (base i) A)
    (first : Fin n → Fin n) (hZero : ∀ v, (first v).val = 0) :
    (crossingArrays i fDir gDir).steps ≤ 3100 * side i + 260 *
      (VisibleGroupCosts.leftCharge A + VisibleGroupCosts.rightCharge A (VisibleOffset.localFirst i first)) := by
  have hF := forwardCut_charge hX i fDir A hS hM
  have hB := backwardCut_charge hX i gDir A hS hM first hZero
  have hLenF := (forwardCut_properties hX i fDir).2.2
  have hLenB := (backwardCut_properties hX i gDir).2.2
  have hs : 0 < side i := Nat.pow_pos (by decide)
  simp only [crossingArrays, recordTable_steps, localRecords, List.length_map]
  omega

theorem readCrossing_charge {n H : ℕ} {T : Terrain (Fin n)} (hX : T.visibilityGraph.Capped)
    (dir : Directory T (padded (atSlot n) 0 H)) (rev : Directory T.reverse (padded (atMirror n (2 ^ H)) 0 H))
    (i : CutIndex H) (A : Arrays) (hS : A.side = side i) (hM : Offset.Models T.visibilityGraph.padNat (base i) A)
    (first : Fin n → Fin n) (hZero : ∀ v, (first v).val = 0) :
    (readCrossing dir rev i).steps ≤ 3100 * side i + 260 *
      (VisibleGroupCosts.leftCharge A + VisibleGroupCosts.rightCharge A (VisibleOffset.localFirst i first)) + 24 * (H + 1) := by
  unfold readCrossing
  let pair := pickDirectories dir rev i
  exact Nat.add_le_add (crossingArrays_charge hX i pair.out.forward pair.out.backward A hS hM first hZero)
    (pickDirectories_steps dir rev i)

end ConvexLean.DyadicCuts
