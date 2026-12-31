import ConvexLean.VisibilityParentRunScan

/-! Charge each enumerated parent run to its unique departure on the boundary. -/
namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)

variable {n : ℕ} {P : Input n} {R : Set Point}

def allParentRuns (C : BoundaryOrder n) (parents : Fin n → ParentMap n) : List (Fin n × ParentRun n) :=
  (List.finRange n).flatMap fun v => (scanParentRuns C parents v n 1).out.map fun run => (v, run)

theorem mem_allParentRuns (C : BoundaryOrder n) (parents : Fin n → ParentMap n) (v : Fin n)
    (run : ParentRun n) : (v, run) ∈ allParentRuns C parents ↔ run ∈ (scanParentRuns C parents v n 1).out := by
  simp [allParentRuns]

private theorem allParentRuns_nodup (C : BoundaryOrder n) (trees : ∀ t : Fin n, RootPaths P R t)
    (hNoCrossing : BoundaryNoncrossing C trees) : (allParentRuns C (rootParents trees)).Nodup := by
  rw [allParentRuns, List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro v _
    have hStop := scanParentRuns_stops_ordered C trees hNoCrossing v n 1 (by decide)
    have hUnique : (scanParentRuns C (rootParents trees) v n 1).out.Nodup :=
      List.nodup_iff_pairwise_ne.mpr (hStop.imp fun h hEq => h.ne (congrArg ParentRun.stop hEq))
    exact hUnique.map (fun _ _ h => (Prod.mk.inj h).2)
  · apply (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange n)).imp
    intro u v hUV x hU hV
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hU
    obtain ⟨q, _, he⟩ := List.mem_map.mp hV
    exact hUV (Prod.mk.inj he).1.symm

theorem allParentRuns_budget (C : BoundaryOrder n) (trees : ∀ t : Fin n, RootPaths P R t)
    (hNoCrossing : BoundaryNoncrossing C trees) (hx : Function.Injective fun v => (P.pt v).1) :
    (allParentRuns C (rootParents trees)).length ≤ n + 2 * (visibleEdges P R).card := by
  classical
  let runs := allParentRuns C (rootParents trees)
  let keys := runs.toFinset
  have hIn (r : ↥keys) : r.val.2 ∈ (scanParentRuns C (rootParents trees) r.val.1 n 1).out :=
    (mem_allParentRuns C (rootParents trees) _ _).mp (List.mem_toFinset.mp r.property)
  let departure (r : ↥keys) := scanParentRuns_departure C trees hNoCrossing r.val.1 n 1 (by decide) (hIn r)
  let toChange (r : ↥keys) : ChangeSite C.next (rootParents trees) :=
    ⟨(C.fromRoot r.val.1 (Classical.choose (departure r)), r.val.1), (Classical.choose_spec (departure r)).2⟩
  have hInj : Function.Injective toChange := by
    intro a b h
    have hKey := congrArg Subtype.val h
    have hTarget : a.val.1 = b.val.1 := congrArg Prod.snd hKey
    have hRoot : C.fromRoot a.val.1 (Classical.choose (departure a)) =
        C.fromRoot b.val.1 (Classical.choose (departure b)) := congrArg Prod.fst hKey
    let ia : Fin n := Classical.choose (departure a)
    let ib : Fin n := Classical.choose (departure b)
    change C.fromRoot a.val.1 ia = C.fromRoot b.val.1 ib at hRoot
    rw [← hTarget] at hRoot
    have hRank := congrArg Fin.val ((C.fromRoot a.val.1).injective hRoot)
    have hStopA := (Classical.choose_spec (departure a)).1
    have hStopB := (Classical.choose_spec (departure b)).1
    change ia.val + 1 = a.val.2.stop at hStopA
    change ib.val + 1 = b.val.2.stop at hStopB
    have hStop : a.val.2.stop = b.val.2.stop := by omega
    apply Subtype.ext
    refine Prod.ext hTarget ?_
    have hB : b.val.2 ∈ (scanParentRuns C (rootParents trees) a.val.1 n 1).out := hTarget.symm ▸ hIn b
    obtain ⟨i, hi, hAtA⟩ := List.mem_iff_getElem.mp (hIn a)
    obtain ⟨j, hj, hAtB⟩ := List.mem_iff_getElem.mp hB
    have hOrder := List.pairwise_iff_getElem.mp (scanParentRuns_stops_ordered C trees hNoCrossing a.val.1 n 1 (by decide))
    rcases lt_trichotomy i j with he | rfl | he
    · exact ((hOrder i j hi hj he).ne (by rw [hAtA, hAtB, hStop])).elim
    · exact hAtA.symm.trans hAtB
    · exact ((hOrder j i hj hi he).ne (by rw [hAtA, hAtB, hStop])).elim
  have hKeys := Fintype.card_le_of_injective toChange hInj
  rw [Fintype.card_coe] at hKeys
  have hCount := allParentRuns_nodup C trees hNoCrossing
  change runs.Nodup at hCount
  change runs.toFinset.card ≤ _ at hKeys
  rw [List.toFinset_card_of_nodup hCount] at hKeys
  exact hKeys.trans (change_count_le_visibility hx C.next (rootParents trees) (rootParents_visible trees)
    (one_departure_of_intervals C (rootParents trees) (rootParents_none_iff trees) (rootParents_intervals C trees hNoCrossing)))

def scanAllParentRuns (C : BoundaryOrder n) (parents : Fin n → ParentMap n) : Counted (List (Fin n × ParentRun n)) :=
  let scans := (List.finRange n).map fun v => (v, scanParentRuns C parents v n 1)
  ⟨scans.flatMap (fun row => row.2.out.map fun run => (row.1, run)),
    (scans.map fun row => row.2.steps + 8 * row.2.out.length + 8).sum + 4⟩

theorem scanAllParentRuns_out (C : BoundaryOrder n) (parents : Fin n → ParentMap n) :
    (scanAllParentRuns C parents).out = allParentRuns C parents := by
  simp only [scanAllParentRuns, List.flatMap_map, allParentRuns]

theorem scanAllParentRuns_steps (C : BoundaryOrder n) (trees : ∀ t : Fin n, RootPaths P R t)
    (hNoCrossing : BoundaryNoncrossing C trees) (hx : Function.Injective (fun v => (P.pt v).1)) :
    (scanAllParentRuns C (rootParents trees)).steps ≤
      (16 * (n.log2 + 1) + 24) * (n + 2 * (visibleEdges P R).card) + 12 * n + 4 := by
  let rows (v : Fin n) := scanParentRuns C (rootParents trees) v n 1
  let fee (v : Fin n) := (rows v).steps + 8 * (rows v).out.length + 8
  let factor := 16 * (n.log2 + 1) + 24
  have hFee (v : Fin n) : fee v ≤ factor * (rows v).out.length + 12 := by
    have hRun := scanParentRuns_steps C (rootParents trees) v n 1
    change (rows v).steps ≤ (rows v).out.length * (16 * (n.log2 + 1) + 16) + 4 at hRun
    change (rows v).steps + 8 * (rows v).out.length + 8 ≤ factor * (rows v).out.length + 12
    rw [Nat.mul_comm factor]
    simp only [factor, Nat.mul_add] at hRun ⊢
    omega
  have hAll : (List.finRange n).toFinset = Finset.univ := by ext i; simp
  have hSize : (allParentRuns C (rootParents trees)).length = ∑ v, (rows v).out.length := by
    simp only [allParentRuns, List.length_flatMap, List.length_map]
    rw [← List.sum_toFinset _ (List.nodup_finRange n), hAll]
  simp only [scanAllParentRuns, List.map_map, Function.comp_def]
  change ((List.finRange n).map fee).sum + 4 ≤ _
  rw [← List.sum_toFinset _ (List.nodup_finRange n), hAll]
  have hMass := allParentRuns_budget C trees hNoCrossing hx
  calc
    _ ≤ (∑ v, (factor * (rows v).out.length + 12)) + 4 :=
      Nat.add_le_add_right (Finset.sum_le_sum (fun v _ => hFee v)) 4
    _ = factor * (allParentRuns C (rootParents trees)).length + 12 * n + 4 := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← hSize]
      push_cast
      ring
    _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left factor hMass) _) _

end ConvexLean.PolygonVisibility.ParentJournal
