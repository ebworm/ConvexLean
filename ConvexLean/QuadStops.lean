import ConvexLean.QuadVisibilityRank

/-! The nearest-higher rank intervals are materialized by the two stack
scans on the sorted terrain. -/

noncomputable section

namespace ConvexLean.EmptyQuadIncidence

open Cost (Counted)
open Projection (GeneralPosition RightVertex terrainPoint terrainOrder projectedTerrain rankLookup rankLookup_get)
open EmptyDenseSolve (sortTerrain sortTerrain_eq)
open CutDAGAdapter (terrainIndex terrainIndex_lt)
open scoped Classical

variable {n : Nat}

private abbrev Size (Q : Input n) (p : Fin n) := Nat.card (RightVertex Q p)

private theorem row_eq_of_key {A B : Type} {rows : List (A × B)} (hNo : (rows.map Prod.fst).Nodup)
    {a : A} {u v : B} (hu : (a, u) ∈ rows) (hv : (a, v) ∈ rows) : u = v := by
  induction rows with
  | nil => simp at hu
  | cons row rows ih =>
    obtain ⟨hHead, hTail⟩ := List.nodup_cons.mp hNo
    rcases List.mem_cons.mp hu with heU | hu <;> rcases List.mem_cons.mp hv with heV | hv
    · exact congrArg Prod.snd (heU.trans heV.symm)
    · rw [← heU] at hHead
      exact (hHead (List.mem_map.mpr ⟨(a, v), hv, rfl⟩)).elim
    · rw [← heV] at hHead
      exact (hHead (List.mem_map.mpr ⟨(a, u), hu, rfl⟩)).elim
    · exact ih hTail hu hv

private theorem row_key {A B : Type} {rows : List (A × B)} {keys : List A}
    (h : rows.map Prod.fst = keys) {i : Nat} (hi : i < rows.length) (hk : i < keys.length) :
    rows[i].1 = keys[i] := by
  have he := congrArg (fun xs : List A => xs[i]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hk,
    Option.map_some, Option.some.injEq] at he
  exact he

private def inverseAt (Q : Input n) (p : Fin n) (hGP : GeneralPosition Q) (ranks : Array Nat)
    (hRanks : ∀ i : Fin (Size Q p), ranks.getD (terrainIndex Q p hGP i).val.val 0 = i.val)
    (z : RightVertex Q p) : Fin (Size Q p) :=
  ⟨ranks.getD z.val.val 0, by
    obtain ⟨i, rfl⟩ := (terrainIndex Q p hGP).toEquiv.surjective z
    change ranks.getD (terrainIndex Q p hGP i).val.val 0 < _
    rw [hRanks i]
    exact i.isLt⟩

private theorem inverseAt_correct (Q : Input n) (p : Fin n) (hGP : GeneralPosition Q) (ranks : Array Nat)
    (hRanks : ∀ i : Fin (Size Q p), ranks.getD (terrainIndex Q p hGP i).val.val 0 = i.val)
    (z : RightVertex Q p) : terrainIndex Q p hGP (inverseAt Q p hGP ranks hRanks z) = z := by
  obtain ⟨i, rfl⟩ := (terrainIndex Q p hGP).toEquiv.surjective z
  exact congrArg (terrainIndex Q p hGP).toEquiv (Fin.ext (hRanks i))

private theorem sortedTerrain_complete (Q : Input n) (p : Fin n) (hGP : GeneralPosition Q)
    (z : RightVertex Q p) : z ∈ (sortTerrain Q p).out := by
  obtain ⟨i, rfl⟩ := (terrainIndex Q p hGP).toEquiv.surjective z
  rw [sortTerrain_eq Q p hGP]
  exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩

private theorem sortedTerrain_strict (Q : Input n) (p : Fin n) (hGP : GeneralPosition Q) :
    (sortTerrain Q p).out.Pairwise (fun u v => (terrainPoint Q p u).1 < (terrainPoint Q p v).1) := by
  rw [sortTerrain_eq Q p hGP, List.pairwise_map]
  exact (List.pairwise_lt_finRange _).imp fun h => (terrainIndex_lt Q p hGP).mpr h

private theorem sortedTerrain_at (Q : Input n) (p : Fin n) (hGP : GeneralPosition Q)
    (y : Fin (Size Q p)) (hy : y.val < (sortTerrain Q p).out.length) :
    (sortTerrain Q p).out[y.val] = terrainIndex Q p hGP y := by
  have h := congrArg (fun xs : List (RightVertex Q p) => xs[y.val]?) (sortTerrain_eq Q p hGP)
  have hI : y.val < (List.finRange (Size Q p)).length := by simpa using y.isLt
  simp only [List.getElem?_map, List.getElem?_eq_getElem hy, List.getElem?_eq_getElem hI,
    List.getElem_finRange, Option.map_some, Option.some.injEq] at h
  exact h.trans (congrArg (terrainIndex Q p hGP).toEquiv (Fin.ext rfl))

def computeRankStops (Q : Input n) (p : Fin n) (hGP : GeneralPosition Q) : Counted (RankStops (p := p) Q hGP) := by
  let sorted := sortTerrain Q p
  let ranks := rankLookup Q p
  let locate := inverseAt Q p hGP ranks.out (rankLookup_get Q p hGP)
  let height := fun z : RightVertex Q p => (terrainPoint Q p z).2
  let scanned := HigherStack.both height sorted.out
  let left := scanned.out.1.toArray
  let right := scanned.out.2.toArray
  have hKeys := HigherStack.both_keys height sorted.out
  have hLen : sorted.out.length = Size Q p := by simp [sorted, sortTerrain_eq Q p hGP]
  have hL : scanned.out.1.length = Size Q p := by
    have h := congrArg List.length hKeys.1
    rwa [List.length_map, hLen] at h
  have hR : scanned.out.2.length = Size Q p := by
    have h := congrArg List.length hKeys.2
    rwa [List.length_map, hLen] at h
  let previous := fun y : Fin (Size Q p) =>
    (left[y.val]'(by simpa [left, hL] using y.isLt)).2.map locate
  let next := fun y : Fin (Size Q p) =>
    (right[y.val]'(by simpa [right, hR] using y.isLt)).2.map locate
  have hOrd := sortedTerrain_strict Q p hGP
  have hNo : sorted.out.Nodup := hOrd.imp (fun ht he => ht.ne (congrArg (fun x => (terrainPoint Q p x).1) he))
  have hAll := sortedTerrain_complete Q p hGP
  let order := terrainOrder Q p hGP
  let T := projectedTerrain Q p hGP
  have readStop (rows : List (RightVertex Q p × Option (RightVertex Q p))) (hRows : rows.map Prod.fst = sorted.out)
      (y : Fin (Size Q p)) (hy : y.val < rows.length) {stop : Option (RightVertex Q p)}
      (hMember : (terrainIndex Q p hGP y, stop) ∈ rows) : rows[y.val].2 = stop := by
    have hy' : y.val < sorted.out.length := by rw [hLen]; exact y.isLt
    have hKey := (row_key hRows hy hy').trans (sortedTerrain_at Q p hGP y hy')
    have hAt : (terrainIndex Q p hGP y, rows[y.val].2) ∈ rows := by
      rw [← hKey, Prod.eta]
      exact List.getElem_mem hy
    exact row_eq_of_key (by rw [hRows]; exact hNo) hAt hMember
  have hPrev : PrevStopsValid Q p hGP previous := by
    intro y
    let v := terrainIndex Q p hGP y
    obtain ⟨pre, tail, hSplit⟩ := List.mem_iff_append.mp (hAll v)
    have hInc : List.Pairwise (fun a b => @LT.lt _ order.toLT a b) (pre ++ v :: tail) := by
      rw [← hSplit]
      exact hOrd
    have hFull (w : RightVertex Q p) : w ∈ pre ++ v :: tail := by rw [← hSplit]; exact hAll w
    obtain ⟨stop, hMember, hStop⟩ := @HigherStack.left_scan_contains_stop _ order inferInstance T pre tail v hInc hFull
    have hAt : (v, stop) ∈ scanned.out.1 := by
      unfold scanned sorted
      rw [hSplit]
      exact hMember
    have he := readStop scanned.out.1 hKeys.1 y (by simpa [hL] using y.isLt) hAt
    change HigherStack.stopValue (((left[y.val]'(by simpa [left, hL] using y.isLt)).2.map locate).map
      (fun s => OrderDual.toDual (terrainIndex Q p hGP s))) = _
    simp only [left, List.getElem_toArray, he, Option.map_map, Function.comp_def, locate, inverseAt_correct]
    cases stop <;> exact hStop
  have hNext : NextStopsValid Q p hGP next := by
    intro y
    let v := terrainIndex Q p hGP y
    obtain ⟨pre, tail, hSplit⟩ := List.mem_iff_append.mp (hAll v)
    have hInc : List.Pairwise (fun a b => @LT.lt _ order.toLT a b) (pre ++ v :: tail) := by
      rw [← hSplit]
      exact hOrd
    have hFull (w : RightVertex Q p) : w ∈ pre ++ v :: tail := by rw [← hSplit]; exact hAll w
    obtain ⟨stop, hMember, hStop⟩ := @HigherStack.right_scan_contains_stop _ order inferInstance T pre tail v hInc hFull
    have hAt : (v, stop) ∈ scanned.out.2 := by
      unfold scanned sorted
      rw [hSplit]
      exact hMember
    have he := readStop scanned.out.2 hKeys.2 y (by simpa [hR] using y.isLt) hAt
    change HigherStack.stopValue (((right[y.val]'(by simpa [right, hR] using y.isLt)).2.map locate).map
      (fun s => terrainIndex Q p hGP s)) = _
    simp only [right, List.getElem_toArray, he, Option.map_map, Function.comp_def, locate, inverseAt_correct]
    cases stop <;> exact hStop
  exact ⟨rankStopsOfBlockers hPrev hNext, sorted.steps + ranks.steps + scanned.steps + 8 * sorted.out.length + 8⟩

theorem computeRankStops_steps (Q : Input n) (p : Fin n) (hGP : GeneralPosition Q) :
    (computeRankStops Q p hGP).steps ≤ (sortTerrain Q p).steps + (rankLookup Q p).steps +
      64 * (sortTerrain Q p).out.length + 18 := by
  have h := (HigherStack.both_verified (fun z : RightVertex Q p => (terrainPoint Q p z).2)
    (sortTerrain Q p).out).2
  simp only [computeRankStops]
  omega

theorem computeRankStops_steps_log (Q : Input n) (p : Fin n) (hGP : GeneralPosition Q) :
    (computeRankStops Q p hGP).steps ≤ 256 * (n.log2 + 2) * max 1 n + 128 * n + 50 := by
  have hSort : (sortTerrain Q p).steps ≤ (rankLookup Q p).steps := by
    simp only [rankLookup]
    omega
  have hSize : (sortTerrain Q p).out.length ≤ n := by
    have hPerm := Cost.sort_perm (EmptyDenseSolve.terrainLE Q p) 32 (EmptyDenseSolve.rightward Q p)
    change (Cost.sort (EmptyDenseSolve.terrainLE Q p) 32 (EmptyDenseSolve.rightward Q p)).out.length ≤ n
    rw [hPerm.length_eq]
    simpa [EmptyDenseSolve.rightward] using
      List.length_filterMap_le (EmptyDenseSolve.asRight Q p) (List.finRange n)
  have hRank := Projection.rankLookup_steps_log Q p
  calc
    _ ≤ 2 * (128 * (n.log2 + 2) * max 1 n) + 128 * n + 50 := by
      have h := computeRankStops_steps Q p hGP
      omega
    _ = _ := by ring

theorem count_with_computed_stops_correct (P : Input n) (hGP : GeneralPosition P)
    (prepare : (p : Fin n) → Counted (EmptyDagSolve.AnchorDAG (sheared P) p))
    (hU : ∀ p, (prepare p).out.Unambiguous)
    (full : ∀ p, MeasuredCuts (sheared P) p ((generalPosition_sheared_iff P).mpr hGP))
    (bounded : ∀ p, MeasuredCuts (reflectX (sheared P)) p
      (reflectX_generalPosition (sheared P) ((generalPosition_sheared_iff P).mpr hGP))) :
    let hShear := (generalPosition_sheared_iff P).mpr hGP
    let visibility := assembleVisibilityTables (sheared P) hShear full bounded
      (fun p => computeRankStops (reflectX (sheared P)) p (reflectX_generalPosition (sheared P) hShear))
    (runFromVisibility P prepare visibility).out =
      ((convexCycles (sheared P)).card, (nonconvexCycles (sheared P)).card) := by
  exact count_from_visibility_cuts_correct P hGP prepare hU full bounded _

end ConvexLean.EmptyQuadIncidence
