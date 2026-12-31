import ConvexLean.HigherStack
import ConvexLean.TerrainBlockers
import ConvexLean.RayCut

/-! The measured monotone scans return the same stopping coordinates as
the order-theoretic terrain blocker on a sorted enumeration. -/

noncomputable section

namespace ConvexLean.HigherStack

open RaySearch (Terrain)

variable {V : Type*}

private theorem find_min [LinearOrder V] {f : V → Bool} {xs : List V} (hOrd : xs.Pairwise (· < ·))
    {w : V} (hFind : xs.find? f = some w) {z : V} (hz : z ∈ xs) (hf : f z = true) : w ≤ z := by
  induction xs with
  | nil => simp at hz
  | cons x xs ih =>
    have hOrd' := List.pairwise_cons.mp hOrd
    by_cases h : f x = true
    · have he : x = w := by simpa only [List.find?_cons_of_pos h, Option.some.injEq] using hFind
      rw [← he]
      rcases List.mem_cons.mp hz with rfl | hz
      · exact le_rfl
      · exact (hOrd'.1 z hz).le
    · have hTail : xs.find? f = some w := by simpa only [List.find?_cons_of_neg h] using hFind
      rcases List.mem_cons.mp hz with rfl | hz
      · exact (h hf).elim
      · exact ih hOrd'.2 hTail hz

def stopValue (stop : Option V) : WithTop V :=
  match stop with
  | none => ⊤
  | some v => (v : WithTop V)

theorem suffix_find_firstHigher [LinearOrder V] [Fintype V] (T : Terrain V) {p : V} {tail : List V}
    (hOrd : (p :: tail).Pairwise (· < ·)) (hTail : ∀ w, p < w → w ∈ tail) :
    stopValue (tail.find? (exceeds (fun v => (T.pt v).2) (T.pt p).2)) = T.firstHigher p := by
  classical
  let pred := exceeds (fun v => (T.pt v).2) (T.pt p).2
  let higher : Finset V := Finset.univ.filter fun w => p < w ∧ (T.pt p).2 < (T.pt w).2
  change stopValue (tail.find? pred) = higher.min
  have hOrd' := List.pairwise_cons.mp hOrd
  cases h : tail.find? pred with
  | none =>
    have hEmpty : higher = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨_, hpw, hW⟩ := Finset.mem_filter.mp hw
      have hf : pred w = true := by simp [pred, exceeds, hW]
      exact (List.find?_eq_none.mp h w (hTail w hpw)) hf
    rw [hEmpty]
    simp [stopValue]
  | some w =>
    have hwn := List.mem_of_find?_eq_some h
    have hwF := List.find?_some h
    have hw : w ∈ higher := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, hOrd'.1 _ hwn, by simpa [pred, exceeds] using hwF⟩
    apply le_antisymm _ (Finset.min_le hw)
    apply Finset.le_min_iff.mpr
    intro z hz
    obtain ⟨_, hpz, hZ⟩ := Finset.mem_filter.mp hz
    exact WithTop.coe_le_coe.mpr (find_min hOrd'.2 h (hTail z hpz) (by simp [pred, exceeds, hZ]))

private theorem mem_ref_at (height : V → ℝ) (pre : List V) (p : V) (tail : List V) :
    (p, tail.find? (exceeds height (height p))) ∈ stopsRef height (pre ++ p :: tail) := by
  induction pre with
  | nil => simp [stopsRef]
  | cons z pre ih => exact List.mem_cons_of_mem _ ih

theorem stopsRef_keys (height : V → ℝ) (xs : List V) :
    (stopsRef height xs).map Prod.fst = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [stopsRef, ih]

theorem both_keys (height : V → ℝ) (xs : List V) :
    ((both height xs).out.1.map Prod.fst = xs) ∧ ((both height xs).out.2.map Prod.fst = xs) := by
  rw [(both_verified _ _).1]
  simp [List.map_reverse, stopsRef_keys]

theorem right_scan_contains_stop [LinearOrder V] [Fintype V] (T : Terrain V) (pre tail : List V) (p : V)
    (hOrd : (pre ++ p :: tail).Pairwise (· < ·)) (hAll : ∀ w : V, w ∈ pre ++ p :: tail) :
    ∃ stop, (p, stop) ∈ (both (fun v => (T.pt v).2) (pre ++ p :: tail)).out.2 ∧
      stopValue stop = T.firstHigher p := by
  have hPairs := List.pairwise_append.mp hOrd
  have hTail (w : V) (hw : p < w) : w ∈ tail := by
    rcases List.mem_append.mp (hAll w) with hp | ht
    · exact (hw.not_gt (hPairs.2.2 w hp p (by simp))).elim
    · rcases List.mem_cons.mp ht with he | ht
      · exact (hw.ne he.symm).elim
      · exact ht
  refine ⟨tail.find? (exceeds (fun v => (T.pt v).2) (T.pt p).2), ?_,
    suffix_find_firstHigher T hPairs.2.1 hTail⟩
  rw [(both_verified _ _).1]
  exact mem_ref_at (fun v => (T.pt v).2) pre p tail

theorem left_scan_contains_stop [LinearOrder V] [Fintype V] (T : Terrain V) (pre tail : List V) (p : V)
    (hOrd : (pre ++ p :: tail).Pairwise (· < ·)) (hAll : ∀ w : V, w ∈ pre ++ p :: tail) :
    ∃ stop : Option V, (p, stop) ∈ (both (fun v => (T.pt v).2) (pre ++ p :: tail)).out.1 ∧
      stopValue (V := OrderDual V) stop = T.reverse.firstHigher (OrderDual.toDual p) := by
  have hSplit : (pre ++ p :: tail).reverse = tail.reverse ++ p :: pre.reverse := by simp
  have hRev : (tail.reverse ++ p :: pre.reverse).Pairwise (fun u v : V => v < u) := by
    rw [← hSplit, List.pairwise_reverse]
    exact hOrd
  have hPairs := List.pairwise_append.mp hRev
  have hPre (w : OrderDual V) (hw : OrderDual.toDual p < w) : w ∈ pre.reverse := by
    let v := OrderDual.ofDual w
    change v < p at hw
    change v ∈ pre.reverse
    have hMem : v ∈ tail.reverse ++ p :: pre.reverse := by
      rw [← hSplit, List.mem_reverse]
      exact hAll v
    rcases List.mem_append.mp hMem with hL | hR
    · exact (hw.not_gt (hPairs.2.2 v hL p (by simp))).elim
    · rcases List.mem_cons.mp hR with he | hR
      · exact (hw.ne he).elim
      · exact hR
  refine ⟨pre.reverse.find? (exceeds (fun v => (T.pt v).2) (T.pt p).2), ?_,
    suffix_find_firstHigher T.reverse hPairs.2.1 hPre⟩
  rw [(both_verified _ _).1, List.mem_reverse, hSplit]
  exact mem_ref_at (fun v => (T.pt v).2) tail.reverse p pre.reverse

end ConvexLean.HigherStack
