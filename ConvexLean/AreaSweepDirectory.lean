import ConvexLean.AreaSweepTape
import ConvexLean.AreaSweepCover
import ConvexLean.RayRank

/-! The predecessor of a query abscissa selects the tree for the slab immediately to its right. -/
namespace ConvexLean.AreaEnvelope

open Cost (Counted)
open BalancedStatus (Balanced size)
open scoped Classical

noncomputable section

variable {n : ℕ}

def readBandSnapshot (rows : Array (BandSnapshot n)) (keys : Array ℝ) (x : ℝ) : Counted (Option (BandSnapshot n)) :=
  let index := RayRank.probe keys x
  ⟨if index.out = 0 then none else rows[index.out - 1]?, 16 * index.steps + 8⟩

theorem readBandSnapshot_steps (rows : Array (BandSnapshot n)) (keys : Array ℝ) (x : ℝ) :
    (readBandSnapshot rows keys x).steps ≤ 16 * keys.size.log2 + 24 := by
  have h := RayRank.probe_steps_le keys x
  change 16 * (RayRank.probe keys x).steps + 8 ≤ _
  omega

theorem readBandSnapshot_exact (rows : List (BandSnapshot n)) (x : ℝ)
    (hSorted : rows.Pairwise fun a b => a.left < b.left)
    (hSpans : ∀ (i : ℕ) a b, rows[i]? = some a → rows[i + 1]? = some b → a.right = b.left)
    (hFloor : ∃ row ∈ rows, row.left ≤ x) (hCeil : ∃ row ∈ rows, x < row.left) :
    ∃ row ∈ rows, (readBandSnapshot rows.toArray (rows.map BandSnapshot.left).toArray x).out = some row ∧
      row.left ≤ x ∧ x < row.right := by
  let listMarks := rows.map BandSnapshot.left
  let keys := listMarks.toArray
  let k := (listMarks.filter fun e => decide (e ≤ x)).length
  have hKeys : (keys.size : ℕ) = rows.length := by simp [keys, listMarks]
  have hMonotone : listMarks.Pairwise (· ≤ ·) := List.pairwise_map.mpr (hSorted.imp fun h => h.le)
  have hK (i : ℕ) (hi : i < keys.size) : keys.getD i 0 ≤ x ↔ i < k := by
    rw [← Array.getElem_eq_getD (h := hi)]
    exact RayRank.sorted_getElem_le_iff hMonotone x (by simpa [keys] using hi)
  have hLimit : k ≤ keys.size := by simpa [k, keys] using List.length_filter_le (fun z : ℝ => decide (z ≤ x)) listMarks
  have hIndex : (RayRank.probe keys x).out = k := RayRank.binary_out _ _ _ _ _ _ Nat.lt_log2_self (Nat.zero_le k) (by simpa using hLimit)
    (fun i _ hi => hK i (by simpa using hi))
  obtain ⟨below, hB, hBelow⟩ := hFloor
  obtain ⟨above, hA, hAbove⟩ := hCeil
  obtain ⟨low, hl, hL⟩ := List.mem_iff_getElem.mp hB
  obtain ⟨high, hh, hH⟩ := List.mem_iff_getElem.mp hA
  have readKey (i : ℕ) (hi : i < rows.length) : keys.getD i 0 = rows[i].left := by
    rw [← Array.getElem_eq_getD (h := hKeys.symm ▸ hi)]
    simp [keys, listMarks, hi]
  have hLow : low < k := (hK low (hKeys.symm ▸ hl)).mp (by rwa [readKey low hl, hL])
  have hHigh : k ≤ high := le_of_not_gt (fun h => hAbove.not_ge (by
    have he := (hK high (hKeys.symm ▸ hh)).mpr h
    rwa [readKey high hh, hH] at he))
  have hPos : 0 < k := (Nat.zero_le low).trans_lt hLow
  have hBelowRange : k - 1 < rows.length := by omega
  have hAboveRange : k < rows.length := hHigh.trans_lt hh
  let row := rows[k - 1]
  let next := rows[k]
  have hLeft : row.left ≤ x := by
    have he := (hK (k - 1) (hKeys.symm ▸ hBelowRange)).mpr (by omega)
    rwa [readKey _ hBelowRange] at he
  have hNext : x < next.left := by
    apply lt_of_not_ge
    intro he
    have hk := (hK k (hKeys.symm ▸ hAboveRange)).mp (by rwa [readKey _ hAboveRange])
    omega
  have hSpan : row.right = next.left := hSpans (k - 1) row next (List.getElem?_eq_getElem hBelowRange) (by
    rw [show k - 1 + 1 = k by omega]
    exact List.getElem?_eq_getElem hAboveRange)
  refine ⟨row, List.getElem_mem hBelowRange, ?_, hLeft, hSpan.symm ▸ hNext⟩
  change (readBandSnapshot rows.toArray keys x).out = some row
  simp only [readBandSnapshot, hIndex, ite_eq_right hPos.ne', List.getElem?_toArray]
  exact List.getElem?_eq_getElem hBelowRange

end
end ConvexLean.AreaEnvelope
