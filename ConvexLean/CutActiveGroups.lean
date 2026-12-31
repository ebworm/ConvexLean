import ConvexLean.CutBuckets

/-! Linear formation of reach groups. The first `2^h` addresses are
    reserved for earlier classes, then the class-`h` block index is added. -/
namespace ConvexLean.CutSchedule

open Cost (Counted)
open OccupiedCells (spanClass blockWidth block_index_lt)

def groupAddress (H reach x : ℕ) : ℕ :=
  let h := spanClass H reach
  2 ^ h + x / blockWidth H h

theorem groupAddress_log {H reach x : ℕ} (hx : x < 2 ^ H) :
    (groupAddress H reach x).log2 = spanClass H reach := by
  let h := spanClass H reach
  have hh : h ≤ H := Nat.sub_le _ _
  have hj := block_index_lt (h := h) hh hx
  have hLow : 2 ^ h ≤ groupAddress H reach x := Nat.le_add_right ..
  have hPos : 0 < groupAddress H reach x := (Nat.pow_pos (by decide : 0 < (2 : ℕ))).trans_le hLow
  have hHigh : groupAddress H reach x < 2 ^ (h+1) := by
    change 2 ^ h + x / blockWidth H h < 2 ^ (h+1)
    rw [Nat.pow_succ]
    omega
  exact le_antisymm (Nat.le_of_lt_succ ((Nat.log2_lt hPos.ne').mpr hHigh))
    ((Nat.le_log2 hPos.ne').mpr hLow)

theorem groupAddress_lt {H reach x : ℕ} (hx : x < 2 ^ H) : groupAddress H reach x < 2 ^ (H+1) := by
  let h := spanClass H reach
  have hh : h ≤ H := Nat.sub_le _ _
  have hj := block_index_lt hh hx
  have hp : (2 : ℕ) ^ h ≤ 2 ^ H := Nat.pow_le_pow_right (by decide) hh
  change 2 ^ h + x / blockWidth H h < 2 ^ (H+1)
  rw [Nat.pow_succ]
  omega

theorem groupAddress_eq {H reach x h j : ℕ} (hx : x < 2 ^ H) (hj : j < 2 ^ h) :
    groupAddress H reach x = 2 ^ h + j ↔ spanClass H reach = h ∧ x / blockWidth H h = j := by
  constructor
  · intro he
    have ht := groupAddress_log (reach := reach) hx
    rw [he] at ht
    have hp : 0 < (2 : ℕ) ^ h := Nat.pow_pos (by decide)
    have hPos : 0 < 2 ^ h + j := by omega
    have hLog : (2 ^ h + j).log2 = h := by
      apply le_antisymm
      · apply Nat.le_of_lt_succ
        apply (Nat.log2_lt hPos.ne').mpr
        rw [Nat.pow_succ]
        omega
      · exact (Nat.le_log2 hPos.ne').mpr (Nat.le_add_right ..)
    have hClass := ht.symm.trans hLog
    unfold groupAddress at he
    simp only [hClass, Nat.add_left_cancel_iff] at he
    exact ⟨hClass, he⟩
  · rintro ⟨hh, he⟩
    simp [groupAddress, hh, he]

def leftReach (A : Arrays) (x : ℕ) : ℕ := max 1 ((A.r x).getD x - x)
def rightReach (A : Arrays) (y : ℕ) : ℕ := max 1 (y - (A.l y).getD y)

def activeGroups (H : ℕ) (active : ℕ → Bool) (reach : ℕ → ℕ) : Counted (Array (List ℕ)) :=
  let source := (List.range (2 ^ H)).filter active
  let result := bucket (2 ^ (H+1)) (fun x => groupAddress H (reach x) x) source
  ⟨result.out, result.steps + 8 * 2 ^ H + 4⟩

def leftGroups (A : Arrays) (H : ℕ) := activeGroups H (fun x => (A.f x).isSome) (leftReach A)
def rightGroups (A : Arrays) (H : ℕ) := activeGroups H (fun x => (A.g x).isSome) (rightReach A)

theorem activeGroups_steps (H : ℕ) (active : ℕ → Bool) (reach : ℕ → ℕ) :
    (activeGroups H active reach).steps ≤ 28 * 2 ^ H + 8 := by
  have h := List.length_filter_le (p := active) (l := List.range (2 ^ H))
  simp only [activeGroups, bucket, scatter_steps, List.length_range, Nat.pow_succ] at ⊢ h
  omega

theorem activeGroups_out (H : ℕ) (active : ℕ → Bool) (reach : ℕ → ℕ) {h j : ℕ}
    (hh : h ≤ H) (hj : j < 2 ^ h) :
    (activeGroups H active reach).out.getD (2 ^ h + j) [] =
      ((List.range (2 ^ H)).filter active).filter
        (fun x => decide (spanClass H (reach x) = h ∧ x / blockWidth H h = j)) := by
  have hp : (2 : ℕ) ^ h ≤ 2 ^ H := Nat.pow_le_pow_right (by decide) hh
  have hi : (2 : ℕ) ^ h + j < 2 ^ (H+1) := by rw [Nat.pow_succ]; omega
  change (bucket (2 ^ (H+1)) (fun x => groupAddress H (reach x) x) ((List.range (2 ^ H)).filter active)).out.getD
    (2 ^ h + j) [] = _
  rw [bucket_get _ _ _ hi]
  apply List.filter_congr
  intro x hx
  have hx' := List.mem_range.mp (List.mem_filter.mp hx).1
  exact Bool.eq_iff_iff.mpr (by simpa using groupAddress_eq (reach := reach x) hx' hj)

theorem activeGroups_sorted (H : ℕ) (active : ℕ → Bool) (reach : ℕ → ℕ) {h j : ℕ}
    (hh : h ≤ H) (hj : j < 2 ^ h) :
    ((activeGroups H active reach).out.getD (2 ^ h + j) []).Pairwise (· < ·) := by
  rw [activeGroups_out H active reach hh hj]
  exact List.pairwise_lt_range.filter _ |>.filter _

end ConvexLean.CutSchedule
