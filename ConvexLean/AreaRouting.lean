import ConvexLean.AreaTraversal
import ConvexLean.SparsePortOffsets

/-! The chronological area traversal visits every cut of the same dyadic
hierarchy used by the prepared sparse terrain graph. -/

namespace ConvexLean.AreaTraversal

open DyadicCuts (CutIndex base side)
open CutSchedule.SparsePortOffsets (slot)

def scheduledSlot (H base j : Nat) : Nat := (1 <<< (H - (j + 1))) + (base >>> (j + 1))

theorem scheduledSlot_base (i : CutIndex H) : scheduledSlot H (base i) i.1.val = slot i := by
  unfold scheduledSlot slot CutSchedule.SparsePortOffsets.depth base side
  rw [Nat.shiftLeft_eq, one_mul, Nat.shiftRight_eq_div_pow, pow_succ]
  have hProd : 2 * i.2.val * 2 ^ i.1.val = i.2.val * (2 ^ i.1.val * 2) := by ring
  rw [hProd, Nat.mul_div_cancel _ (Nat.mul_pos (Nat.two_pow_pos _) (by decide))]

theorem cut_mem_schedule (root H j k : Nat) (hj : j < H) (hk : k < 2 ^ (H - (j + 1))) :
    Job.cut (root + k * 2 ^ (j + 1)) j ∈ schedule root H := by
  induction H generalizing root k with
  | zero => omega
  | succ H ih =>
    simp only [schedule, List.mem_append, List.mem_cons]
    by_cases he : j = H
    · subst j
      have hk1 : k < 1 := by simpa using hk
      have hk0 : k = 0 := by omega
      subst k
      exact Or.inr (Or.inl (by simp))
    · have hlt : j < H := by omega
      let width := 2 ^ (j + 1)
      let blocks := 2 ^ (H - (j + 1))
      have hSplit : 2 ^ (H + 1 - (j + 1)) = 2 * blocks := by
        have hDiff : H + 1 - (j + 1) = (H - (j + 1)) + 1 := by omega
        rw [hDiff, pow_succ, Nat.mul_comm]
      rw [hSplit] at hk
      by_cases hLeft : k < blocks
      · exact Or.inl (ih root k hlt hLeft)
      · have hRight : k - blocks < blocks := by omega
        have hOne := ih (root + 2 ^ H) (k - blocks) hlt hRight
        have hWidth : blocks * width = 2 ^ H := by
          unfold blocks width
          rw [← pow_add, Nat.sub_add_cancel (Nat.succ_le_of_lt hlt)]
        have hAddr : root + 2 ^ H + (k - blocks) * width = root + k * width := by
          rw [← hWidth, Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_not_gt hLeft)]
        rw [hAddr] at hOne
        exact Or.inr (Or.inr hOne)

theorem prepared_cut_mem_schedule (i : CutIndex H) : Job.cut (base i) i.1.val ∈ schedule 0 H := by
  have h := cut_mem_schedule 0 H i.1.val i.2.val i.1.isLt i.2.isLt
  have hAddr : 0 + i.2.val * 2 ^ (i.1.val + 1) = base i := by
    rw [base, side, pow_succ]
    ring
  rwa [hAddr] at h

theorem cut_mem_coordinates {root H b j : Nat} (h : Job.cut b j ∈ schedule root H) :
    j < H ∧ ∃ k < 2 ^ (H - (j + 1)), b = root + k * 2 ^ (j + 1) := by
  induction H generalizing root with
  | zero => simp [schedule] at h
  | succ H ih =>
    simp only [schedule, List.mem_append, List.mem_cons] at h
    rcases h with hLeft | hRoot | hRight
    · obtain ⟨hj, k, hk, hEq⟩ := ih hLeft
      have hPow : 2 ^ (H - (j + 1)) ≤ (2 : Nat) ^ (H + 1 - (j + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
      exact ⟨hj.trans (Nat.lt_succ_self _), k, hk.trans_le hPow, hEq⟩
    · cases hRoot
      exact ⟨Nat.lt_succ_self _, 0, by simp, by simp⟩
    · obtain ⟨hj, k, hk, hEq⟩ := ih hRight
      let block := 2 ^ (H - (j + 1))
      have hDouble : 2 ^ (H + 1 - (j + 1)) = block * 2 := by
        rw [show H + 1 - (j + 1) = H - (j + 1) + 1 by omega, pow_succ]
      have hBig : (block + k) < 2 ^ (H + 1 - (j + 1)) := by rw [hDouble]; change k < block at hk; omega
      have hBlock : block * 2 ^ (j + 1) = 2 ^ H := by
        unfold block
        rw [← pow_add, Nat.sub_add_cancel (Nat.succ_le_of_lt hj)]
      refine ⟨hj.trans (Nat.lt_succ_self _), block + k, hBig, ?_⟩
      rw [hEq, Nat.add_mul, hBlock, Nat.add_assoc]

theorem scheduled_cut_index {H b j : Nat} (h : Job.cut b j ∈ schedule 0 H) :
    ∃ i : CutIndex H, b = base i ∧ j = i.1.val := by
  obtain ⟨hj, k, hk, hb⟩ := cut_mem_coordinates h
  refine ⟨⟨⟨j, hj⟩, ⟨k, hk⟩⟩, ?_, rfl⟩
  change b = 2 * k * 2 ^ j
  rw [hb, Nat.zero_add, pow_succ]
  ring

def Job.origin : Job → Nat
  | .leaf v => v
  | .cut b _ => b

theorem scheduled_origin {root H : Nat} {job : Job} (h : job ∈ schedule root H) :
    root ≤ job.origin ∧ job.origin < root + 2 ^ H := by
  induction H generalizing root with
  | zero =>
    have he : job = .leaf root := by simpa [schedule] using h
    subst job
    simp [Job.origin]
  | succ H ih =>
    have hP : 0 < (2 : Nat) ^ H := Nat.two_pow_pos _
    simp only [schedule, List.mem_append, List.mem_cons] at h
    rcases h with hLeft | rfl | hRight
    · have ⟨hLo, hHi⟩ := ih hLeft
      rw [pow_succ]
      omega
    · simp only [Job.origin, pow_succ]
      omega
    · have ⟨hLo, hHi⟩ := ih hRight
      rw [pow_succ]
      omega

theorem schedule_nodup (root H : Nat) : (schedule root H).Nodup := by
  induction H generalizing root with
  | zero => simp [schedule]
  | succ H ih =>
    change (schedule root (H + 1)).Pairwise (· ≠ ·)
    rw [schedule, List.pairwise_append]
    refine ⟨ih root, List.pairwise_cons.mpr ⟨?_, ih (root + 2 ^ H)⟩, ?_⟩
    · intro j hj he
      subst j
      have ⟨hLo, _⟩ := scheduled_origin hj
      change root + 2 ^ H ≤ root at hLo
      exact (Nat.not_lt_of_ge hLo) (Nat.lt_add_of_pos_right (Nat.two_pow_pos _))
    · intro a ha b hb he
      subst b
      rcases List.mem_cons.mp hb with rfl | hb
      · exact (lt_irrefl H) (cut_mem_coordinates ha).1
      · exact (scheduled_origin ha).2.not_ge (scheduled_origin hb).1

theorem scheduled_cut_end {root H b j : Nat} (hm : Job.cut b j ∈ schedule root H) :
    b + 2 ^ (j + 1) ≤ root + 2 ^ H := by
  obtain ⟨hj, k, hk, rfl⟩ := cut_mem_coordinates hm
  calc
    _ = root + (k + 1) * 2 ^ (j + 1) := by ring
    _ ≤ root + 2 ^ (H - (j + 1)) * 2 ^ (j + 1) := Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hk)) _
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel (Nat.succ_le_of_lt hj)]

def JobsInOrder : Job → Job → Prop
  | .cut b j, .leaf v => ¬ (b ≤ v ∧ v < b + 2 ^ j)
  | .leaf v, .cut b j => ¬ (b + 2 ^ j ≤ v ∧ v < b + 2 ^ (j + 1))
  | _, _ => True

theorem schedule_jobs_in_order (root H : Nat) : (schedule root H).Pairwise JobsInOrder := by
  induction H generalizing root with
  | zero => simp [schedule]
  | succ H ih =>
    rw [schedule, List.pairwise_append]
    refine ⟨ih root, List.pairwise_cons.mpr ⟨?_, ih (root + 2 ^ H)⟩, ?_⟩
    · intro j hj
      cases j with
      | cut => trivial
      | leaf v =>
        have h := (scheduled_origin hj).1
        change root + 2 ^ H ≤ v at h
        exact fun hv => Nat.not_lt_of_ge h hv.2
    · intro a ha b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · cases a with
        | cut => trivial
        | leaf v =>
          have h := (scheduled_origin ha).2
          change v < root + 2 ^ H at h
          exact fun hv => h.not_ge hv.1
      · cases a with
        | leaf v =>
          cases b with
          | leaf => trivial
          | cut b j =>
            have hA := (scheduled_origin ha).2
            have hB := (scheduled_origin hb).1
            change v < root + 2 ^ H at hA
            change root + 2 ^ H ≤ b at hB
            exact fun hv => hA.not_ge (hB.trans ((Nat.le_add_right _ _).trans hv.1))
        | cut a j =>
          cases b with
          | cut => trivial
          | leaf v =>
            have hA := scheduled_cut_end ha
            have hB := (scheduled_origin hb).1
            change root + 2 ^ H ≤ v at hB
            have hSide : 2 ^ j ≤ (2 : Nat) ^ (j + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
            exact fun hv => hv.2.not_ge (((Nat.add_le_add_left hSide a).trans hA).trans hB)

end ConvexLean.AreaTraversal
