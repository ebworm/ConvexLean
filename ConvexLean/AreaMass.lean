import ConvexLean.AreaPreparedBudget

/-! Separate a prepared area's job charges into total live ports, total
stored nodes, and the height-weighted dyadic span. -/

namespace ConvexLean.AreaRecurrence

open AreaTraversal (Job schedule Span jobFee scheduledSlot)
open CutSchedule.SparseLiveAssembly (Prepared)
open AreaBuckets (SupportBatch)

variable {n H : Nat}

def jobPorts (prep : Prepared H) : Job → Nat
  | .leaf v => (prep.ports.rightPorts.getD v []).length + (prep.ports.leftPorts.getD v []).length
  | .cut _ _ => 0

def jobStore (prep : Prepared H) : Job → Nat
  | .leaf _ => 0
  | .cut b j => (((runCache prep).out.getD (scheduledSlot H b j) none).map (fun r => r.runtime.store.size)).getD 0

def portMass (prep : Prepared H) : Nat := ((schedule 0 H).map (jobPorts prep)).sum

def storeMass (prep : Prepared H) : Nat := ((schedule 0 H).map (jobStore prep)).sum

private theorem schedule_length_add_one (base h : Nat) : (schedule base h).length + 1 = 2 ^ (h + 1) := by
  induction h generalizing base with
  | zero => simp [schedule]
  | succ h ih =>
    simp only [schedule, List.length_append, List.length_cons]
    have hL := ih base
    have hR := ih (base + 2 ^ h)
    rw [pow_succ]
    omega

private theorem sum_four {T : Type*} (xs : List T) (f g h k : T → Nat) (a b c d : Nat)
    (hf : ∀ x ∈ xs, f x ≤ a * g x + b + c * h x + d * k x) :
    (xs.map f).sum ≤ a * (xs.map g).sum + b * xs.length + c * (xs.map h).sum + d * (xs.map k).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    calc
      _ = f x + (xs.map f).sum := rfl
      _ ≤ (a * g x + b + c * h x + d * k x) +
          (a * (xs.map g).sum + b * xs.length + c * (xs.map h).sum + d * (xs.map k).sum) :=
        Nat.add_le_add (hf x List.mem_cons_self) (ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)))
      _ = _ := by simp only [List.map_cons, List.sum_cons, List.length_cons]; ring

theorem areaJob_mass_withFactor (factor : Nat) (prep : Prepared H) (size : Option Nat) :
    ((schedule 0 H).map (jobFee (leafFee prep size) (cutFeeWithFactor factor prep size))).sum ≤
      88 * layerCount size * portMass prep + (52 * layerCount size + 10) * 2 ^ (H + 1) +
      (layerCount size * ((8 * factor + 2400) * 9 * (H + 3) ^ 3 + 16) + 26) * (H * 2 ^ H) +
      4 * layerCount size * storeMass prep := by
  let jobs := schedule 0 H
  let L := layerCount size
  let C := 8 * factor + 2400
  let K := (H + 3) ^ 3
  let P := 52 * L + 10
  let D := L * (C * 9 * K + 16) + 26
  have hJob (job : Job) (hMem : job ∈ jobs) :
      jobFee (leafFee prep size) (cutFeeWithFactor factor prep size) job ≤
        (88 * L) * jobPorts prep job + P + D * Span job + (4 * L) * jobStore prep job := by
    cases job with
    | leaf v =>
      let I := (prep.ports.rightPorts.getD v []).length
      let O := (prep.ports.leftPorts.getD v []).length
      have hCounts : 88 * I + 84 * O + 52 ≤ 88 * I + 88 * O + 52 := by omega
      change L * (88 * I + 84 * O + 52) + 10 ≤ (88 * L) * (I + O) + P + D * 0 + (4 * L) * 0
      calc
        _ ≤ L * (88 * I + 88 * O + 52) + 10 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hCounts) _
        _ = _ := by unfold P; ring
    | cut b j =>
      let S := jobStore prep (.cut b j)
      have hj := (AreaTraversal.cut_mem_coordinates hMem).1
      have hK : (j + 4) ^ 3 ≤ K := Nat.pow_le_pow_left (by omega : j + 4 ≤ H + 3) 3
      have hSide : 2 ^ (j + 3) + 1 ≤ 9 * (2 : Nat) ^ j := by
        rw [pow_add]
        have hPos := Nat.two_pow_pos j
        omega
      have hCutWork := Nat.mul_le_mul_left C (Nat.mul_le_mul hSide hK)
      have hPos := Nat.two_pow_pos j
      change L * (C * ((2 ^ (j + 3) + 1) * (j + 4) ^ 3) + 4 * S + 16) + 14 + 12 ≤
        88 * L * 0 + P + D * 2 ^ j + 4 * L * S
      calc
        _ ≤ L * (C * ((9 * 2 ^ j) * K) + 4 * S + 16) + 14 + 12 :=
          Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _
            (Nat.add_le_add_right (Nat.add_le_add_right hCutWork _) _)) _) _
        _ = L * (C * 9 * K * 2 ^ j + 4 * S) + (16 * L + 26) := by ring
        _ ≤ L * (C * 9 * K * 2 ^ j + 4 * S) + (16 * L + 26) * 2 ^ j :=
          Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hPos) _
        _ = D * 2 ^ j + 4 * L * S := by unfold D; ring
        _ ≤ _ := by simpa only [Nat.mul_zero, Nat.zero_add, Nat.add_assoc] using
          Nat.add_le_add_right (Nat.le_add_left (D * 2 ^ j) P) (4 * L * S)
  have hSum := sum_four jobs (jobFee (leafFee prep size) (cutFeeWithFactor factor prep size)) (jobPorts prep) Span (jobStore prep)
    (88 * L) P D (4 * L) hJob
  have hJobs : jobs.length ≤ 2 ^ (H + 1) := (Nat.le_succ _).trans_eq (schedule_length_add_one 0 H)
  have hSpan : (jobs.map Span).sum ≤ H * 2 ^ H := by
    have h := AreaTraversal.span_sum 0 H
    change 2 * (jobs.map Span).sum = _ at h
    omega
  exact hSum.trans (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul_left P hJobs) _) (Nat.mul_le_mul_left D hSpan)) _)

theorem areaJob_mass (B : SupportBatch) (prep : Prepared H) (size : Option Nat) :
    ((schedule 0 H).map (jobFee (leafFee prep size) (cutFee B prep size))).sum ≤
      88 * layerCount size * portMass prep + (52 * layerCount size + 10) * 2 ^ (H + 1) +
      (layerCount size * ((8 * B.factor + 2400) * 9 * (H + 3) ^ 3 + 16) + 26) * (H * 2 ^ H) +
      4 * layerCount size * storeMass prep :=
  areaJob_mass_withFactor B.factor prep size

theorem solvePreparedAnchor_mass (B : SupportBatch) (prep : Prepared H) (vertex : RankMap n)
    (vectors : Fin n → Point) (size : Option Nat) (hCover : CoversAreaCuts prep) :
    (solvePreparedAnchor B prep vertex vectors size).steps ≤
      (terrainPlan B prep vertex vectors size).steps +
        (88 * layerCount size * portMass prep + (52 * layerCount size + 10) * 2 ^ (H + 1) +
          (layerCount size * ((8 * B.factor + 2400) * 9 * (H + 3) ^ 3 + 16) + 26) * (H * 2 ^ H) +
          4 * layerCount size * storeMass prep) + finishFee prep + 8 :=
  (solvePreparedAnchor_jobSteps B prep vertex vectors size hCover).trans
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left (areaJob_mass B prep size) _) _) _)

end ConvexLean.AreaRecurrence
