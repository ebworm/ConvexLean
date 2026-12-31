import ConvexLean.AreaSweepHull

/-! Bound the total vertical-band work by the stored upper incidence mass. -/
namespace ConvexLean.AreaBuckets

open AreaEnvelope

def upperSweepDegreeSum (rows : List UpperWriteRow) : ℕ := (rows.map fun row => row.neighbors.length).sum

private theorem degree_le_sum (rows : List UpperWriteRow) (row : UpperWriteRow) (hm : row ∈ rows) :
    row.neighbors.length ≤ upperSweepDegreeSum rows := by
  induction rows with
  | nil => simp at hm
  | cons head tail ih =>
    change _ ≤ head.neighbors.length + upperSweepDegreeSum tail
    rcases List.mem_cons.mp hm with rfl | h
    · omega
    · exact (ih h).trans (Nat.le_add_left _ _)

private theorem upper_log2_mono {a b : ℕ} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases he : a = 0
  · simp [he]
  · exact (Nat.le_log2 ((Nat.pos_of_ne_zero he).trans_le h).ne').mpr ((Nat.log2_self_le he).trans h)

private theorem prepareUpperSweepBands_charge (r : ℝ) (rows : List UpperWriteRow) (cap : ℕ)
    (hMax : ∀ row ∈ rows, row.neighbors.length ≤ cap) :
    let D := (cap + 2).log2 + 5
    let result := prepareUpperSweepBands r rows
    result.out.length ≤ 2 * upperSweepDegreeSum rows + 10 * rows.length ∧
      result.steps ≤ 1500 * ((upperSweepDegreeSum rows + 7 * rows.length) * D) +
        220 * upperSweepDegreeSum rows + 980 * rows.length + 4 := by
  let D := (cap + 2).log2 + 5
  induction rows with
  | nil => simp [prepareUpperSweepBands, upperSweepDegreeSum]
  | cons row rest ih =>
    let k := row.neighbors.length
    let here := prepareUpperSweepCell r row.site.lift row.neighbors
    let later := prepareUpperSweepBands r rest
    obtain ⟨hHereN, hHere⟩ := prepareUpperSweepCell_budget r row.site.lift row.neighbors
    obtain ⟨hRestN, hRest⟩ := ih (fun v hv => hMax v (List.mem_cons_of_mem _ hv))
    have hLog : (k + 2).log2 + 5 ≤ D := Nat.add_le_add_right (upper_log2_mono
      (Nat.add_le_add_right (hMax row List.mem_cons_self) 2)) 5
    have hHereN' : here.out.length ≤ 2 * k + 10 := hHereN
    have hRestN' : later.out.length ≤ 2 * upperSweepDegreeSum rest + 10 * rest.length := hRestN
    have hHere' : here.steps ≤ 1500 * ((k + 7) * D) + 204 * k + 892 := hHere.trans
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hLog)) _) _)
    change later.steps ≤ 1500 * ((upperSweepDegreeSum rest + 7 * rest.length) * D) +
      220 * upperSweepDegreeSum rest + 980 * rest.length + 4 at hRest
    have hDegEq : upperSweepDegreeSum (row :: rest) = k + upperSweepDegreeSum rest := rfl
    refine ⟨?_, ?_⟩
    · change ((here.out.map _) ++ later.out).length ≤ _
      rw [List.length_append, List.length_map, hDegEq, List.length_cons]
      omega
    · change here.steps + later.steps + 8 * here.out.length + 8 ≤
        1500 * ((upperSweepDegreeSum (row :: rest) + 7 * (row :: rest).length) * D) +
          220 * upperSweepDegreeSum (row :: rest) + 980 * (row :: rest).length + 4
      rw [hDegEq, List.length_cons]
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc] at hHere' hRest ⊢
      omega

theorem prepareUpperSweepBands_budget (r : ℝ) (rows : List UpperWriteRow) (a : ℕ)
    (hVertices : rows.length ≤ a) (hDegree : upperSweepDegreeSum rows ≤ 12 * a) :
    let work := prepareUpperSweepBands r rows
    work.out.length ≤ 34 * a ∧ work.steps ≤ (28500 * ((12 * a + 2).log2 + 5) + 3620) * a + 4 := by
  let D := (12 * a + 2).log2 + 5
  have hMax (row : UpperWriteRow) (hm : row ∈ rows) : row.neighbors.length ≤ 12 * a :=
    (degree_le_sum rows row hm).trans hDegree
  obtain ⟨hCount, hSteps⟩ := prepareUpperSweepBands_charge r rows (12 * a) hMax
  change (prepareUpperSweepBands r rows).steps ≤ 1500 * ((upperSweepDegreeSum rows + 7 * rows.length) * D) +
    220 * upperSweepDegreeSum rows + 980 * rows.length + 4 at hSteps
  refine ⟨by omega, ?_⟩
  have hMass : upperSweepDegreeSum rows + 7 * rows.length ≤ 19 * a := by omega
  have hHead := Nat.mul_le_mul_left 1500 (Nat.mul_le_mul_right D hMass)
  rw [show 1500 * (19 * a * D) = 28500 * D * a by ring] at hHead
  change (prepareUpperSweepBands r rows).steps ≤ (28500 * D + 3620) * a + 4
  rw [Nat.add_mul]
  omega

end ConvexLean.AreaBuckets
