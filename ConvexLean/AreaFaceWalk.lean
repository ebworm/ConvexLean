import ConvexLean.AreaBridgeFaceDegree

/-! Ascending paths through a tied face follow the unique larger neighbor
of each nonminimal vertex. The walk uses only its two incident face edges. -/

namespace ConvexLean.AreaEnvelope

open Cost (Counted)

def AscendingFaceEdge {n : Nat} (neighbors : Fin n → List (Fin n)) (a b : Fin n) : Prop :=
  b ∈ neighbors a ∧ a < b

def firstLargerFaceNeighbor {n : Nat} (v : Fin n) : List (Fin n) → Counted (Option (Fin n))
  | [] => ⟨none, 4⟩
  | w :: tail =>
    if v < w then ⟨some w, 8⟩
    else
      let rest := firstLargerFaceNeighbor v tail
      ⟨rest.out, rest.steps + 8⟩

theorem firstLargerFaceNeighbor_verified {n : Nat} (v : Fin n) (row : List (Fin n)) :
    let probe := firstLargerFaceNeighbor v row
    (match probe.out with
      | none => ∀ w ∈ row, ¬ v < w
      | some w => w ∈ row ∧ v < w) ∧
    probe.steps ≤ 8 * row.length + 4 := by
  induction row with
  | nil => simp [firstLargerFaceNeighbor]
  | cons w tail ih =>
    by_cases hw : v < w
    · simp [firstLargerFaceNeighbor, hw] <;> omega
    · obtain ⟨hOut, hTime⟩ := ih
      constructor
      · cases h : (firstLargerFaceNeighbor v tail).out with
        | none =>
          have hNone : ∀ u ∈ tail, ¬ v < u := by simpa only [h] using hOut
          simp only [firstLargerFaceNeighbor, ite_eq_right hw, h, List.forall_mem_cons]
          exact ⟨hw, hNone⟩
        | some u =>
          have hU : u ∈ tail ∧ v < u := by simpa only [h] using hOut
          simpa [firstLargerFaceNeighbor, hw, h] using And.intro (List.mem_cons_of_mem w hU.1) hU.2
      · simp only [firstLargerFaceNeighbor, ite_eq_right hw, List.length_cons, Nat.mul_succ]
        omega

def walkFaceAscending {n : Nat} (neighbors : Fin n → List (Fin n)) : Nat → Fin n → Counted (List (Fin n))
  | 0, _ => ⟨[], 4⟩
  | fuel + 1, v =>
    let probe := firstLargerFaceNeighbor v (neighbors v)
    match probe.out with
    | none => ⟨[v], probe.steps + 12⟩
    | some w =>
      let next := walkFaceAscending neighbors fuel w
      ⟨v :: next.out, probe.steps + next.steps + 12⟩

theorem ascendingFaceEdge_le {n : Nat} (neighbors : Fin n → List (Fin n)) {a b : Fin n}
    (h : Relation.ReflTransGen (AscendingFaceEdge neighbors) a b) : a ≤ b := by
  induction h with
  | refl => exact le_rfl
  | tail hPath hEdge ih => exact ih.trans hEdge.2.le

theorem walkFaceAscending_verified {n : Nat} (neighbors : Fin n → List (Fin n)) (face : Finset (Fin n))
    (hRows : ∀ a ∈ face, ∀ b ∈ neighbors a, b ∈ face) (hDegree : ∀ a ∈ face, (neighbors a).length ≤ 2)
    (minimum : Fin n) (hUnique : ∀ a ∈ face, minimum < a → ∀ b c,
      AscendingFaceEdge neighbors a b → AscendingFaceEdge neighbors a c → b = c)
    (fuel : Nat) (start : Fin n) (hStart : start ∈ face) (hAfterMin : minimum < start)
    (hFuel : n ≤ fuel + start.val) :
    let walk := walkFaceAscending neighbors fuel start
    walk.out.Pairwise (· < ·) ∧ (∀ v ∈ walk.out, v ∈ face) ∧
      (∀ v, v ∈ walk.out ↔ Relation.ReflTransGen (AscendingFaceEdge neighbors) start v) ∧
      walk.steps ≤ 32 * walk.out.length + 4 := by
  induction fuel generalizing start with
  | zero => exact (Nat.not_le_of_lt start.isLt (by simpa using hFuel)).elim
  | succ fuel ih =>
    let probe := firstLargerFaceNeighbor start (neighbors start)
    have hProbe := firstLargerFaceNeighbor_verified start (neighbors start)
    have hProbeTime : probe.steps ≤ 20 := by
      have h := hProbe.2
      have hd := hDegree start hStart
      change probe.steps ≤ _ at h
      omega
    cases hp : probe.out with
    | none =>
      have hNone : ∀ w ∈ neighbors start, ¬ start < w := by
        have h := hProbe.1
        change (match probe.out with | none => _ | some w => _) at h
        simpa only [hp] using h
      have hWalk : walkFaceAscending neighbors (fuel + 1) start = ⟨[start], probe.steps + 12⟩ := by
        simp only [walkFaceAscending, probe, hp]
      rw [hWalk]
      refine ⟨by simp, fun v hv => (List.mem_singleton.mp hv).symm ▸ hStart, ?_, by simp <;> omega⟩
      intro v
      constructor
      · intro hv
        have he := List.mem_singleton.mp hv
        exact he.symm ▸ Relation.ReflTransGen.refl
      · intro hv
        rcases hv.cases_head with he | ⟨next, hn, _⟩
        · exact List.mem_singleton.mpr he.symm
        · exact (hNone next hn.1 hn.2).elim
    | some next =>
      have hNext : AscendingFaceEdge neighbors start next := by
        have h := hProbe.1
        change (match probe.out with | none => _ | some w => _) at h
        change next ∈ neighbors start ∧ start < next
        simpa only [hp] using h
      have hNextFace := hRows start hStart next hNext.1
      have hNextLt : start.val < next.val := hNext.2
      have hFuel' : n ≤ fuel + next.val := by omega
      obtain ⟨hSorted, hMember, hReach, hTime⟩ := ih next hNextFace (hAfterMin.trans hNext.2) hFuel'
      let suffix := walkFaceAscending neighbors fuel next
      have hWalk : walkFaceAscending neighbors (fuel + 1) start =
          ⟨start :: suffix.out, probe.steps + suffix.steps + 12⟩ := by
        simp only [walkFaceAscending, probe, suffix, hp]
      rw [hWalk]
      refine ⟨List.pairwise_cons.mpr ⟨?_, hSorted⟩, ?_, ?_, ?_⟩
      · intro v hv
        exact hNext.2.trans_le (ascendingFaceEdge_le neighbors ((hReach v).mp hv))
      · intro v hv
        exact (List.mem_cons.mp hv).elim (fun he => he.symm ▸ hStart) (hMember v)
      · intro v
        constructor
        · intro hv
          rcases List.mem_cons.mp hv with he | hv
          · exact he.symm ▸ Relation.ReflTransGen.refl
          · exact ((hReach v).mp hv).head hNext
        · intro hv
          rcases hv.cases_head with he | ⟨w, hEdge, hRest⟩
          · exact List.mem_cons.mpr (Or.inl he.symm)
          · have he := hUnique start hStart hAfterMin w next hEdge hNext
            exact List.mem_cons.mpr (Or.inr ((hReach v).mpr (he ▸ hRest)))
      · change probe.steps + suffix.steps + 12 ≤ 32 * (start :: suffix.out).length + 4
        change suffix.steps ≤ 32 * suffix.out.length + 4 at hTime
        simp only [List.length_cons]
        omega

end ConvexLean.AreaEnvelope
