import ConvexLean.AreaFaceOrder
import ConvexLean.AreaFaceTraversal

/-! Traverse a tied face, find its least coordinate, and recover its sorted
vertices with two paths. The stamp array remains reusable at the next event. -/

namespace ConvexLean.AreaEnvelope

open Cost (Counted)

private def minimumFace {n : Nat} : List (Fin n) → Counted (Option (Fin n))
  | [] => ⟨none, 4⟩
  | v :: tail =>
    let rest := minimumFace tail
    ⟨some (rest.out.elim v (min v)), rest.steps + 12⟩

private theorem minimumFace_verified {n : Nat} (xs : List (Fin n)) :
    let m := minimumFace xs
    (match m.out with
      | none => xs = []
      | some u => u ∈ xs ∧ ∀ v ∈ xs, u ≤ v) ∧ m.steps = 12 * xs.length + 4 := by
  induction xs with
  | nil => simp [minimumFace]
  | cons v tail ih =>
    obtain ⟨hOut, hTime⟩ := ih
    constructor
    · cases h : (minimumFace tail).out with
      | none =>
        have hTail : tail = [] := by simpa only [h] using hOut
        subst tail
        simp [minimumFace]
      | some u =>
        have hMin : u ∈ tail ∧ ∀ v ∈ tail, u ≤ v := by simpa only [h] using hOut
        simp only [minimumFace, h, Option.elim_some]
        refine ⟨?_, fun w hw => ?_⟩
        · rcases le_total v u with hVU | hUV
          · rw [min_eq_left hVU]
            exact List.mem_cons_self
          · rw [min_eq_right hUV]
            exact List.mem_cons_of_mem _ hMin.1
        · rcases List.mem_cons.mp hw with he | hw
          · rw [he]
            exact min_le_left _ _
          · exact (min_le_right _ _).trans (hMin.2 w hw)
    · simp only [minimumFace, hTime, List.length_cons, Nat.mul_succ]

structure OrderedTiedFace (n : Nat) where
  marks : Array Nat
  sites : List (Fin n)

def prepareOrderedTiedFace {n : Nat} (stamp : Nat) (eligible : Fin n → Bool)
    (neighbors : Fin n → List (Fin n)) (marks : Array Nat) (start : Fin n) : Counted (OrderedTiedFace n) :=
  let visit := collectTiedFace stamp eligible neighbors marks start
  let low := minimumFace visit.out.covered
  match low.out with
  | none => ⟨⟨visit.out.marks, []⟩, visit.steps + low.steps + 16⟩
  | some minimum =>
    let ordered := orderTiedFace neighbors minimum
    ⟨⟨visit.out.marks, ordered.out⟩, visit.steps + low.steps + ordered.steps + 16⟩

theorem prepareOrderedTiedFace_verified {n : Nat} (stamp : Nat) (eligible : Fin n → Bool)
    (neighbors : Fin n → List (Fin n)) (marks : Array Nat) (start : Fin n) (face : Finset (Fin n))
    (hSize : marks.size = n) (hFresh : ∀ v : Fin n, marks.getD v.val 0 < stamp)
    (hStart : eligible start = true) (hFace : ∀ v, eligible v = true ↔ v ∈ face)
    (hConnected : ∀ v, eligible v = true →
      Relation.ReflTransGen (fun a b => b ∈ neighbors a ∧ eligible b = true) start v)
    (hRows : ∀ a ∈ face, ∀ b ∈ neighbors a, b ∈ face) (hDegree : ∀ a ∈ face, (neighbors a).length ≤ 2)
    (hNodup : ∀ a ∈ face, (neighbors a).Nodup) (hSelf : ∀ a ∈ face, a ∉ neighbors a)
    (hReverse : ∀ a ∈ face, ∀ b ∈ neighbors a, a ∈ neighbors b)
    (hSmaller : ∀ minimum ∈ face, (∀ v ∈ face, minimum ≤ v) →
      ∀ v ∈ face, v ≠ minimum → ∃ p ∈ neighbors v, p < v) :
    let result := prepareOrderedTiedFace stamp eligible neighbors marks start
    result.out.sites.Pairwise (· < ·) ∧ result.out.sites.toFinset = face ∧
      result.steps ≤ 180 * face.card + 64 ∧
      result.out.marks.size = n ∧ ∀ v : Fin n, result.out.marks.getD v.val 0 < stamp + 1 := by
  let visit := collectTiedFace stamp eligible neighbors marks start
  let low := minimumFace visit.out.covered
  obtain ⟨hVisitNoDup, hVisit, hVisitTime, hMarksSize, hNext⟩ :=
    collectTiedFace_verified stamp eligible neighbors marks start hSize hFresh hStart hConnected
  have hCovered (v : Fin n) : v ∈ visit.out.covered ↔ v ∈ face := (hVisit v).trans (hFace v)
  have hSet : visit.out.covered.toFinset = face := by ext i; exact List.mem_toFinset.trans (hCovered i)
  have hLen : visit.out.covered.length = face.card := by
    rw [← List.toFinset_card_of_nodup hVisitNoDup, hSet]
  have hWork : faceRowWork neighbors visit.out.covered ≤ 2 * visit.out.covered.length := by
    let vs := visit.out.covered
    have hDegree' : ∀ v ∈ vs, (neighbors v).length ≤ 2 := fun v hv => hDegree v ((hCovered v).mp hv)
    change faceRowWork neighbors vs ≤ 2 * vs.length
    clear_value vs
    induction vs with
    | nil => simp [faceRowWork]
    | cons v rest ih =>
      have hV := hDegree' v List.mem_cons_self
      have hR := ih (fun w hw => hDegree' w (List.mem_cons_of_mem _ hw))
      simp only [faceRowWork, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ] at hR ⊢
      omega
  have hTime : visit.steps ≤ 72 * face.card + 16 := by
    change visit.steps ≤ 24 * faceRowWork neighbors visit.out.covered + 24 * visit.out.covered.length + 16 at hVisitTime
    omega
  obtain ⟨hLow, hLowTime⟩ := minimumFace_verified visit.out.covered
  change (match low.out with | none => _ | some minimum => _) at hLow
  have hLoTime : low.steps = 12 * face.card + 4 := by
    change low.steps = _ at hLowTime
    simpa only [hLen] using hLowTime
  cases hResult : low.out with
  | none =>
    rw [hResult] at hLow
    have h := (hVisit start).mpr hStart
    rw [hLow] at h
    exact (List.not_mem_nil h).elim
  | some minimum =>
    rw [hResult] at hLow
    have hMinMember := (hCovered minimum).mp hLow.1
    have hMin : ∀ v ∈ face, minimum ≤ v := fun v hv => hLow.2 v ((hCovered v).mpr hv)
    let order := orderTiedFace neighbors minimum
    obtain ⟨hOrder, hIds, hOrderTime⟩ := orderTiedFace_verified neighbors face hRows hDegree hNodup hReverse
      minimum hMinMember hMin (hSelf minimum hMinMember) (hSmaller minimum hMinMember hMin)
    have hFull : prepareOrderedTiedFace stamp eligible neighbors marks start =
      ⟨⟨visit.out.marks, order.out⟩, visit.steps + low.steps + order.steps + 16⟩ := by
      simp only [prepareOrderedTiedFace, visit, low, hResult, order]
    rw [hFull]
    refine ⟨hOrder, hIds, ?_, hMarksSize, hNext⟩
    change visit.steps + low.steps + order.steps + 16 ≤ _
    change order.steps ≤ 96 * face.card + 28 at hOrderTime
    omega

end ConvexLean.AreaEnvelope
