import ConvexLean.AreaBestArray
import ConvexLean.CutChoiceSweep

/-! Each input starts contributing at its first compatible output. A
binning pass and one prefix scan recover all local maxima. -/

noncomputable section

namespace ConvexLean.AreaBuckets

open Cost (Counted)

def prefixWinners {m : Nat} (q : Point) (bins : Vector (Option Write) m) :
    List (Fin m) → Option Write → Counted (List (Fin m × Option Write))
  | [], _ => ⟨[], 4⟩
  | i :: is, acc =>
    let next := betterWrite q acc (bins.get i)
    let later := prefixWinners q bins is next
    ⟨(i, next) :: later.out, later.steps + 24⟩

theorem prefixWinners_indices {m : Nat} (q : Point) (bins : Vector (Option Write) m)
    (indices : List (Fin m)) (acc : Option Write) : (prefixWinners q bins indices acc).out.map Prod.fst = indices := by
  induction indices generalizing acc with
  | nil => rfl
  | cons i is ih => simp only [prefixWinners, List.map_cons, ih]

theorem prefixWinners_steps {m : Nat} (q : Point) (bins : Vector (Option Write) m)
    (indices : List (Fin m)) (acc : Option Write) :
    (prefixWinners q bins indices acc).steps = 24 * indices.length + 4 := by
  induction indices generalizing acc with
  | nil => rfl
  | cons i is ih => simp only [prefixWinners, ih, List.length_cons, Nat.mul_succ]

theorem prefixWinners_correct {m : Nat} (q : Point) (bins : Vector (Option Write) m)
    (indices : List (Fin m)) (hSorted : indices.Pairwise (· < ·))
    (available : Fin m → Write → Prop) (hBins : ∀ i, Best q (available i) (bins.get i))
    (seed : Write → Prop) (acc : Option Write) (hAcc : Best q seed acc)
    (row : Fin m × Option Write) (hRow : row ∈ (prefixWinners q bins indices acc).out) :
    Best q (fun w => seed w ∨ ∃ i ∈ indices, i ≤ row.1 ∧ available i w) row.2 := by
  induction indices generalizing seed acc with
  | nil => simp [prefixWinners] at hRow
  | cons i is ih =>
    obtain ⟨hFirst, hTail⟩ := List.pairwise_cons.mp hSorted
    have hNext := best_union hAcc (hBins i)
    simp only [prefixWinners, List.mem_cons] at hRow
    rcases hRow with rfl | hRow
    · apply best_congr_of_iff _ hNext
      intro w
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr ⟨i, List.mem_cons_self, le_rfl, h⟩
      · rintro (h | ⟨j, hj, hLe, hw⟩)
        · exact Or.inl h
        · rcases List.mem_cons.mp hj with rfl | hj
          · exact Or.inr hw
          · exact ((hFirst j hj).not_ge hLe).elim
    · have hrMap := List.mem_map_of_mem (f := Prod.fst) hRow
      rw [prefixWinners_indices] at hrMap
      have hBefore : i ≤ row.1 := (hFirst row.1 hrMap).le
      have hBest := ih hTail _ _ hNext hRow
      apply best_congr_of_iff _ hBest
      intro w
      constructor
      · rintro ((h | h) | ⟨j, hj, hLe, hw⟩)
        · exact Or.inl h
        · exact Or.inr ⟨i, List.mem_cons_self, hBefore, h⟩
        · exact Or.inr ⟨j, List.mem_cons_of_mem _ hj, hLe, hw⟩
      · rintro (h | ⟨j, hj, hLe, hw⟩)
        · exact Or.inl (Or.inl h)
        · rcases List.mem_cons.mp hj with rfl | hj
          · exact Or.inl (Or.inr hw)
          · exact Or.inr ⟨j, hj, hLe, hw⟩

private def atOutput (i : Nat) : TaggedQuery := ⟨i, ⟨0, 0, 0, (0, 0)⟩⟩

private def toArrival (r : Nat × Option Write) : Answer := (atOutput r.1, r.2)

def leafWinners (m : Nat) (states : List (Nat × Option Write)) (seed : Option Write) :
    Counted (List (Fin m × Option Write)) :=
  let bins := mergeAnswers (states.map toArrival) (Vector.replicate m none)
  let output := prefixWinners (0, 0) bins.out (List.finRange m) seed
  ⟨output.out, bins.steps + output.steps + 8 * states.length + 8 * m + 8⟩

theorem leafWinners_indices (m : Nat) (states : List (Nat × Option Write)) (seed : Option Write) :
    (leafWinners m states seed).out.map Prod.fst = List.finRange m := prefixWinners_indices _ _ _ _

theorem leafWinners_steps (m : Nat) (states : List (Nat × Option Write)) (seed : Option Write) :
    (leafWinners m states seed).steps = 40 * states.length + 32 * m + 16 := by
  simp only [leafWinners, mergeAnswers_steps, prefixWinners_steps, List.length_map, List.length_finRange]
  omega

theorem leafWinners_correct (m : Nat) (states : List (Nat × Option Write)) (seed : Option Write)
    (row : Fin m × Option Write) (hRow : row ∈ (leafWinners m states seed).out) :
    Best (0, 0) (fun w => seed = some w ∨ ∃ i ≤ row.1.val, (i, some w) ∈ states) row.2 := by
  let bins := (mergeAnswers (states.map toArrival) (Vector.replicate m none)).out
  let eligible (i : Fin m) (w : Write) := (i.val, some w) ∈ states
  have hBins (i : Fin m) : Best (0, 0) (eligible i) (bins.get i) := by
    have hPoints : ∀ a ∈ states.map toArrival, a.1.id = i.val → a.1.query.point = (0, 0) := by
      intro a ha _
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp ha
      rfl
    have hi : (atOutput i).id < m := i.isLt
    have hNone : Best (atOutput i).query.point (fun _ => False) (Vector.replicate m none)[(atOutput i).id] := by simp [Best]
    have h := mergeAnswers_correct (atOutput i) hi (states.map toArrival) hPoints _ _ hNone
    apply best_congr_of_iff _ h
    intro w
    simp [recorded, eligible, toArrival, atOutput]
  have hSorted : (List.finRange m).Pairwise (· < ·) := List.pairwise_lt_finRange m
  have hSeed : Best (0, 0) (fun w => seed = some w) seed := by cases seed <;> simp [Best]
  have hBest := prefixWinners_correct (0, 0) bins (List.finRange m) hSorted eligible hBins _ _ hSeed row hRow
  apply best_congr_of_iff _ hBest
  intro w
  simp only [List.mem_finRange, true_and, eligible]
  constructor
  · rintro (h | ⟨i, hi, hw⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i.val, hi, hw⟩
  · rintro (h | ⟨i, hi, hw⟩)
    · exact Or.inl h
    · exact Or.inr ⟨⟨i, hi.trans_lt row.1.isLt⟩, hi, hw⟩

theorem leafWinners_compatible {I O : Type*} (inputs : List I) (outputs : List O)
    (start : I → Nat) (current : I → Option Write) (seed : Option Write) (compatible : I → O → Prop)
    (hCompat : ∀ i ∈ inputs, ∀ j (o : O), outputs[j]? = some o → (start i ≤ j ↔ compatible i o))
    (row : Fin outputs.length × Option Write) (o : O) (hO : outputs[row.1.val]? = some o)
    (hRow : row ∈ (leafWinners outputs.length (inputs.map fun i => (start i, current i)) seed).out) :
    Best (0, 0) (fun w => seed = some w ∨ ∃ i ∈ inputs, compatible i o ∧ current i = some w) row.2 := by
  have hBest := leafWinners_correct _ _ seed row hRow
  apply best_congr_of_iff _ hBest
  intro w
  constructor
  · rintro (h | ⟨j, hj, hw⟩)
    · exact Or.inl h
    · obtain ⟨i, hi, hPair⟩ := List.mem_map.mp hw
      have hEq₁ := congrArg Prod.fst hPair
      have hEq₂ := congrArg Prod.snd hPair
      change start i = j at hEq₁
      have hStart : start i ≤ row.1.val := by rwa [hEq₁]
      exact Or.inr ⟨i, hi, (hCompat i hi _ o hO).mp hStart, hEq₂⟩
  · rintro (h | ⟨i, hi, hc, hw⟩)
    · exact Or.inl h
    · exact Or.inr ⟨start i, (hCompat i hi _ o hO).mpr hc, List.mem_map.mpr ⟨i, hi, by simp [hw]⟩⟩

end ConvexLean.AreaBuckets
