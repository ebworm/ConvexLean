import ConvexLean.AreaSweepBand
import ConvexLean.Directions

/-! Sort all vertical band endpoints, then group the starts and stops at equal abscissae. -/
namespace ConvexLean.AreaEnvelope

open Cost (Counted)
open scoped Classical

noncomputable section

variable {n : ℕ}

structure BandEndpoint (n : ℕ) where
  band : Fin n
  x : ℝ
  starts : Bool

def bandEndpoints (bands : Fin n → SweepBand) : List (BandEndpoint n) :=
  (List.finRange n).flatMap fun i => [⟨i, (bands i).left, true⟩, ⟨i, (bands i).right, false⟩]

theorem bandEndpoints_length (bands : Fin n → SweepBand) : (bandEndpoints bands).length = 2 * n := by
  simp [bandEndpoints, List.length_flatMap, List.map_const', List.sum_replicate_nat, Nat.mul_comm]

theorem bandEndpoints_mem (bands : Fin n → SweepBand) (e : BandEndpoint n) :
    e ∈ bandEndpoints bands ↔ e.x = (if e.starts then (bands e.band).left else (bands e.band).right) := by
  constructor
  · intro he
    obtain ⟨i, _, hFrom⟩ := List.mem_flatMap.mp he
    rcases List.mem_cons.mp hFrom with he | he
    · subst e
      rfl
    · obtain rfl := List.mem_singleton.mp he
      rfl
  · intro he
    apply List.mem_flatMap.mpr
    refine ⟨e.band, List.mem_finRange _, ?_⟩
    cases e with
    | mk band x start => cases start <;> simp_all

private def endpointLE (a b : BandEndpoint n) : Bool := decide (a.x ≤ b.x)

def prepareBandEvents (bands : Fin n → SweepBand) : Counted (List (List (BandEndpoint n))) :=
  let events := bandEndpoints bands
  let sorted := Cost.sort endpointLE 8 events
  ⟨Directions.groupByKey BandEndpoint.x sorted.out, sorted.steps + 24 * events.length + 8⟩

theorem prepareBandEvents_verified (bands : Fin n → SweepBand) :
    let r := prepareBandEvents bands
    r.out.flatten.Perm (bandEndpoints bands) ∧ Directions.Grouped BandEndpoint.x r.out ∧
    r.steps ≤ 104 * ((2 * n).log2 + 2) * max 1 (2 * n) + 48 * n + 8 := by
  let events := bandEndpoints bands
  let sorted := Cost.sort endpointLE 8 events
  have hOrder : sorted.out.Pairwise fun a b => a.x ≤ b.x := by
    apply (Cost.sort_pairwise endpointLE 8 events ?_ ?_).imp
    · exact fun h => of_decide_eq_true h
    · exact fun _ _ _ h₁ h₂ => decide_eq_true (le_trans (of_decide_eq_true h₁) (of_decide_eq_true h₂))
    · intro a b
      rcases le_total a.x b.x with h | h <;> simp [endpointLE, h]
  refine ⟨?_, Directions.groupByKey_grouped _ _ hOrder, ?_⟩
  · change (Directions.groupByKey BandEndpoint.x sorted.out).flatten.Perm events
    rw [Directions.flatten_groupByKey]
    exact Cost.sort_perm endpointLE 8 events
  · have hSize : events.length = 2 * n := bandEndpoints_length bands
    have hSort := Cost.sort_steps_log endpointLE 8 events
    change sorted.steps ≤ _ at hSort
    change sorted.steps + 24 * events.length + 8 ≤ _
    rw [hSize] at hSort ⊢
    change sorted.steps ≤ 104 * ((2 * n).log2 + 2) * max 1 (2 * n) at hSort
    omega

def endingBands (row : List (BandEndpoint n)) : List (Fin n) :=
  (row.filter (fun e => !e.starts)).map BandEndpoint.band

def startingBands (row : List (BandEndpoint n)) : List (Fin n) :=
  (row.filter BandEndpoint.starts).map BandEndpoint.band

theorem bandEvent_partition (row : List (BandEndpoint n)) :
    (endingBands row).length + (startingBands row).length = row.length := by
  induction row with
  | nil => rfl
  | cons event rest ih =>
    cases he : event.starts <;>
      simp [endingBands, startingBands, List.filter_cons, he] at ih ⊢ <;> omega

end
end ConvexLean.AreaEnvelope
