import ConvexLean.AreaSweepColumn
import ConvexLean.AreaSweepEvents

/-! Turn sorted endpoint groups into complete start and stop columns. -/
namespace ConvexLean.AreaEnvelope

open Cost (Counted)
open scoped Classical

noncomputable section

variable {n : ℕ}

private def columnOf (row : List (BandEndpoint n)) : BandColumn n :=
  ⟨(row.head?.map BandEndpoint.x).getD 0, endingBands row, startingBands row⟩

def prepareBandColumns (bands : Fin n → SweepBand) : Counted (List (BandColumn n)) :=
  let grouped := prepareBandEvents bands
  ⟨grouped.out.map columnOf, grouped.steps + 16 * grouped.out.flatten.length + 12 * grouped.out.length + 4⟩

private theorem bandEndpoints_nodup (bands : Fin n → SweepBand) : (bandEndpoints bands).Nodup := by
  rw [bandEndpoints, List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro i _
    simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true]
    refine ⟨?_, by simp⟩
    intro he
    cases congrArg BandEndpoint.starts he
  · apply (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange n)).imp
    intro i j hne e he hf
    have hi : e.band = i := by
      rcases List.mem_cons.mp he with rfl | h
      · rfl
      · rw [List.mem_singleton.mp h]
    have hj : e.band = j := by
      rcases List.mem_cons.mp hf with rfl | h
      · rfl
      · rw [List.mem_singleton.mp h]
    exact hne (hi.symm.trans hj)

private theorem columnOf_x_of_mem {rows : List (List (BandEndpoint n))}
    (grouped : Directions.Grouped BandEndpoint.x rows) {row : List (BandEndpoint n)} (hr : row ∈ rows)
    {e : BandEndpoint n} (he : e ∈ row) : (columnOf row).x = e.x := by
  cases row with
  | nil => simp at he
  | cons head tail => exact grouped.homogeneous _ hr head List.mem_cons_self e he

private theorem sortedColumnRows {rows : List (List (BandEndpoint n))} (grouped : Directions.Grouped BandEndpoint.x rows) :
    rows.Pairwise fun a b => (columnOf a).x < (columnOf b).x := by
  apply List.Pairwise.imp_of_mem _ grouped.ordered
  intro a b ha hb hOrder
  cases a with
  | nil => exact (grouped.nonempty ha).elim
  | cons u us =>
    cases b with
    | nil => exact (grouped.nonempty hb).elim
    | cons v vs => exact hOrder u List.mem_cons_self v List.mem_cons_self

private theorem columnOf_inj {rows : List (List (BandEndpoint n))} (grouped : Directions.Grouped BandEndpoint.x rows)
    {a b : List (BandEndpoint n)} (ha : a ∈ rows) (hb : b ∈ rows) (he : (columnOf a).x = (columnOf b).x) : a = b := by
  obtain ⟨i, hi, hAtA⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, hAtB⟩ := List.mem_iff_getElem.mp hb
  have hByRank := List.pairwise_iff_getElem.mp (sortedColumnRows grouped)
  rcases lt_trichotomy i j with h | rfl | h
  · have hLt := hByRank i j hi hj h
    rw [hAtA, hAtB, he] at hLt
    exact (lt_irrefl _ hLt).elim
  · exact hAtA.symm.trans hAtB
  · have hLt := hByRank j i hj hi h
    rw [hAtA, hAtB, he] at hLt
    exact (lt_irrefl _ hLt).elim

private theorem columnOf_members {bands : Fin n → SweepBand} {rows : List (List (BandEndpoint n))}
    (hEvents : rows.flatten.Perm (bandEndpoints bands)) (grouped : Directions.Grouped BandEndpoint.x rows)
    {row : List (BandEndpoint n)} (hr : row ∈ rows) (starts : Bool) (i : Fin n) :
    i ∈ (row.filter fun e => e.starts == starts).map BandEndpoint.band ↔
      (if starts then (bands i).left else (bands i).right) = (columnOf row).x := by
  constructor
  · intro hi
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hi
    obtain ⟨hRow, hStart⟩ := List.mem_filter.mp he
    have hFrom := (bandEndpoints_mem bands e).mp (hEvents.mem_iff.mp (List.mem_flatten.mpr ⟨row, hr, hRow⟩))
    have hFlag : e.starts = starts := by simpa [beq_iff_eq] using hStart
    rw [hFlag] at hFrom
    exact hFrom.symm.trans (columnOf_x_of_mem grouped hr hRow).symm
  · intro hi
    let e : BandEndpoint n := ⟨i, (if starts then (bands i).left else (bands i).right), starts⟩
    have hFrom : e ∈ bandEndpoints bands := (bandEndpoints_mem bands e).mpr rfl
    obtain ⟨other, ho, he⟩ := List.mem_flatten.mp (hEvents.mem_iff.mpr hFrom)
    have hX := columnOf_x_of_mem grouped ho he
    have hEq : other = row := columnOf_inj grouped ho hr (hX.trans hi)
    exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨hEq ▸ he, by simp [e]⟩, rfl⟩

private theorem columnOf_nodup {bands : Fin n → SweepBand} {rows : List (List (BandEndpoint n))}
    (hEvents : rows.flatten.Perm (bandEndpoints bands)) {row : List (BandEndpoint n)} (hr : row ∈ rows) (starts : Bool) :
    ((row.filter fun e => e.starts == starts).map BandEndpoint.band).Nodup := by
  have hNo := hEvents.nodup_iff.mpr (bandEndpoints_nodup bands)
  have hSub := List.sublist_flatten_of_mem hr
  have hFilter := (hNo.sublist hSub).filter (fun e => e.starts == starts)
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp hFilter)
  intro u v hu hv hDifferent hId
  obtain ⟨huRow, huFlag⟩ := List.mem_filter.mp hu
  obtain ⟨hvRow, hvFlag⟩ := List.mem_filter.mp hv
  have huStart : u.starts = starts := by simpa [beq_iff_eq] using huFlag
  have hvStart : v.starts = starts := by simpa [beq_iff_eq] using hvFlag
  have hFlag : u.starts = v.starts := huStart.trans hvStart.symm
  have hU := (bandEndpoints_mem bands u).mp (hEvents.mem_iff.mp (List.mem_flatten.mpr ⟨row, hr, huRow⟩))
  have hV := (bandEndpoints_mem bands v).mp (hEvents.mem_iff.mp (List.mem_flatten.mpr ⟨row, hr, hvRow⟩))
  have hX : u.x = v.x := by rw [hU, hV, hId, hFlag]
  apply hDifferent
  cases u; cases v
  cases hId; cases hX; cases hFlag
  rfl

theorem prepareBandColumns_verified (bands : Fin n → SweepBand) :
    let r := prepareBandColumns bands
    r.out.Pairwise (fun a b => a.x < b.x) ∧
    (∀ row ∈ r.out, row.starts.Nodup ∧ row.ends.Nodup ∧
      ∀ v, (v ∈ row.starts ↔ (bands v).left = row.x) ∧ (v ∈ row.ends ↔ (bands v).right = row.x)) ∧
    (∀ v, (∃ row ∈ r.out, row.x = (bands v).left) ∧ (∃ row ∈ r.out, row.x = (bands v).right)) := by
  let rows := (prepareBandEvents bands).out
  obtain ⟨hEvents, hGrouped, _⟩ := prepareBandEvents_verified bands
  refine ⟨List.pairwise_map.mpr (sortedColumnRows hGrouped), ?_, ?_⟩
  · intro column hColumn
    obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hColumn
    refine ⟨?_, ?_, fun i => ⟨?_, ?_⟩⟩
    · simpa [columnOf, startingBands] using columnOf_nodup hEvents hr true
    · simpa [columnOf, endingBands] using columnOf_nodup hEvents hr false
    · simpa [columnOf, startingBands] using columnOf_members hEvents hGrouped hr true i
    · simpa [columnOf, endingBands] using columnOf_members hEvents hGrouped hr false i
  · intro i
    change (∃ row ∈ rows.map columnOf, row.x = (bands i).left) ∧ (∃ row ∈ rows.map columnOf, row.x = (bands i).right)
    have hEndpoint (starts : Bool) : ∃ row ∈ rows.map columnOf,
        row.x = (if starts then (bands i).left else (bands i).right) := by
      let e : BandEndpoint n := ⟨i, (if starts then (bands i).left else (bands i).right), starts⟩
      have he : e ∈ bandEndpoints bands := (bandEndpoints_mem bands e).mpr rfl
      obtain ⟨row, hr, hMem⟩ := List.mem_flatten.mp (hEvents.mem_iff.mpr he)
      exact ⟨columnOf row, List.mem_map_of_mem hr, columnOf_x_of_mem hGrouped hr hMem⟩
    exact ⟨by simpa using hEndpoint true, by simpa using hEndpoint false⟩

theorem prepareBandColumns_steps (bands : Fin n → SweepBand) :
    let r := prepareBandColumns bands
    r.out.length ≤ 2 * n ∧ ((r.out.map fun row => row.ends.length + row.starts.length).sum = 2 * n) ∧
    r.steps ≤ 104 * ((2 * n).log2 + 2) * max 1 (2 * n) + 104 * n + 12 := by
  let grouped := prepareBandEvents bands
  obtain ⟨hEvents, hGrouped, hCost⟩ := prepareBandEvents_verified bands
  have hSize : grouped.out.flatten.length = 2 * n := hEvents.length_eq.trans (bandEndpoints_length bands)
  have hCount (rows : List (List (BandEndpoint n))) (hNoNil : [] ∉ rows) : rows.length ≤ rows.flatten.length := by
    induction rows with
    | nil => simp
    | cons head tail ih =>
      have hP : 0 < head.length := List.length_pos_iff.mpr (fun he => hNoNil (he ▸ List.mem_cons_self))
      have hT := ih (fun he => hNoNil (List.mem_cons_of_mem _ he))
      simp only [List.length_cons, List.flatten_cons, List.length_append]
      omega
  have hRows := (hCount grouped.out hGrouped.nonempty).trans_eq hSize
  refine ⟨by simpa only [prepareBandColumns, List.length_map] using hRows, ?_, ?_⟩
  · change ((grouped.out.map columnOf).map (fun row => row.ends.length + row.starts.length)).sum = _
    rw [List.map_map]
    change (grouped.out.map (fun row => (endingBands row).length + (startingBands row).length)).sum = _
    simp only [bandEvent_partition, ← List.length_flatten, hSize]
  · change grouped.steps + 16 * grouped.out.flatten.length + 12 * grouped.out.length + 4 ≤ _
    change grouped.steps ≤ _ at hCost
    rw [hSize]
    omega

end
end ConvexLean.AreaEnvelope
