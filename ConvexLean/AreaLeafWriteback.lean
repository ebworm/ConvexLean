import ConvexLean.AreaLeafOptimize
import ConvexLean.AreaPhysicalPort

/-! Live output ports are updated once by their own leaf. The stored
value is the optimum compatible prefix for that port. -/

noncomputable section

namespace ConvexLean.AreaRecurrence

open AreaBuckets (Write)
open CutSchedule.SparseCutRuns (AtVertex Port)
open CutSchedule.SparseLiveAssembly (Prepared)
open CutSchedule.SparsePortOffsets (address)
open DyadicCuts (CutFamily)

variable {n H : Nat}

private theorem equal_rows {α β : Type*} {rows : List (α × β)}
    (hNodup : (rows.map Prod.fst).Nodup) {a b : α × β} (ha : a ∈ rows) (hb : b ∈ rows) (he : a.1 = b.1) : a = b := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hb
  have hSize : i < (rows.map Prod.fst).length := by
    simpa only [List.length_map] using (List.getElem?_eq_some_iff.mp hi).1
  have hIndex : i = j := hNodup.eq_of_getElem?_eq hSize (by
    simp only [List.getElem?_map, hi, hj, Option.map_some, he])
  subst j
  exact Option.some.inj (hi.symm.trans hj)

theorem leafUpdates_origin (prep : Prepared H) (scores : Scores n) (rank : Nat) (vertex : Fin n) (start : Bool)
    (row : Port H × Option (Prefix (Fin n))) (hRow : row ∈ leafUpdates prep scores rank vertex start) :
    ∃ chosen ∈ (leafChoices prep scores rank start).out,
      ∃ p, (prep.ports.leftPorts.getD rank [])[chosen.1.val]? = some p ∧
        row = (p.port, chosen.2.bind (decodeLocal scores vertex)) := by
  obtain ⟨chosen, hChosen, hUpdate⟩ := List.mem_filterMap.mp hRow
  obtain ⟨p, hP, he⟩ := Option.map_eq_some_iff.mp hUpdate
  exact ⟨chosen, hChosen, p, hP, he.symm⟩

theorem applyLeaf_get_output (prep : Prepared H) (scores : Scores n) (rank : Nat) (vertex : Fin n) (start : Bool)
    (hAddress : ∀ (p q : Port H) a, address prep.offsets p = some a → address prep.offsets q = some a → p = q)
    (hNodup : (prep.ports.leftPorts.getD rank []).Nodup)
    (hUnique : ∀ p ∈ prep.ports.leftPorts.getD rank [], ∀ q ∈ prep.ports.leftPorts.getD rank [], p.port = q.port → p = q)
    (row : Fin (prep.ports.leftPorts.getD rank []).length × Option Write) (hRow : row ∈ (leafChoices prep scores rank start).out)
    {p : AtVertex H} {a : Nat} (hP : (prep.ports.leftPorts.getD rank [])[row.1.val]? = some p)
    (hp : address prep.offsets p.port = some a) (hSize : a < scores.size) :
    getPort prep (applyLeaf prep scores rank vertex start).out p.port = row.2.bind (decodeLocal scores vertex) := by
  let winner := row.2.bind (decodeLocal scores vertex)
  have hMem : (p.port, winner) ∈ leafUpdates prep scores rank vertex start :=
    List.mem_filterMap.mpr ⟨row, hRow, by simp only [hP, Option.map_some, winner]⟩
  have hRows : ((leafChoices prep scores rank start).out.map Prod.fst).Nodup := by
    rw [leafChoices_indices]
    exact List.nodup_finRange _
  have hLast : lastPortUpdate p.port (leafUpdates prep scores rank vertex start) = some winner := by
    apply lastPortUpdate_unique _ _ _ hMem
    intro update hu hPort
    obtain ⟨chosen, hChosen, q, hQ, rfl⟩ := leafUpdates_origin prep scores rank vertex start update hu
    have he : q = p := hUnique q (List.mem_of_getElem? hQ) p (List.mem_of_getElem? hP) hPort
    subst q
    have hIndex : chosen.1.val = row.1.val := hNodup.eq_of_getElem?_eq chosen.1.isLt (hQ.trans hP.symm)
    obtain rfl := equal_rows hRows hChosen hRow (Fin.ext hIndex)
    rfl
  simp only [applyLeaf_out, foldPortUpdates_get prep p.port scores _ hAddress hp hSize, hLast, Option.getD_some, winner]

theorem applyLeaf_get_unchanged (prep : Prepared H) (scores : Scores n) (rank : Nat) (vertex : Fin n) (start : Bool)
    (hAddress : ∀ (p q : Port H) a, address prep.offsets p = some a → address prep.offsets q = some a → p = q)
    (p : Port H) {a : Nat} (hp : address prep.offsets p = some a) (hSize : a < scores.size)
    (hAbsent : ∀ o ∈ prep.ports.leftPorts.getD rank [], o.port ≠ p) :
    getPort prep (applyLeaf prep scores rank vertex start).out p = getPort prep scores p := by
  have hLast : lastPortUpdate p (leafUpdates prep scores rank vertex start) = none := by
    apply lastPortUpdate_none
    intro row hRow
    obtain ⟨chosen, _, o, hO, rfl⟩ := leafUpdates_origin prep scores rank vertex start row hRow
    exact hAbsent o (List.mem_of_getElem? hO)
  simp only [applyLeaf_out, foldPortUpdates_get prep p scores _ hAddress hp hSize, hLast, Option.getD_none]

theorem applyLeaf_prepared_optimal {k : Nat} {G : OrderedGraph (Fin k)} (F : CutFamily G H)
    (hPad : k ≤ 2 ^ H) (hX : G.Capped) (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (fallback : Fin k) (test : Fin k → Fin k → Bool) (hTest : ∀ a b, test a b = true ↔ G.edge a b)
    (v : Fin k) (vertex : Fin n) (vectors : Fin n → Point) (scores : Scores n) (start : Bool)
    (incoming : AtVertex H → List (Fin n) → Prop) (out : AtVertex H) :
    let prep := (CutSchedule.SparseLiveAssembly.prepare F hG fallback test).out
    let mates := (CutSchedule.SparseLivePorts.makeAll F.arrays hG).out
    let compatible := fun p => p ∈ prep.ports.rightPorts.getD v.val [] ∧
      G.edge (CutSchedule.SparseLiveAssembly.inputRank fallback mates p)
        (CutSchedule.SparseLiveAssembly.outputRank fallback mates out)
    out ∈ prep.ports.leftPorts.getD v.val [] →
    (∀ a, compatible a → Best vectors vertex (incoming a) (getPort prep scores a.port)) →
    ∀ a, address prep.offsets out.port = some a → a < scores.size →
    Best vectors vertex (fun vs => (start = true ∧ vs = [vertex]) ∨ ∃ p, compatible p ∧ incoming p vs)
      (getPort prep (applyLeaf prep scores v.val vertex start).out out.port) := by
  intro prep mates compatible hOut hStates a hAddr hSize
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hOut
  let index : Fin (prep.ports.leftPorts.getD v.val []).length := ⟨i, (List.getElem?_eq_some_iff.mp hi).1⟩
  have hIndex : index ∈ (leafChoices prep scores v.val start).out.map Prod.fst := by
    rw [leafChoices_indices]
    exact List.mem_finRange _
  obtain ⟨row, hRow, he⟩ := List.mem_map.mp hIndex
  have hAt : (prep.ports.leftPorts.getD v.val [])[row.1.val]? = some out := by rw [he]; exact hi
  have hChoice := preparedLeaf_choices F hPad hX hG fallback test hTest v scores start row hRow out hAt
  have hWinner : AreaBuckets.Best (0, 0) (fun w => (start = true ∧ w = leafSeed) ∨
      ∃ p, compatible p ∧ encodeLocal prep scores p = some w) row.2 := by
    apply AreaBuckets.best_congr_of_iff _ hChoice
    intro w
    constructor
    · rintro (h | ⟨p, hP, hEdge, hCode⟩)
      · exact Or.inl h
      · exact Or.inr ⟨p, ⟨hP, hEdge⟩, hCode⟩
    · rintro (h | ⟨p, ⟨hP, hEdge⟩, hCode⟩)
      · exact Or.inl h
      · exact Or.inr ⟨p, hP, hEdge, hCode⟩
  rw [applyLeaf_get_output prep scores v.val vertex start (prepared_address_injective F hG fallback test)
    (prepared_output_nodup F hG fallback test v)
    (fun p hp q hq he => (prepared_output_unique F hG fallback test hp hq he).2) row hRow hAt hAddr hSize]
  exact decodeLeaf_best prep scores vertex vectors start compatible incoming hStates row.2 hWinner

end ConvexLean.AreaRecurrence
