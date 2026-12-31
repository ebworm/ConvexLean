import ConvexLean.AreaLeafScan
import ConvexLean.AreaRecurrence
import ConvexLean.SparseLiveAssembly

/-! The area leaf reads the prepared input port thresholds and writes
their prefix maxima back to the actual sparse output port addresses. -/

noncomputable section

namespace ConvexLean.AreaRecurrence

open Cost (Counted)
open AreaBuckets (Write leafWinners)
open CutSchedule.SparseCutRuns (AtVertex Port)
open CutSchedule.SparseLiveAssembly (Prepared)
open CutSchedule.SparsePortOffsets (address)
open AreaEnvelope (write)
open DyadicCuts (CutFamily CutIndex)

variable {n H : Nat}

abbrev Scores (n : Nat) := Array (Option (Prefix (Fin n)))

def getPort (prep : Prepared H) (scores : Scores n) (port : Port H) : Option (Prefix (Fin n)) :=
  (address prep.offsets port).bind fun k => scores.getD k none

def setPort (prep : Prepared H) (scores : Scores n) (port : Port H) (entry : Option (Prefix (Fin n))) : Scores n :=
  match address prep.offsets port with
  | none => scores
  | some a => scores.setIfInBounds a entry

def encodeLocal (prep : Prepared H) (scores : Scores n) (p : AtVertex H) : Option Write := do
  let a ← address prep.offsets p.port
  let v ← scores.getD a none
  pure ⟨a + 1, 0, 0, 0, write (0, 0) v.score⟩

def decodeLocal (scores : Scores n) (vertex : Fin n) (w : Write) : Option (Prefix (Fin n)) :=
  if w.id = 0 then some (Prefix.initial vertex) else scores.getD (w.id - 1) none

def leafChoices (prep : Prepared H) (scores : Scores n) (rank : Nat) (start : Bool) :
    Counted (List (Fin (prep.ports.leftPorts.getD rank []).length × Option Write)) :=
  let incoming := prep.ports.rightPorts.getD rank []
  let outgoing := prep.ports.leftPorts.getD rank []
  let outgoingCount := outgoing.length
  let seed : Option Write := if start then some ⟨0, 0, 0, 0, write (0, 0) 0⟩ else none
  let entries := incoming.map fun p => ((prep.entry rank p.port).getD outgoingCount, encodeLocal prep scores p)
  let best := leafWinners outgoingCount entries seed
  ⟨best.out, 48 * incoming.length + best.steps + 12⟩

theorem leafChoices_steps (prep : Prepared H) (scores : Scores n) (rank : Nat) (start : Bool) :
    (leafChoices prep scores rank start).steps =
      88 * (prep.ports.rightPorts.getD rank []).length + 32 * (prep.ports.leftPorts.getD rank []).length + 28 := by
  simp only [leafChoices, AreaBuckets.leafWinners_steps, List.length_map]
  omega

theorem leafChoices_indices (prep : Prepared H) (scores : Scores n) (rank : Nat) (start : Bool) :
    (leafChoices prep scores rank start).out.map Prod.fst = List.finRange (prep.ports.leftPorts.getD rank []).length :=
  AreaBuckets.leafWinners_indices _ _ _

theorem leafChoices_correct (prep : Prepared H) (scores : Scores n) (rank : Nat) (start : Bool)
    (row : Fin (prep.ports.leftPorts.getD rank []).length × Option Write)
    (hRow : row ∈ (leafChoices prep scores rank start).out) :
    AreaBuckets.Best (0, 0) (fun w =>
      (start = true ∧ w = ⟨0, 0, 0, 0, write (0, 0) 0⟩) ∨
      ∃ p ∈ prep.ports.rightPorts.getD rank [],
        (prep.entry rank p.port).getD (prep.ports.leftPorts.getD rank []).length ≤ row.1.val ∧
        encodeLocal prep scores p = some w) row.2 := by
  let seed : Option Write := if start then some ⟨0, 0, 0, 0, write (0, 0) 0⟩ else none
  let entries := (prep.ports.rightPorts.getD rank []).map fun p =>
    ((prep.entry rank p.port).getD (prep.ports.leftPorts.getD rank []).length, encodeLocal prep scores p)
  have hBest := AreaBuckets.leafWinners_correct _ entries seed row hRow
  apply AreaBuckets.best_congr_of_iff _ hBest
  intro w
  constructor
  · rintro (h | ⟨i, hi, hRow⟩)
    · exact Or.inl (by cases start <;> simpa [seed, eq_comm] using h)
    · obtain ⟨p, hp, he⟩ := List.mem_map.mp hRow
      have hEntry := congrArg Prod.fst he
      have hCode := congrArg Prod.snd he
      change (prep.entry rank p.port).getD (prep.ports.leftPorts.getD rank []).length = i at hEntry
      have hStart : (prep.entry rank p.port).getD (prep.ports.leftPorts.getD rank []).length ≤ row.1.val := by
        rwa [hEntry]
      exact Or.inr ⟨p, hp, hStart, hCode⟩
  · rintro (h | ⟨p, hp, hi, hw⟩)
    · exact Or.inl (by obtain ⟨hs, rfl⟩ := h; simp [seed, hs])
    · exact Or.inr ⟨_, hi, List.mem_map.mpr ⟨p, hp, by simp [hw]⟩⟩

theorem preparedLeaf_choices {k : Nat} {G : OrderedGraph (Fin k)} (F : CutFamily G H)
    (hPad : k ≤ 2 ^ H) (hX : G.Capped) (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (fallback : Fin k) (test : Fin k → Fin k → Bool) (hTest : ∀ a b, test a b = true ↔ G.edge a b)
    (v : Fin k) (scores : Scores n) (start : Bool) :
    let prep := (CutSchedule.SparseLiveAssembly.prepare F hG fallback test).out
    let mates := (CutSchedule.SparseLivePorts.makeAll F.arrays hG).out
    ∀ row ∈ (leafChoices prep scores v.val start).out,
      ∀ o, (prep.ports.leftPorts.getD v.val [])[row.1.val]? = some o →
      AreaBuckets.Best (0, 0) (fun w => (start = true ∧ w = ⟨0, 0, 0, 0, write (0, 0) 0⟩) ∨
        ∃ p ∈ prep.ports.rightPorts.getD v.val [],
          G.edge (CutSchedule.SparseLiveAssembly.inputRank fallback mates p)
            (CutSchedule.SparseLiveAssembly.outputRank fallback mates o) ∧ encodeLocal prep scores p = some w) row.2 := by
  intro prep mates row hRow o hO
  have hBest := leafChoices_correct prep scores v.val start row hRow
  apply AreaBuckets.best_congr_of_iff _ hBest
  intro w
  have hPort (p : AtVertex H) (hp : p ∈ prep.ports.rightPorts.getD v.val []) :
      (prep.entry v.val p.port).getD (prep.ports.leftPorts.getD v.val []).length ≤ row.1.val ↔
        G.edge (CutSchedule.SparseLiveAssembly.inputRank fallback mates p)
          (CutSchedule.SparseLiveAssembly.outputRank fallback mates o) := by
    obtain ⟨j, he, hEntry⟩ := CutSchedule.SparseLiveAssembly.entry_is_first F hPad hX hG fallback test hTest v hp
    change prep.entry v.val p.port = some j at he
    rw [he]
    exact ((hEntry.2 row.1.val o hO).symm.trans (hTest _ _))
  constructor
  · rintro (h | ⟨p, hp, hj, hw⟩)
    · exact Or.inl h
    · exact Or.inr ⟨p, hp, (hPort p hp).mp hj, hw⟩
  · rintro (h | ⟨p, hp, hj, hw⟩)
    · exact Or.inl h
    · exact Or.inr ⟨p, hp, (hPort p hp).mpr hj, hw⟩

private def commitLeaf (prep : Prepared H) (outgoing : Array (AtVertex H)) :
    List (Fin m × Option (Prefix (Fin n))) → Scores n → Counted (Scores n)
  | [], scores => ⟨scores, 4⟩
  | (i, best) :: rest, scores =>
    let next := match outgoing[i.val]? with
      | none => scores
      | some p => setPort prep scores p.port best
    let tail := commitLeaf prep outgoing rest next
    ⟨tail.out, tail.steps + 32⟩

private theorem commitLeaf_steps (prep : Prepared H) (outgoing : Array (AtVertex H))
    (rs : List (Fin m × Option (Prefix (Fin n)))) (scores : Scores n) :
    (commitLeaf prep outgoing rs scores).steps = 32 * rs.length + 4 := by
  induction rs generalizing scores with
  | nil => rfl
  | cons r rs ih => rcases r with ⟨i, w⟩; simp only [commitLeaf, ih, List.length_cons, Nat.mul_succ]

private theorem commitLeaf_size (prep : Prepared H) (outgoing : Array (AtVertex H))
    (rs : List (Fin m × Option (Prefix (Fin n)))) (scores : Scores n) :
    (commitLeaf prep outgoing rs scores).out.size = scores.size := by
  induction rs generalizing scores with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨i, w⟩
    simp only [commitLeaf, ih]
    cases h : outgoing[i.val]? with
    | none => rfl
    | some p =>
      simp only [setPort]
      split <;> simp

private theorem commitLeaf_out (prep : Prepared H) (outgoing : Array (AtVertex H))
    (rs : List (Fin m × Option (Prefix (Fin n)))) (scores : Scores n) :
    (commitLeaf prep outgoing rs scores).out =
      (rs.filterMap fun row => outgoing[row.1.val]?.map fun port => (port.port, row.2)).foldl
        (fun s row => setPort prep s row.1 row.2) scores := by
  induction rs generalizing scores with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨i, w⟩
    simp only [commitLeaf, List.filterMap_cons]
    cases h : outgoing[i.val]? <;> simp only [h, Option.map_none, Option.map_some, List.foldl_cons, ih]

def leafUpdates (prep : Prepared H) (scores : Scores n) (rank : Nat) (vertex : Fin n) (start : Bool) :
    List (Port H × Option (Prefix (Fin n))) :=
  (leafChoices prep scores rank start).out.filterMap fun row =>
    ((prep.ports.leftPorts.getD rank [])[row.1.val]?).map fun p => (p.port, row.2.bind (decodeLocal scores vertex))

def applyLeaf (prep : Prepared H) (scores : Scores n) (rank : Nat) (vertex : Fin n) (start : Bool) : Counted (Scores n) :=
  let outgoing := (prep.ports.leftPorts.getD rank []).toArray
  let chosen := leafChoices prep scores rank start
  let updates := chosen.out.map fun row => (row.1, row.2.bind (decodeLocal scores vertex))
  let committed := commitLeaf prep outgoing updates scores
  ⟨committed.out, chosen.steps + committed.steps + 8 * outgoing.size + 12 * chosen.out.length + 8⟩

theorem applyLeaf_size (prep : Prepared H) (scores : Scores n) (rank : Nat) (vertex : Fin n) (start : Bool) :
    (applyLeaf prep scores rank vertex start).out.size = scores.size := commitLeaf_size prep _ _ scores

theorem applyLeaf_out (prep : Prepared H) (scores : Scores n) (rank : Nat) (vertex : Fin n) (start : Bool) :
    (applyLeaf prep scores rank vertex start).out = (leafUpdates prep scores rank vertex start).foldl
      (fun s row => setPort prep s row.1 row.2) scores := by
  simp only [applyLeaf, commitLeaf_out, leafUpdates, List.filterMap_map, Function.comp_def, List.getElem?_toArray]

theorem applyLeaf_steps (prep : Prepared H) (scores : Scores n) (rank : Nat) (vertex : Fin n) (start : Bool) :
    (applyLeaf prep scores rank vertex start).steps =
      88 * (prep.ports.rightPorts.getD rank []).length + 84 * (prep.ports.leftPorts.getD rank []).length + 40 := by
  have hLen : (leafChoices prep scores rank start).out.length = (prep.ports.leftPorts.getD rank []).length := by
    have h := congrArg List.length (AreaBuckets.leafWinners_indices (prep.ports.leftPorts.getD rank []).length
      ((prep.ports.rightPorts.getD rank []).map fun p =>
        ((prep.entry rank p.port).getD (prep.ports.leftPorts.getD rank []).length, encodeLocal prep scores p))
      (if start then some ⟨0, 0, 0, 0, write (0, 0) 0⟩ else none))
    simpa only [leafChoices, List.length_map, List.length_finRange] using h
  simp only [applyLeaf, leafChoices_steps, commitLeaf_steps, hLen, List.size_toArray, List.length_map]
  omega

end ConvexLean.AreaRecurrence
