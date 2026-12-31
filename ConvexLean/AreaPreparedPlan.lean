import ConvexLean.AreaPreparedCut
import ConvexLean.AreaOuter
import ConvexLean.AreaRouting

/-! Build the executable area anchor plan from a prepared terrain's
live ports, entry thresholds and chronological cut runtimes. -/

noncomputable section

namespace ConvexLean.AreaRecurrence

open Cost (Counted)
open AreaBuckets (SupportBatch)
open CutSchedule.SparseCutRuns (AtVertex Result)
open CutSchedule.SparseLiveAssembly (Prepared)
open CutSchedule.SparsePortOffsets (slot slot_injective slot_lt)
open AreaTraversal (scheduledSlot)

variable {n H : Nat}

def layerCount : Option Nat → Nat
  | none => 1
  | some size => size - 1

abbrev AreaState (n : Nat) := Array (Scores n)

private def cacheRuns : List (Result H) → Array (Option (Result H)) → Counted (Array (Option (Result H)))
  | [], table => ⟨table, 4⟩
  | r :: rs, table =>
    let rest := cacheRuns rs table
    ⟨rest.out.setIfInBounds (slot r.cut) (some r), rest.steps + 16⟩

private theorem cacheRuns_steps (runs : List (Result H)) (table : Array (Option (Result H))) :
    (cacheRuns runs table).steps = 16 * runs.length + 4 := by
  induction runs with
  | nil => rfl
  | cons r rs ih => simp only [cacheRuns, ih, List.length_cons, Nat.mul_succ]

private theorem cacheRuns_size (runs : List (Result H)) (table : Array (Option (Result H))) :
    (cacheRuns runs table).out.size = table.size := by
  induction runs with
  | nil => rfl
  | cons r rs ih => simp [cacheRuns, ih]

private def referenceRun (i : DyadicCuts.CutIndex H) : List (Result H) → Option (Result H)
  | [] => none
  | r :: rs => if r.cut = i then some r else referenceRun i rs

private theorem cacheRuns_lookup (runs : List (Result H)) (table : Array (Option (Result H)))
    (i : DyadicCuts.CutIndex H) (hi : slot i < table.size) :
    (cacheRuns runs table).out.getD (slot i) none = (referenceRun i runs).or (table.getD (slot i) none) := by
  induction runs with
  | nil => rfl
  | cons r rs ih =>
    let tail := cacheRuns rs table
    have ht : slot i < tail.out.size := by rw [cacheRuns_size]; exact hi
    have hu : slot i < (tail.out.setIfInBounds (slot r.cut) (some r)).size := by simpa using ht
    change (tail.out.setIfInBounds (slot r.cut) (some r)).getD (slot i) none = _
    rw [← Array.getElem_eq_getD (h := hu)]
    by_cases h : r.cut = i
    · rw [Array.getElem_setIfInBounds]
      simp [referenceRun, h]
      exact ht
    · have hNe : slot r.cut ≠ slot i := fun he => h (slot_injective he)
      rw [Array.getElem_setIfInBounds_ne ht hNe, Array.getElem_eq_getD (h := ht)]
      simpa only [tail, referenceRun, ite_eq_right h] using ih

private theorem referenceRun_hit (runs : List (Result H)) (r : Result H) (hr : r ∈ runs)
    (hSame : ∀ s ∈ runs, s.cut = r.cut → s = r) : referenceRun r.cut runs = some r := by
  induction runs with
  | nil => simp at hr
  | cons s ss ih =>
    by_cases h : s.cut = r.cut
    · simp [referenceRun, hSame s List.mem_cons_self h]
    · have hr' : r ∈ ss := (List.mem_cons.mp hr).resolve_left (fun he => h (he ▸ rfl))
      simpa only [referenceRun, ite_eq_right h] using ih hr' (fun x hx => hSame x (List.mem_cons_of_mem _ hx))

def runCache (prep : Prepared H) : Counted (Array (Option (Result H))) :=
  let cache := cacheRuns prep.runs (Array.replicate (1 <<< H) none)
  ⟨cache.out, 4 * (1 <<< H) + cache.steps + 4⟩

theorem runCache_steps (prep : Prepared H) : (runCache prep).steps = 4 * 2 ^ H + 16 * prep.runs.length + 8 := by
  simp only [runCache, cacheRuns_steps, Nat.shiftLeft_eq, one_mul]
  omega

theorem runCache_hit (prep : Prepared H) (r : Result H) (hr : r ∈ prep.runs)
    (hSame : ∀ s ∈ prep.runs, s.cut = r.cut → s = r) :
    (runCache prep).out.getD (slot r.cut) none = some r := by
  unfold runCache
  change (cacheRuns _ _).out.getD _ _ = _
  rw [cacheRuns_lookup _ _ _ (by simpa [Nat.shiftLeft_eq] using slot_lt r.cut), referenceRun_hit _ r hr hSame]
  rfl

private theorem cacheRuns_get_mem (runs : List (Result H)) (table : Array (Option (Result H)))
    (i : ℕ) {found : Result H} (h : (cacheRuns runs table).out.getD i none = some found) :
    found ∈ runs ∨ table.getD i none = some found := by
  induction runs with
  | nil => exact Or.inr h
  | cons r rs ih =>
    let tail := cacheRuns rs table
    change (tail.out.setIfInBounds (slot r.cut) (some r)).getD i none = some found at h
    by_cases hi : i < tail.out.size
    · have hNew : i < (tail.out.setIfInBounds (slot r.cut) (some r)).size := by simpa using hi
      rw [← Array.getElem_eq_getD (h := hNew)] at h
      by_cases he : slot r.cut = i
      · subst i
        rw [Array.getElem_setIfInBounds_self hNew] at h
        exact Or.inl (List.mem_cons.mpr (Or.inl (Option.some.inj h).symm))
      · rw [Array.getElem_setIfInBounds_ne hi he, Array.getElem_eq_getD (h := hi)] at h
        exact (ih h).imp (List.mem_cons_of_mem r) id
    · simp [Array.getD, hi] at h

theorem runCache_get_mem (prep : Prepared H) (i : ℕ) {r : Result H}
    (h : (runCache prep).out.getD i none = some r) : r ∈ prep.runs := by
  rcases cacheRuns_get_mem prep.runs (Array.replicate (1 <<< H) none) i h with hIn | hNone
  · exact hIn
  · by_cases hi : i < (Array.replicate (1 <<< H) (none : Option (Result H))).size
    · rw [← Array.getElem_eq_getD (h := hi)] at hNone
      simp at hNone
    · simp [Array.getD] at hNone

def updateLeafLayer (prep : Prepared H) (rank : Nat) (vertex : Fin n) (size : Option Nat)
    (j : Nat) (states : AreaState n) : Counted (AreaState n) :=
  let previous := states.getD j #[]
  let next := applyLeaf prep previous rank vertex (size.isNone || j == 0)
  ⟨states.setIfInBounds j next.out, next.steps + 8⟩

def updateLeaf (prep : Prepared H) (vertex : RankMap n) (size : Option Nat)
    (rank : Nat) (states : AreaState n) : Counted (AreaState n) :=
  match vertex rank with
  | none => ⟨states, 4⟩
  | some v =>
    let result := runLayers (updateLeafLayer prep rank v size) (layerCount size) states
    ⟨result.out, result.steps + 8⟩

theorem updateLeaf_steps (prep : Prepared H) (vertex : RankMap n) (size : Option Nat)
    (rank : Nat) (states : AreaState n) : (updateLeaf prep vertex size rank states).steps ≤
      layerCount size * (88 * (prep.ports.rightPorts.getD rank []).length +
        84 * (prep.ports.leftPorts.getD rank []).length + 52) + 10 := by
  cases h : vertex rank with
  | none => simp [updateLeaf, h]
  | some v =>
    have bound (j : Nat) (st : AreaState n) : (updateLeafLayer prep rank v size j st).steps ≤
        88 * (prep.ports.rightPorts.getD rank []).length + 84 * (prep.ports.leftPorts.getD rank []).length + 48 := by
      simp only [updateLeafLayer, applyLeaf_steps]
      omega
    have hRun := runLayers_steps (updateLeafLayer prep rank v size) (layerCount size) states _ (fun j _ s => bound j s)
    simp only [updateLeaf, h]
    rw [show 88 * (prep.ports.rightPorts.getD rank []).length + 84 * (prep.ports.leftPorts.getD rank []).length + 52 =
        88 * (prep.ports.rightPorts.getD rank []).length + 84 * (prep.ports.leftPorts.getD rank []).length + 48 + 4 from rfl]
    omega

def updateCutLayer (B : SupportBatch) (prep : Prepared H) (r : Result H) (vertex : RankMap n)
    (vectors : Fin n → Point) (size : Option Nat) (j : Nat) (states : AreaState n) : Counted (AreaState n) :=
  if size.isSome && j == 0 then ⟨states, 8⟩ else
    let source := if size.isNone then j else j - 1
    let next := applyCut B prep r vertex vectors (states.getD source #[]) (states.getD j #[])
    ⟨states.setIfInBounds j next.out, next.steps + 12⟩

def updateCut (B : SupportBatch) (prep : Prepared H) (cache : Array (Option (Result H))) (vertex : RankMap n)
    (vectors : Fin n → Point) (size : Option Nat) (base height : Nat) (states : AreaState n) : Counted (AreaState n) :=
  match cache.getD (scheduledSlot H base height) none with
  | none => ⟨states, 8⟩
  | some r =>
    let result := runLayers (updateCutLayer B prep r vertex vectors size) (layerCount size) states
    ⟨result.out, result.steps + 12⟩

theorem updateCut_prepared (B : SupportBatch) (prep : Prepared H) (vertex : RankMap n)
    (vectors : Fin n → Point) (size : Option Nat) (r : Result H) (states : AreaState n)
    (hr : r ∈ prep.runs) (hSame : ∀ s ∈ prep.runs, s.cut = r.cut → s = r) :
    (updateCut B prep (runCache prep).out vertex vectors size (DyadicCuts.base r.cut) r.cut.1.val states).out =
      (runLayers (updateCutLayer B prep r vertex vectors size) (layerCount size) states).out := by
  simp only [updateCut, AreaTraversal.scheduledSlot_base, runCache_hit prep r hr hSame]

theorem updateCut_prepared_steps (B : SupportBatch) (prep : Prepared H) (vertex : RankMap n)
    (vectors : Fin n → Point) (size : Option Nat) (r : Result H) (states : AreaState n)
    (hr : r ∈ prep.runs) (hSame : ∀ s ∈ prep.runs, s.cut = r.cut → s = r)
    (hLen : r.runtime.records.length ≤ 6 * DyadicCuts.side r.cut) :
    (updateCut B prep (runCache prep).out vertex vectors size (DyadicCuts.base r.cut) r.cut.1.val states).steps ≤
      layerCount size * ((8 * B.factor + 2400) * ((2 ^ (r.cut.1.val + 3) + 1) * (r.cut.1.val + 4) ^ 3) +
        4 * r.runtime.store.size + 16) + 14 := by
  let cutBudget := (8 * B.factor + 2400) * ((2 ^ (r.cut.1.val + 3) + 1) * (r.cut.1.val + 4) ^ 3) +
    4 * r.runtime.store.size
  have hLayer (j : Nat) (st : AreaState n) : (updateCutLayer B prep r vertex vectors size j st).steps ≤ cutBudget + 12 := by
    unfold updateCutLayer
    split
    · change 8 ≤ cutBudget + 12; omega
    · exact Nat.add_le_add_right (applyCut_steps _ _ _ _ _ _ _ hLen) 12
  have hRun := runLayers_steps (updateCutLayer B prep r vertex vectors size) (layerCount size) states
    (cutBudget + 12) (fun j _ st => hLayer j st)
  simp only [updateCut, AreaTraversal.scheduledSlot_base, runCache_hit prep r hr hSame]
  calc
    _ ≤ layerCount size * (cutBudget + 12 + 4) + 2 + 12 := Nat.add_le_add_right hRun 12
    _ = _ := by unfold cutBudget; ring

def preferPrefix : Option (Prefix (Fin n)) → Option (Prefix (Fin n)) → Option (Prefix (Fin n))
  | none, b => b
  | a, none => a
  | some a, some b => if a.score ≤ b.score then some b else some a

private def finishRow (prep : Prepared H) (scores : Scores n) : List (AtVertex H) → Counted (Option (Prefix (Fin n)))
  | [] => ⟨none, 4⟩
  | p :: ps =>
    let tail := finishRow prep scores ps
    ⟨preferPrefix (getPort prep scores p.port) tail.out, tail.steps + 24⟩

private def finishRows (prep : Prepared H) (scores : Scores n) : List (List (AtVertex H)) →
    Counted (Option (Prefix (Fin n)))
  | [] => ⟨none, 4⟩
  | row :: rows =>
    let here := finishRow prep scores row
    let tail := finishRows prep scores rows
    ⟨preferPrefix here.out tail.out, here.steps + tail.steps + 8⟩

private theorem finishRow_steps (prep : Prepared H) (scores : Scores n) (row : List (AtVertex H)) :
    (finishRow prep scores row).steps = 24 * row.length + 4 := by
  induction row with
  | nil => rfl
  | cons p ps ih => simp only [finishRow, ih, List.length_cons, Nat.mul_succ]

private theorem finishRows_steps (prep : Prepared H) (scores : Scores n) (rows : List (List (AtVertex H))) :
    (finishRows prep scores rows).steps = 24 * rows.flatten.length + 12 * rows.length + 4 := by
  induction rows with
  | nil => rfl
  | cons p ps ih =>
    simp only [finishRows, finishRow_steps, ih, List.length_cons, List.flatten_cons, List.length_append, Nat.mul_succ,
      Nat.mul_add]
    omega

def finishTerrain (prep : Prepared H) (size : Option Nat) (states : AreaState n) : Counted (Option (Prefix (Fin n))) :=
  let last := states.getD (layerCount size - 1) #[]
  let result := finishRows prep last prep.ports.rightPorts.toList
  ⟨result.out, result.steps + 6 * prep.ports.rightPorts.size + 8⟩

theorem finishTerrain_steps (prep : Prepared H) (size : Option Nat) (states : AreaState n) :
    (finishTerrain prep size states).steps =
      24 * prep.ports.rightPorts.toList.flatten.length + 18 * prep.ports.rightPorts.size + 12 := by
  simp only [finishTerrain, finishRows_steps, Array.length_toList]
  omega

private theorem preferPrefix_candidate (p : Fin n) (a b : Option (Prefix (Fin n))) :
    (preferPrefix a b).map (fun z => (p :: z.word, z.score)) =
      EmptyDagSolve.weightedChoice (a.map fun z => (p :: z.word, z.score))
        (b.map fun z => (p :: z.word, z.score)) := by
  cases a with
  | none => rfl
  | some a =>
    cases b with
    | none => rfl
    | some b => by_cases h : a.score ≤ b.score <;> simp [preferPrefix, EmptyDagSolve.weightedChoice, h]

private theorem finishRow_matches (prep : Prepared H) (scores : Scores n) (p : Fin n) (row : List (AtVertex H))
    (eligible : AtVertex H → EmptyDagSolve.WeightedCandidate n → Prop)
    (hPort : ∀ a ∈ row,
      EmptyDagSolve.MatchesScores ((getPort prep scores a.port).map fun z => (p :: z.word, z.score)) (eligible a)) :
    EmptyDagSolve.MatchesScores ((finishRow prep scores row).out.map fun z => (p :: z.word, z.score))
      (fun c => ∃ a ∈ row, eligible a c) := by
  induction row with
  | nil => simp [finishRow, EmptyDagSolve.MatchesScores]
  | cons a row ih =>
    have hHere := hPort a List.mem_cons_self
    have hTail := ih (fun b hb => hPort b (List.mem_cons_of_mem _ hb))
    have hBoth := EmptyDagSolve.weightedChoice_scores hHere hTail
    rw [← preferPrefix_candidate] at hBoth
    change EmptyDagSolve.MatchesScores ((preferPrefix (getPort prep scores a.port) (finishRow prep scores row).out).map
      fun z => (p :: z.word, z.score)) _
    convert hBoth using 1
    funext c
    simp only [List.mem_cons]
    aesop

private theorem finishRows_matches (prep : Prepared H) (scores : Scores n) (p : Fin n) (rows : List (List (AtVertex H)))
    (eligible : AtVertex H → EmptyDagSolve.WeightedCandidate n → Prop)
    (hPort : ∀ a ∈ rows.flatten,
      EmptyDagSolve.MatchesScores ((getPort prep scores a.port).map fun z => (p :: z.word, z.score)) (eligible a)) :
    EmptyDagSolve.MatchesScores ((finishRows prep scores rows).out.map fun z => (p :: z.word, z.score))
      (fun c => ∃ a ∈ rows.flatten, eligible a c) := by
  induction rows with
  | nil => simp [finishRows, EmptyDagSolve.MatchesScores]
  | cons row rows ih =>
    have hHere := finishRow_matches prep scores p row eligible
      (fun a ha => hPort a (List.mem_append_left _ ha))
    have hTail := ih (fun a ha => hPort a (List.mem_append_right _ ha))
    have hBoth := EmptyDagSolve.weightedChoice_scores hHere hTail
    rw [← preferPrefix_candidate] at hBoth
    change EmptyDagSolve.MatchesScores ((preferPrefix (finishRow prep scores row).out (finishRows prep scores rows).out).map
      fun z => (p :: z.word, z.score)) _
    convert hBoth using 1
    funext c
    simp only [List.flatten_cons, List.mem_append]
    aesop

theorem finishTerrain_matches (prep : Prepared H) (size : Option Nat) (states : AreaState n) (p : Fin n)
    (eligible : AtVertex H → EmptyDagSolve.WeightedCandidate n → Prop)
    (hPort : ∀ a ∈ prep.ports.rightPorts.toList.flatten,
      EmptyDagSolve.MatchesScores ((getPort prep (states.getD (layerCount size - 1) #[]) a.port).map
        fun z => (p :: z.word, z.score)) (eligible a)) :
    EmptyDagSolve.MatchesScores ((finishTerrain prep size states).out.map fun z => (p :: z.word, z.score))
      (fun c => ∃ a ∈ prep.ports.rightPorts.toList.flatten, eligible a c) :=
  finishRows_matches prep _ p _ eligible hPort

def terrainPlan (B : SupportBatch) (prep : Prepared H) (vertex : RankMap n) (vectors : Fin n → Point)
    (size : Option Nat) : Counted (BisectionProgram (AreaState n) n) :=
  let cache := runCache prep
  let initial : AreaState n := Array.ofFn fun _ : Fin (layerCount size) => Array.replicate prep.offsets.total none
  ⟨⟨initial, updateLeaf prep vertex size, updateCut B prep cache.out vertex vectors size, finishTerrain prep size⟩,
    cache.steps + layerCount size * (4 * prep.offsets.total + 4) + 12⟩

theorem terrainPlan_steps (B : SupportBatch) (prep : Prepared H) (vertex : RankMap n) (vectors : Fin n → Point)
    (size : Option Nat) : (terrainPlan B prep vertex vectors size).steps =
      4 * 2 ^ H + 16 * prep.runs.length + layerCount size * (4 * prep.offsets.total + 4) + 20 := by
  simp only [terrainPlan, runCache_steps]
  omega

def solvePreparedAnchor (B : SupportBatch) (prep : Prepared H) (vertex : RankMap n) (vectors : Fin n → Point)
    (size : Option Nat) : Counted (Option (Prefix (Fin n))) :=
  runAnchor H (terrainPlan B prep vertex vectors size)

end ConvexLean.AreaRecurrence
