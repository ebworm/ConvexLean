import ConvexLean.OrdinaryEndpointProbe

/-! Search the integer endpoint table while charging only the probes actually taken. -/
namespace ConvexLean.OrdinaryAgendaProbe

open Cost (Counted)
open GeometricWordSize
open WordArithmetic (Fraction)

variable {n : ℕ}

private def search (test : ℕ → Counted Bool) (lo count : ℕ) : Counted ℕ :=
  match count with
  | 0 => ⟨lo, 4⟩
  | count + 1 =>
    let pivot := (count + 1) / 2
    let cmp := test (lo + pivot)
    let next := if cmp.out then search test (lo + pivot + 1) (count - pivot)
      else search test lo pivot
    ⟨next.out, cmp.steps + next.steps + 20⟩
termination_by count
decreasing_by all_goals omega

private theorem search_ref (test : ℕ → Counted Bool) (read : ℕ → ℝ) (q : ℝ) (size : ℕ)
    (hTest : ∀ i < size, (test i).out = true ↔ read i ≤ q) (hCost : ∀ i, (test i).steps ≤ 1179648)
    (fuel lo count : ℕ) (hSize : lo + count ≤ size) (hCount : count < 2 ^ fuel) :
    (search test lo count).out = (RayRank.binary read q fuel lo count).out ∧
      (search test lo count).steps ≤ 1179680 * (RayRank.binary read q fuel lo count).steps + 4 := by
  induction fuel generalizing lo count with
  | zero =>
    have hZero : count = 0 := by simpa only [Nat.pow_zero, Nat.lt_one_iff] using hCount
    subst count
    simp [search, RayRank.binary]
  | succ fuel ih =>
    cases count with
    | zero => simp [search, RayRank.binary]
    | succ count =>
      let pivot := (count + 1) / 2
      have hi : lo + pivot < size := by dsimp [pivot]; omega
      have hPivot : pivot < 2 ^ fuel := by
        rw [Nat.pow_succ] at hCount
        exact (Nat.div_lt_iff_lt_mul (by decide)).mpr hCount
      have hRest : count - pivot < 2 ^ fuel := by dsimp only [pivot] at *; omega
      have hFee := hCost (lo + pivot)
      by_cases h : read (lo + pivot) ≤ q
      · have ht := (hTest _ hi).mpr h
        obtain ⟨hOut, hSteps⟩ := ih (lo + pivot + 1) (count - pivot) (by dsimp [pivot] at *; omega) hRest
        simp only [search, RayRank.binary, ← show pivot = (count+1)/2 from rfl, ite_eq_left h, ite_eq_left ht]
        exact ⟨hOut, by omega⟩
      · have ht := mt (hTest _ hi).mp h
        obtain ⟨hOut, hSteps⟩ := ih lo pivot (by dsimp [pivot] at *; omega) hPivot
        simp only [search, RayRank.binary, ← show pivot = (count+1)/2 from rfl, ite_eq_right h, ite_eq_right ht]
        exact ⟨hOut, by omega⟩

private def test (d : Coordinates n) (tag : Bool) (query : Endpoints n)
    (table : Array (Endpoints n)) (i : ℕ) : Counted Bool :=
  match table[i]? with
  | none => ⟨false, 4⟩
  | some e =>
    let cmp := compareRun d (.markedSlope tag none query) (.markedSlope tag none e)
    ⟨!cmp.out, cmp.steps + 8⟩

private theorem test_ref (d : Coordinates n) (tag : Bool) (query : Endpoints n)
    (table : Array (Endpoints n)) (i : ℕ) (hi : i < table.size) :
    (test d tag query table i).out = true ↔
      (table.map (OrdinaryPairTable.decode d tag)).getD i 0 ≤ OrdinaryPairTable.decode d tag query := by
  have hm : i < (table.map (OrdinaryPairTable.decode d tag)).size := by simpa using hi
  rw [← Array.getElem_eq_getD (h := hm), Array.getElem_map]
  simp only [test, Array.getElem?_eq_getElem hi]
  have hCmp : (compareRun d (.markedSlope tag none query) (.markedSlope tag none table[i])).out = true ↔
      OrdinaryPairTable.decode d tag query < OrdinaryPairTable.decode d tag table[i] := compareRun_spec d _ _
  rw [← not_lt, ← hCmp]
  cases (compareRun d (.markedSlope tag none query) (.markedSlope tag none table[i])).out <;> decide

private theorem test_steps (d : Coordinates n) (tag : Bool) (query : Endpoints n)
    (table : Array (Endpoints n)) (i : ℕ) : (test d tag query table i).steps ≤ 1179648 := by
  unfold test
  split
  · decide
  · next e _ =>
    exact Nat.add_le_add_right (compareRun_steps d (.markedSlope tag none query) (.markedSlope tag none e)) 8

def probe (d : Coordinates n) (tag : Bool) (query : Endpoints n) (table : Array (Endpoints n)) : Counted ℕ :=
  search (test d tag query table) 0 table.size

theorem probe_ref (d : Coordinates n) (tag : Bool) (query : Endpoints n) (table : Array (Endpoints n)) :
    let ref := RayRank.probe (table.map (OrdinaryPairTable.decode d tag)) (OrdinaryPairTable.decode d tag query)
    (probe d tag query table).out = ref.out ∧ (probe d tag query table).steps ≤ 1179680 * ref.steps + 4 := by
  simp only [probe, RayRank.probe, Array.size_map]
  exact search_ref _ _ _ table.size (test_ref d tag query table) (test_steps d tag query table) _ 0 _
    (by omega) Nat.lt_log2_self

def firstCut (d : Coordinates n) (tag : Bool) (query : Endpoints n) (table : Array (Endpoints n)) :
    Counted (Option (Endpoints n × Endpoints n)) :=
  let loc := probe d tag query table
  ⟨table[loc.out]?.map (query, ·), loc.steps + 12⟩

def gap (d : Coordinates n) (tag : Bool) (query : Endpoints n) (table : Array (Endpoints n)) :
    Counted (Option Fraction) :=
  let cut := firstCut d tag query table
  match cut.out with
  | none => ⟨none, cut.steps + 4⟩
  | some (left, right) =>
    let mid := (midpointExpr tag left right).run d.fraction
    ⟨some mid.out, cut.steps + mid.steps + 8⟩

theorem gap_ref (d : Coordinates n) (tag : Bool) (query : Endpoints n) (table : Array (Endpoints n)) :
    let ref := StartWindows.firstGap (table.map (OrdinaryPairTable.decode d tag)) (OrdinaryPairTable.decode d tag query)
    (gap d tag query table).out.map Fraction.value = ref.out ∧ (gap d tag query table).steps + 8 ≤ 100000 * ref.steps := by
  obtain ⟨hLoc, hCost⟩ := probe_ref d tag query table
  let loc := RayRank.probe (table.map (OrdinaryPairTable.decode d tag)) (OrdinaryPairTable.decode d tag query)
  change (probe d tag query table).out = loc.out at hLoc
  change (probe d tag query table).steps ≤ 1179680 * loc.steps + 4 at hCost
  change (gap d tag query table).out.map Fraction.value =
      ((table.map (OrdinaryPairTable.decode d tag))[loc.out]?).map
        (fun next => (OrdinaryPairTable.decode d tag query + next)/2) ∧
    (gap d tag query table).steps + 8 ≤ 100000 * (24 * loc.steps + 16)
  rw [Array.getElem?_map]
  cases he : table[loc.out]? with
  | none =>
    simp only [gap, firstCut, hLoc, he, Option.map_none, true_and]
    omega
  | some next =>
    have hMid : ((midpointExpr tag query next).run d.fraction).steps ≤ 1008 := by
      rw [WordArithmetic.Expr.run_steps]
      cases tag <;> simp [midpointExpr, slopeExpr, basePoint, fixedPoint, shearFactor, WordArithmetic.Expr.operations]
    simp only [gap, firstCut, hLoc, he, Option.map_some]
    constructor
    · simp only [WordArithmetic.Expr.run_out, Option.some.injEq]
      change (midpointExpr tag query next).value d = _
      rw [midpointExpr_value]
      simp only [OrdinaryPairTable.decode, slopeExpr_value]
    · omega

end ConvexLean.OrdinaryAgendaProbe

namespace ConvexLean.OrdinaryAgendaProbe

open Cost (Counted)
open GeometricWordSize

variable {n : ℕ}

/-- The probe's answer, table reads, and values used in the address arithmetic. -/
structure Trace where
  result : ℕ
  reads : List ℕ
  addresses : List ℕ

private def traceSearch (test : ℕ → Counted Bool) (lo count : ℕ) : Trace :=
  match count with
  | 0 => ⟨lo, [], [lo, 0]⟩
  | count + 1 =>
    let pivot := (count + 1) / 2
    let index := lo + pivot
    let next := if (test index).out then traceSearch test (index + 1) (count - pivot)
      else traceSearch test lo pivot
    ⟨next.result, index :: next.reads,
      [lo, count + 1, pivot, index, index + 1, count - pivot] ++ next.addresses⟩
termination_by count
decreasing_by all_goals omega

private theorem traceSearch_spec (test : ℕ → Counted Bool) (size lo count : ℕ) (hSize : lo + count ≤ size) :
    let trace := traceSearch test lo count
    trace.result = (search test lo count).out ∧ trace.result ≤ size ∧
      (∀ i ∈ trace.reads, i < size) ∧ (∀ i ∈ trace.addresses, i ≤ size) := by
  cases count with
  | zero =>
    rw [traceSearch, search]
    refine ⟨rfl, by omega, ?_, ?_⟩
    · intro i hi
      exact (List.not_mem_nil hi).elim
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> omega
  | succ count =>
    let pivot := (count + 1) / 2
    let index := lo + pivot
    have hi : index < size := by dsimp [index, pivot]; omega
    have hAddr (i : ℕ) (hm : i ∈ [lo, count + 1, pivot, index, index + 1, count - pivot]) : i ≤ size := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp [index, pivot] at * <;> omega
    by_cases h : (test index).out = true
    · have hTail : index + 1 + (count - pivot) ≤ size := by dsimp [index, pivot]; omega
      obtain ⟨hOut, hResult, hReads, hAddresses⟩ := traceSearch_spec test size (index + 1) (count - pivot) hTail
      simp only [traceSearch, search, ← show pivot = (count + 1) / 2 from rfl,
        ← show index = lo + pivot from rfl, ite_eq_left h]
      exact ⟨hOut, hResult,
        fun i hm => (List.mem_cons.mp hm).elim (fun he => he.symm ▸ hi) (hReads i),
        fun i hm => (List.mem_append.mp hm).elim (hAddr i) (hAddresses i)⟩
    · have hTail : lo + pivot ≤ size := by omega
      obtain ⟨hOut, hResult, hReads, hAddresses⟩ := traceSearch_spec test size lo pivot hTail
      simp only [traceSearch, search, ← show pivot = (count + 1) / 2 from rfl,
        ← show index = lo + pivot from rfl, ite_eq_right h]
      exact ⟨hOut, hResult,
        fun i hm => (List.mem_cons.mp hm).elim (fun he => he.symm ▸ hi) (hReads i),
        fun i hm => (List.mem_append.mp hm).elim (hAddr i) (hAddresses i)⟩
termination_by count
decreasing_by
  all_goals (try dsimp [pivot]) <;> omega

/-- Replay the same comparisons as `probe` to expose its address registers. -/
def trace (d : Coordinates n) (tag : Bool) (query : Endpoints n) (table : Array (Endpoints n)) : Trace :=
  traceSearch (test d tag query table) 0 table.size

theorem trace_spec (d : Coordinates n) (tag : Bool) (query : Endpoints n) (table : Array (Endpoints n)) :
    let t := trace d tag query table
    t.result = (probe d tag query table).out ∧ t.result ≤ table.size ∧
      (∀ i ∈ t.reads, i < table.size) ∧ (∀ i ∈ t.addresses, i ≤ table.size) :=
  traceSearch_spec _ table.size 0 table.size (by omega)

end ConvexLean.OrdinaryAgendaProbe
