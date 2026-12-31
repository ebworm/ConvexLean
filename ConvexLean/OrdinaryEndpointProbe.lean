import ConvexLean.OrdinaryPairTable

/-! Integer binary search in the endpoint representation of the sorted
    slopes. A returned gap uses the midpoint of its two endpoint pairs. -/

namespace ConvexLean.OrdinaryEndpointProbe

open Cost (Counted)
open GeometricWordSize
open OrdinaryPairTable (decode)
open WordArithmetic (Fraction)

variable {n : ℕ}

private def atOrBelow (d : Coordinates n) (tag : Bool) (query : Endpoints n)
    (table : Array (Endpoints n)) (i : ℕ) : Counted Bool :=
  match table[i]? with
  | none => ⟨false,4⟩
  | some next =>
    let cmp := compareRun d (.markedSlope tag none query) (.markedSlope tag none next)
    ⟨!cmp.out,cmp.steps+8⟩

private theorem atOrBelow_steps (d : Coordinates n) (tag : Bool) (query : Endpoints n)
    (table : Array (Endpoints n)) (i : ℕ) : (atOrBelow d tag query table i).steps ≤ 1179648 := by
  unfold atOrBelow
  split
  · decide
  · next next _ =>
    have h := compareRun_steps d (.markedSlope tag none query) (.markedSlope tag none next)
    change (compareRun d (.markedSlope tag none query) (.markedSlope tag none next)).steps+8 ≤ _
    omega

private theorem atOrBelow_spec (d : Coordinates n) (tag : Bool) (query : Endpoints n)
    (table : Array (Endpoints n)) (i : ℕ) (hi : i < table.size) :
    (atOrBelow d tag query table i).out = true ↔ (table.map (decode d tag)).getD i 0 ≤ decode d tag query := by
  have hm : i < (table.map (decode d tag)).size := by simpa using hi
  rw [← Array.getElem_eq_getD (h := hm),Array.getElem_map]
  simp only [atOrBelow,Array.getElem?_eq_getElem hi]
  have hCmp : (compareRun d (.markedSlope tag none query) (.markedSlope tag none table[i])).out = true ↔
      decode d tag query < decode d tag table[i] := compareRun_spec d _ _
  rw [← not_lt,← hCmp]
  cases (compareRun d (.markedSlope tag none query) (.markedSlope tag none table[i])).out <;> decide

private def search (test : ℕ → Counted Bool) : ℕ → ℕ → ℕ → Counted ℕ
  | 0, lo, _ => ⟨lo,4⟩
  | _+1, lo, 0 => ⟨lo,4⟩
  | fuel+1, lo, count+1 =>
    let split := (count+1)/2
    let cmp := test (lo+split)
    let next := if cmp.out then search test fuel (lo+split+1) (count-split)
      else search test fuel lo split
    ⟨next.out,cmp.steps+next.steps+20⟩

private theorem search_out (test : ℕ → Counted Bool) (read : ℕ → ℝ) (query : ℝ) (size : ℕ)
    (hTest : ∀ i < size, (test i).out = true ↔ read i ≤ query) (fuel lo count : ℕ)
    (hSize : lo+count ≤ size) :
    (search test fuel lo count).out = (RayRank.binary read query fuel lo count).out := by
  induction fuel generalizing lo count with
  | zero => rfl
  | succ fuel ih =>
    cases count with
    | zero => rfl
    | succ count =>
      let split := (count+1)/2
      have hs : split ≤ count := by dsimp [split]; omega
      have hi : lo+split < size := by omega
      by_cases h : read (lo+split) ≤ query
      · have ht := (hTest _ hi).mpr h
        simp only [search,RayRank.binary,← show split = (count+1)/2 from rfl,ite_eq_left ht,ite_eq_left h]
        exact ih _ _ (by omega)
      · have ht := fun t => h ((hTest _ hi).mp t)
        simp only [search,RayRank.binary,← show split = (count+1)/2 from rfl,ite_eq_right ht,ite_eq_right h]
        exact ih _ _ (by omega)

private theorem search_steps (test : ℕ → Counted Bool) (hTest : ∀ i, (test i).steps ≤ 1179648)
    (fuel lo count : ℕ) : (search test fuel lo count).steps ≤ 1179680*fuel+4 := by
  induction fuel generalizing lo count with
  | zero => rfl
  | succ fuel ih =>
    cases count with
    | zero => simp [search]
    | succ count =>
      let split := (count+1)/2
      have hCmp := hTest (lo+split)
      change (test (lo+split)).steps + (if (test (lo+split)).out then
        search test fuel (lo+split+1) (count-split) else search test fuel lo split).steps+20 ≤ _
      split
      · have h := ih (lo+split+1) (count-split)
        omega
      · have h := ih lo split
        omega

private def searchFuel : ℕ → ℕ → Counted ℕ
  | 0, _ => ⟨1,4⟩
  | fuel+1, size =>
    if size ≤ 1 then ⟨1,4⟩
    else
      let tail := searchFuel fuel (size/2)
      ⟨tail.out+1,tail.steps+12⟩

private theorem searchFuel_spec (fuel size : ℕ) (hSize : size ≤ fuel) :
    (searchFuel fuel size).out = size.log2+1 ∧ (searchFuel fuel size).steps ≤ 12*(size.log2+1)+4 := by
  induction fuel generalizing size with
  | zero =>
    have he : size = 0 := by omega
    simp [searchFuel,he]
  | succ fuel ih =>
    by_cases hs : size ≤ 1
    · have he : size.log2 = 0 := by
        rw [Nat.log2_def,ite_eq_right (show ¬ 2 ≤ size by omega)]
      simp [searchFuel,hs,he]
    · obtain ⟨hOut,hSteps⟩ := ih (size/2) (by omega)
      have hLog : size.log2 = (size/2).log2+1 := by
        rw [Nat.log2_def,ite_eq_left (show 2 ≤ size by omega)]
      simp only [searchFuel,ite_eq_right hs,hLog,hOut,true_and]
      have htail : (searchFuel fuel (size/2)).steps + 12 ≤ 12 * ((size/2).log2 + 1 + 1) + 4 := by
        omega
      exact htail

def probe (d : Coordinates n) (tag : Bool) (query : Endpoints n)
    (table : Array (Endpoints n)) : Counted ℕ :=
  let fuel := searchFuel table.size table.size
  let result := search (atOrBelow d tag query table) fuel.out 0 table.size
  ⟨result.out,fuel.steps+result.steps⟩

theorem probe_out (d : Coordinates n) (tag : Bool) (query : Endpoints n) (table : Array (Endpoints n)) :
    (probe d tag query table).out = (RayRank.probe (table.map (decode d tag)) (decode d tag query)).out := by
  unfold probe RayRank.probe
  simp only [Array.size_map,(searchFuel_spec table.size table.size (Nat.le_refl _)).1]
  exact search_out _ _ _ table.size (atOrBelow_spec d tag query table) _ _ _ (by omega)

theorem probe_steps (d : Coordinates n) (tag : Bool) (query : Endpoints n) (table : Array (Endpoints n)) :
    (probe d tag query table).steps ≤ 1179692*(table.size.log2+1)+8 := by
  obtain ⟨hFuel,hFuelSteps⟩ := searchFuel_spec table.size table.size (Nat.le_refl _)
  have h := search_steps _ (atOrBelow_steps d tag query table) (table.size.log2+1) 0 table.size
  simp only [probe,hFuel]
  omega

def firstGap (d : Coordinates n) (tag : Bool) (query : Endpoints n)
    (table : Array (Endpoints n)) : Counted (Option Fraction) :=
  let loc := probe d tag query table
  match table[loc.out]? with
  | none => ⟨none,loc.steps+8⟩
  | some next =>
    let mid := (midpointExpr tag query next).run d.fraction
    ⟨some mid.out,loc.steps+mid.steps+12⟩

theorem firstGap_endpoints (d : Coordinates n) (tag : Bool) (query : Endpoints n)
    (table : Array (Endpoints n)) :
    (firstGap d tag query table).out = (table[(probe d tag query table).out]?).map
      (fun next => (midpointExpr tag query next).eval d.fraction) := by
  cases h : table[(probe d tag query table).out]? <;>
    simp only [firstGap, h, Option.map_none, Option.map_some, WordArithmetic.Expr.run_out]

theorem midpoint_registers (d : Coordinates n) (tag : Bool) (left right : Endpoints n) :
    OrdinaryWordCoverage.registers d.fraction (midpointExpr tag left right) ⊆
      OrdinaryWordCoverage.registers d.fraction (.markedX tag (some (left,right)) left.1 : Operand n).formula := by
  intro z hz
  change z ∈ OrdinaryWordCoverage.registers d.fraction
    (.sub (basePoint tag left.1).2 (.mul (midpointExpr tag left right) (basePoint tag left.1).1))
  simp only [OrdinaryWordCoverage.registers, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl hz))))

theorem firstGap_out (d : Coordinates n) (tag : Bool) (query : Endpoints n) (table : Array (Endpoints n)) :
    (firstGap d tag query table).out.map Fraction.value =
      (StartWindows.firstGap (table.map (decode d tag)) (decode d tag query)).out := by
  simp only [firstGap,StartWindows.firstGap,probe_out,Array.getElem?_map]
  cases table[(RayRank.probe (table.map (decode d tag)) (decode d tag query)).out]? with
  | none => rfl
  | some next =>
    simp only [Option.map_some,Option.some.injEq,WordArithmetic.Expr.run_out]
    change (midpointExpr tag query next).value d = (decode d tag query+decode d tag next)/2
    rw [midpointExpr_value]
    simp only [decode,slopeExpr_value]

theorem firstGap_steps (d : Coordinates n) (tag : Bool) (query : Endpoints n) (table : Array (Endpoints n)) :
    (firstGap d tag query table).steps ≤ 1179692*(table.size.log2+1)+1040 := by
  have hProbe := probe_steps d tag query table
  cases he : table[(probe d tag query table).out]? with
  | none => simp only [firstGap,he]; omega
  | some next =>
    have hMid : ((midpointExpr tag query next).run d.fraction).steps ≤ 1008 := by
      rw [WordArithmetic.Expr.run_steps]
      cases tag <;> simp [midpointExpr, slopeExpr, basePoint, fixedPoint, shearFactor, WordArithmetic.Expr.operations]
    simp only [firstGap,he]
    omega

theorem firstGap_originals {P : Input n} (d : Coordinates n) (hd : d.Realizes P)
    (R : ShortWordBridge.PreparedRank P) (tag : Bool) (e : ChainReplacement.Edge n) :
    (firstGap d tag (ShortWordBridge.originEdge R e) (OrdinaryPairTable.originals d R tag).out).out.map Fraction.value =
      (StartWindows.firstGap (OrdinaryWordCoverage.actualTables R.input tag)
        (Directions.edgeSlope (StartWindows.inRun R.input tag) e)).out := by
  rw [firstGap_out,OrdinaryPairTable.originals_decodes d hd]
  change (StartWindows.firstGap _ ((slopeExpr (basePoint tag (R.origin e.1))
    (basePoint tag (R.origin e.2))).value d)).out = _
  rw [ShortWordBridge.baseSlope_ranked P R d hd]
  rfl

theorem firstGap_originals_steps {P : Input n} (d : Coordinates n) (hd : d.Realizes P)
    (R : ShortWordBridge.PreparedRank P) (tag : Bool) (e : ChainReplacement.Edge n) :
    (firstGap d tag (ShortWordBridge.originEdge R e) (OrdinaryPairTable.originals d R tag).out).steps ≤
      1179692*(2*StartWindows.wordBits n+1)+1040 := by
  let table := (OrdinaryPairTable.originals d R tag).out
  let b := StartWindows.wordBits n
  have hCard : table.size ≤ n^2 := by
    change (OrdinaryPairTable.originals d R tag).out.size ≤ _
    rw [OrdinaryPairTable.originals_size d hd]
    exact CrossingBound.pairSlopes_card_le _
  have hn : n ≤ 2^b := (by omega : n ≤ 2*n).trans (StartWindows.wordBits_bound n)
  have hPow : table.size ≤ 2^(2*b) := by
    rw [Nat.mul_comm 2 b,Nat.pow_mul]
    exact hCard.trans (Nat.pow_le_pow_left hn 2)
  have hLog : table.size.log2+1 ≤ 2*b+1 := by
    by_cases hz : table.size = 0
    · simp [hz]
    · have hlt : table.size < 2^(2*b+1) := by
        rw [Nat.pow_succ]
        have hp : 0 < 2^(2*b) := Nat.two_pow_pos _
        omega
      have h := (Nat.log2_lt hz).mpr hlt
      omega
  exact (firstGap_steps d tag (ShortWordBridge.originEdge R e) table).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hLog) _)

end ConvexLean.OrdinaryEndpointProbe
