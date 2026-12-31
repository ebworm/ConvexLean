import ConvexLean.RayOracle
import ConvexLean.Cost
import Mathlib.Data.Finset.Sort

/-! Counted binary root-rank search for ray table queries. -/
noncomputable section
namespace ConvexLean.RayRank

open RayOracle (rank Table AnswerSpec)

def binary (read : ℕ → ℝ) (lam : ℝ) : ℕ → ℕ → ℕ → Cost.Counted ℕ
  | 0, lo, _ => ⟨lo, 0⟩
  | _ + 1, lo, 0 => ⟨lo, 0⟩
  | fuel + 1, lo, count + 1 =>
    let split := (count + 1) / 2
    let next :=
      if read (lo + split) ≤ lam then binary read lam fuel (lo + split + 1) (count - split)
      else binary read lam fuel lo split
    ⟨next.out, next.steps + 1⟩

theorem binary_steps_le (read : ℕ → ℝ) (lam : ℝ) (fuel lo count : ℕ) :
    (binary read lam fuel lo count).steps ≤ fuel := by
  induction fuel generalizing lo count with
  | zero => simp [binary]
  | succ fuel ih =>
    cases count with
    | zero => simp [binary]
    | succ count =>
      by_cases h : read (lo + (count + 1) / 2) ≤ lam
      · simp only [binary, ite_eq_left h]
        exact Nat.succ_le_succ (ih _ _)
      · simp only [binary, ite_eq_right h]
        exact Nat.succ_le_succ (ih _ _)

theorem binary_out (read : ℕ → ℝ) (lam : ℝ) (fuel lo count boundary : ℕ)
    (hSize : count < 2 ^ fuel) (hLo : lo ≤ boundary) (hHi : boundary ≤ lo + count)
    (hPart : ∀ i, lo ≤ i → i < lo + count → (read i ≤ lam ↔ i < boundary)) :
    (binary read lam fuel lo count).out = boundary := by
  induction fuel generalizing lo count with
  | zero =>
    simp only [Nat.pow_zero] at hSize
    simp only [binary]
    omega
  | succ fuel ih =>
    cases count with
    | zero =>
      simp only [binary]
      omega
    | succ count =>
      let split := (count + 1) / 2
      have hSplit : lo + split < lo + (count + 1) := by dsimp [split]; omega
      have hBelow : split < 2 ^ fuel := by
        rw [Nat.pow_succ] at hSize
        exact (Nat.div_lt_iff_lt_mul (by decide)).mpr hSize
      have hRemain : count - split < 2 ^ fuel := by
        dsimp [split] at *
        omega
      have hl := hPart (lo + split) (Nat.le_add_right ..) hSplit
      by_cases h : read (lo + split) ≤ lam
      · have hBound := hl.mp h
        have hIH := ih (lo := lo + split + 1) (count := count - split) hRemain
          (by omega) (by dsimp [split] at *; omega)
          (fun i hi₁ hi₂ => hPart i (by omega) (by dsimp [split] at *; omega))
        change (binary read lam (fuel + 1) lo (count + 1)).out = boundary
        rw [binary]
        change (if read (lo + split) ≤ lam then
          binary read lam fuel (lo + split + 1) (count - split)
          else binary read lam fuel lo split).out = boundary
        rw [ite_eq_left h]
        exact hIH
      · have hBound := le_of_not_gt (mt hl.mpr h)
        have hIH := ih (lo := lo) (count := split) hBelow hLo hBound
          (fun i hi₁ hi₂ => hPart i hi₁ (hi₂.trans hSplit))
        change (binary read lam (fuel + 1) lo (count + 1)).out = boundary
        rw [binary]
        change (if read (lo + split) ≤ lam then
          binary read lam fuel (lo + split + 1) (count - split)
          else binary read lam fuel lo split).out = boundary
        rw [ite_eq_right h]
        exact hIH

theorem sorted_getElem_le_iff {xs : List ℝ} (hSorted : xs.Pairwise (· ≤ ·)) (lam : ℝ)
    {i : ℕ} (hi : i < xs.length) :
    xs[i] ≤ lam ↔ i < (xs.filter (fun z => decide (z ≤ lam))).length := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    obtain ⟨hHead, hTail⟩ := List.pairwise_cons.mp hSorted
    by_cases h : a ≤ lam
    · cases i with
      | zero => simp [h]
      | succ i =>
        have hi' : i < as.length := by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hi
        simpa [h] using ih hTail hi'
    · have hAbove (x : ℝ) (hx : x ∈ a :: as) : lam < x := by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact lt_of_not_ge h
        · exact (lt_of_not_ge h).trans_le (hHead x hx)
      have he : ((a :: as).filter (fun z => decide (z ≤ lam))) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx
        simp only [decide_eq_true_eq]
        exact (hAbove x hx).not_ge
      simp [he, (hAbove _ (List.getElem_mem hi)).not_ge]

/-- Store the sorted unique event abscissae once during preprocessing. -/
def sortedMarks (marks : Finset ℝ) : Array ℝ :=
  (marks.sort (· ≤ ·)).toArray

@[simp] theorem sortedMarks_size (marks : Finset ℝ) : (sortedMarks marks).size = marks.card := by
  simp [sortedMarks]

private theorem sortedMarks_le_iff (marks : Finset ℝ) (lam : ℝ)
    {i : ℕ} (hi : i < (sortedMarks marks).size) :
    (sortedMarks marks).getD i 0 ≤ lam ↔ i < rank marks lam := by
  let xs := marks.sort (· ≤ ·)
  have hSorted : xs.Pairwise (· ≤ ·) := marks.pairwise_sort (· ≤ ·)
  have hLength : ((xs.filter (fun z => decide (z ≤ lam))).length) = rank marks lam := by
    have hDup : (xs.filter (fun z => decide (z ≤ lam))).Nodup :=
      (marks.sort_nodup (· ≤ ·)).sublist List.filter_sublist
    rw [← List.toFinset_card_of_nodup hDup, ← List.filter_toFinset, Finset.sort_toFinset]
    rfl
  rw [← Array.getElem_eq_getD (h := hi), ← hLength]
  exact sorted_getElem_le_iff hSorted lam (by simpa [sortedMarks, xs] using hi)

def probe (marks : Array ℝ) (lam : ℝ) : Cost.Counted ℕ :=
  binary (fun i => marks.getD i 0) lam (marks.size.log2 + 1) 0 marks.size

theorem probe_out (marks : Finset ℝ) (lam : ℝ) :
    (probe (sortedMarks marks) lam).out = rank marks lam := by
  apply binary_out
  · exact Nat.lt_log2_self
  · exact Nat.zero_le _
  · simpa using RayOracle.rank_le_card marks lam
  · intro i _ hi
    exact sortedMarks_le_iff marks lam (by simpa using hi)

theorem probe_steps_le (marks : Array ℝ) (lam : ℝ) :
    (probe marks lam).steps ≤ marks.size.log2 + 1 :=
  binary_steps_le _ _ _ _ _

variable {V : Type*} [LinearOrder V]

structure Prepared (T : RaySearch.Terrain V) (J : Finset V) where
  table : Table V
  rootMarks : Array ℝ
  vertices_eq : table.vertices = J
  valid : table.Valid T
  rootMarks_eq : rootMarks = sortedMarks table.marks

def Prepared.ofTable (T : RaySearch.Terrain V) (t : Table V) (h : t.Valid T) :
    Prepared T t.vertices :=
  ⟨t, sortedMarks t.marks, rfl, h, rfl⟩

/-- A binary comparison probe and a table visit have fixed word and
    real-register charges. The array of root events is prepared once. -/
def query {T : RaySearch.Terrain V} {J : Finset V} (b : Prepared T J) (r : RaySearch.Ray) :
    Cost.Counted (Option V) :=
  let located := probe b.rootMarks r.slope
  let hit := RayOracle.descend T r b.table located.out
  ⟨hit.answer, 8 * located.steps + 24 * hit.visits⟩

theorem query_correct {T : RaySearch.Terrain V} {J : Finset V} (b : Prepared T J) (r : RaySearch.Ray) :
    AnswerSpec T r J (query b r).out := by
  change AnswerSpec T r J (RayOracle.descend T r b.table (probe b.rootMarks r.slope).out).answer
  rw [b.rootMarks_eq, probe_out]
  have h := RayOracle.descend_correct T r b.table b.valid
  rw [b.vertices_eq] at h
  exact h

theorem query_steps_le {T : RaySearch.Terrain V} {J : Finset V} (b : Prepared T J) (r : RaySearch.Ray)
    (d : ℕ) (hMarks : b.rootMarks.size ≤ 2 ^ d) (hDepth : b.table.depth ≤ d) :
    (query b r).steps ≤ 32 * (d + 1) := by
  have hLog : b.rootMarks.size.log2 ≤ d := by
    by_cases hz : b.rootMarks.size = 0
    · simp [hz]
    · apply Nat.le_of_lt_succ
      apply (Nat.log2_lt hz).mpr
      have hp : 0 < (2 : ℕ) ^ d := Nat.pow_pos (by decide)
      exact hMarks.trans_lt (by rw [Nat.pow_succ]; omega)
  have hProbe := probe_steps_le b.rootMarks r.slope
  have hDescend := RayOracle.descend_visits_le T r b.table (probe b.rootMarks r.slope).out
  change 8 * (probe b.rootMarks r.slope).steps +
    24 * (RayOracle.descend T r b.table (probe b.rootMarks r.slope).out).visits ≤ _
  omega

def blockOracle (T : RaySearch.Terrain V) (tables : ∀ J, Prepared T J) :
    RayBatch.BlockOracle (fun r : RaySearch.Ray => fun v => r.Hits (T.pt v)) where
  query r J := (query (tables J) r).out
  found := by
    intro r J v h
    have hc := query_correct (tables J) r
    rw [h] at hc
    exact hc
  missed := by
    intro r J h
    have hc := query_correct (tables J) r
    rw [h] at hc
    exact hc

/-- A batch block keeps its already-prepared table together with the
    vertices represented by that table. -/
structure QueuedBlock (T : RaySearch.Terrain V) where
  members : Finset V
  prepared : Prepared T members

def queuedProbe (T : RaySearch.Terrain V) (r : RaySearch.Ray) (b : QueuedBlock T) :
    Cost.Counted (Option V) :=
  query b.prepared r

private theorem probe_agrees {T : RaySearch.Terrain V} (r : RaySearch.Ray) (b : QueuedBlock T)
    (o : RayBatch.BlockOracle (fun r v => r.Hits (T.pt v))) :
    (queuedProbe T r b).out = o.query r b.members := by
  have hc := query_correct b.prepared r
  change AnswerSpec T r b.members (queuedProbe T r b).out at hc
  cases hActual : (queuedProbe T r b).out with
  | none =>
    rw [hActual] at hc
    cases hRef : o.query r b.members with
    | none => rfl
    | some v =>
      have hv := o.found hRef
      exact (hc v hv.1 hv.2.1).elim
  | some u =>
    rw [hActual] at hc
    cases hRef : o.query r b.members with
    | none => exact (o.missed hRef u hc.1 hc.2.1).elim
    | some v =>
      have hv := o.found hRef
      exact congrArg some ((hc.2.2 v hv.1 hv.2.1).antisymm (hv.2.2 u hc.1 hc.2.1))

private theorem dyadic_charge_le (sExp m : ℕ) (hPositive : 0 < m) (hTarget : m ≤ 2 ^ sExp) :
    (32 * (sExp - m.log2 + 1) + 8) * (2 * m - 1) + 4 ≤
      148 * (m * (1 + (2 ^ sExp / m).log2)) := by
  let d := sExp - m.log2
  let ratio := (2 ^ sExp / m).log2
  have hd : d ≤ ratio + 1 := RayBatch.dyadic_subblock_depth_le sExp m hPositive hTarget
  have hFee : 32 * (d + 1) + 8 ≤ 72 * (1 + ratio) := by omega
  have hProd := Nat.mul_le_mul hFee (show 2 * m - 1 ≤ 2 * m by omega)
  have hProdEq : (72 * (1 + ratio)) * (2 * m) = 144 * (m * (1 + ratio)) := by ring
  rw [hProdEq] at hProd
  have hFactor : 0 < m * (1 + ratio) := Nat.mul_pos hPositive (by omega)
  change (32 * (d + 1) + 8) * (2 * m - 1) + 4 ≤ 148 * (m * (1 + ratio))
  omega

theorem queued_batch_correct_and_steps (T : RaySearch.Terrain V) (sExp : ℕ)
    {qs : List RaySearch.Ray} {bs : List (QueuedBlock T)} {vs : List V}
    (hPositive : 0 < qs.length) (hTarget : qs.length ≤ 2 ^ sExp)
    (hBlockCount : bs.length = 2 ^ qs.length.log2)
    (hOrdered : RayBatch.Ordered (bs.map QueuedBlock.members))
    (hMatches : RayBatch.Matches (fun r v => r.Hits (T.pt v)) (bs.map QueuedBlock.members) qs vs)
    (hMono : vs.Pairwise (· ≤ ·))
    (hMarks : ∀ b ∈ bs, b.prepared.rootMarks.size ≤ 2 ^ (sExp - qs.length.log2))
    (hDepth : ∀ b ∈ bs, b.prepared.table.depth ≤ sExp - qs.length.log2) :
    (RayBatch.charged (queuedProbe T) qs bs).out = some vs ∧
      (RayBatch.charged (queuedProbe T) qs bs).steps ≤
        148 * (qs.length * (1 + (2 ^ sExp / qs.length).log2)) := by
  let reference := RayBatch.exactOracle (fun r : RaySearch.Ray => fun v => r.Hits (T.pt v))
  have hBoundBlocks : bs.length ≤ qs.length := by
    rw [hBlockCount]
    exact (RayBatch.dyadic_block_count qs.length hPositive).2
  have hBudget : ∀ r ∈ qs, ∀ b ∈ bs, (queuedProbe T r b).steps ≤
      32 * (sExp - qs.length.log2 + 1) := fun r _ b hb =>
    query_steps_le b.prepared r _ (hMarks b hb) (hDepth b hb)
  obtain ⟨hOut, hCost⟩ := RayBatch.charged_on_prepared_correct_and_bound QueuedBlock.members
    (queuedProbe T) reference (fun r _ b _ => probe_agrees r b reference)
    hOrdered hMatches hMono hBudget hBoundBlocks
  exact ⟨hOut, hCost.trans (dyadic_charge_le sExp qs.length hPositive hTarget)⟩
/-- Once the dyadic blocks' tables are available, ordered first hits have
    the charged batch bound of Lemma 4.1. Here the target length is
    `2^sExp`, and the block capacity is `2^(sExp - qs.length.log2)`. -/
theorem dyadic_batch_correct_and_steps (T : RaySearch.Terrain V) (tables : ∀ J, Prepared T J)
    (sExp : ℕ) {qs : List RaySearch.Ray} {bs : List (Finset V)} {vs : List V}
    (hPositive : 0 < qs.length) (hTarget : qs.length ≤ 2 ^ sExp)
    (hBlockCount : bs.length = 2 ^ qs.length.log2)
    (hOrdered : RayBatch.Ordered bs)
    (hMatches : RayBatch.Matches (fun r v => r.Hits (T.pt v)) bs qs vs)
    (hMono : vs.Pairwise (· ≤ ·))
    (hMarks : ∀ b ∈ bs, (tables b).rootMarks.size ≤ 2 ^ (sExp - qs.length.log2))
    (hDepth : ∀ b ∈ bs, (tables b).table.depth ≤ sExp - qs.length.log2) :
    (RayBatch.charged (fun r b => query (tables b) r) qs bs).out = some vs ∧
      (RayBatch.charged (fun r b => query (tables b) r) qs bs).steps ≤
        148 * (qs.length * (1 + (2 ^ sExp / qs.length).log2)) := by
  let d := sExp - qs.length.log2
  have hBoundBlocks : bs.length ≤ qs.length := by
    rw [hBlockCount]
    exact (RayBatch.dyadic_block_count qs.length hPositive).2
  have hBudget : ∀ r ∈ qs, ∀ b ∈ bs, (query (tables b) r).steps ≤ 32 * (d + 1) :=
    fun r _ b hb => query_steps_le (tables b) r d (hMarks b hb) (hDepth b hb)
  obtain ⟨hOut, hCost⟩ := RayBatch.charged_correct_and_bound _
    (blockOracle T tables) (fun _ _ => rfl) hOrdered hMatches hMono hBudget hBoundBlocks
  exact ⟨hOut, hCost.trans (dyadic_charge_le sExp qs.length hPositive hTarget)⟩

end ConvexLean.RayRank
