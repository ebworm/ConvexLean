import ConvexLean.CutBuckets
import ConvexLean.CutGraphSchedule
import ConvexLean.VisibilityCounts

/-! The stable event schedule for counting visible predecessors in a cut.
    Each left key is inserted at its first across neighbor. At position `y`
    all insertions precede the optional query from `first y` through `g y`. -/

namespace ConvexLean.CutSchedule.VisibleArrays

open Cost (Counted)
open scoped BigOperators

def start (A : Arrays) (x : ℕ) : Option Operation := do
  let y ← A.f x
  if y < A.side then some (.write y x true) else none

def starts (A : Arrays) : List Operation := (List.range A.side).filterMap (start A)

theorem starts_length_le (A : Arrays) : (starts A).length ≤ A.side := by
  simpa [starts] using List.length_filterMap_le (start A) (List.range A.side)

theorem starts_mem {A : Arrays} {op : Operation} : op ∈ starts A ↔
    ∃ x < A.side, ∃ y < A.side, A.f x = some y ∧ op = .write y x true := by
  rw [starts, List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, he⟩
    cases hf : A.f x with
    | none => simp [start, hf] at he
    | some y =>
      by_cases hy : y < A.side
      · exact ⟨x, List.mem_range.mp hx, y, hy, hf, by simpa [start, hf, hy] using he.symm⟩
      · simp [start, hf, hy] at he
  · rintro ⟨x, hx, y, hy, hf, rfl⟩
    exact ⟨x, List.mem_range.mpr hx, by simp [start, hf, hy]⟩

def buckets (A : Arrays) : Counted (Array (List Operation)) :=
  bucket A.side Operation.position (starts A)

def writes (A : Arrays) (y : ℕ) : List Operation := (buckets A).out.getD y []

theorem writes_out (A : Arrays) {y : ℕ} (hy : y < A.side) :
    writes A y = (starts A).filter fun q => decide (q.position = y) := bucket_get _ _ _ hy

theorem writes_mem {A : Arrays} {y : ℕ} (hy : y < A.side) {op : Operation} :
    op ∈ writes A y ↔ ∃ x < A.side, A.f x = some y ∧ op = .write y x true := by
  rw [writes_out A hy, List.mem_filter, starts_mem, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨x, hx, t, _, hf, rfl⟩, hEq⟩
    change t = y at hEq
    subst t
    exact ⟨x, hx, hf, rfl⟩
  · rintro ⟨x, hx, hf, rfl⟩
    exact ⟨⟨x, hx, y, hy, hf, rfl⟩, rfl⟩

def query (A : Arrays) (first : ℕ → ℕ) (y : ℕ) : Option Operation := do
  let hi ← A.g y
  if first y ≤ hi ∧ hi < A.side then some (.query y (first y) (hi + 1)) else none

theorem query_eq_some {A : Arrays} {first : ℕ → ℕ} {y : ℕ} {op : Operation} :
    query A first y = some op ↔
      ∃ hi, A.g y = some hi ∧ first y ≤ hi ∧ hi < A.side ∧ op = .query y (first y) (hi + 1) := by
  cases hg : A.g y with
  | none => simp [query, hg]
  | some hi =>
    by_cases h : first y ≤ hi ∧ hi < A.side
    · simp [query, hg, h, eq_comm]
    · simp [query, hg, h]
      exact fun hlo hhi => (h ⟨hlo, hhi⟩).elim

def row (A : Arrays) (first : ℕ → ℕ) (y : ℕ) (ops : List Operation) : List Operation :=
  ops ++ (query A first y).toList

def program (A : Arrays) (first : ℕ → ℕ) : Counted (List Operation) :=
  let rows := buckets A
  ⟨(List.ofFn fun y : Fin A.side => row A first y.val (rows.out.getD y.val [])).flatten,
    rows.steps + 32 * A.side + 12 * (starts A).length + 8⟩

theorem program_steps_le (A : Arrays) (first : ℕ → ℕ) :
    (program A first).steps ≤ 60 * A.side + 12 := by
  have hLen := starts_length_le A
  simp only [program, buckets, bucket, scatter_steps]
  omega

theorem program_length_le (A : Arrays) (first : ℕ → ℕ) :
    (program A first).out.length ≤ 2 * A.side := by
  have hBound (op : Operation) (ho : op ∈ starts A) : op.position < A.side := by
    obtain ⟨x, _, y, hy, _, rfl⟩ := starts_mem.mp ho
    exact hy
  have hCount := (arrange_perm A.side Operation.position (starts A) hBound).length_eq
  rw [arrange_out, List.length_flatten, List.map_ofFn, List.sum_ofFn] at hCount
  simp only [Function.comp_apply] at hCount
  change (List.ofFn fun y : Fin A.side => row A first y.val (writes A y.val)).flatten.length ≤ _
  rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
  calc
    _ ≤ ∑ y : Fin A.side, (((starts A).filter fun q => decide (q.position = y.val)).length + 1) := by
      apply Finset.sum_le_sum
      intro y _
      change (row A first y.val (writes A y.val)).length ≤ _
      rw [row, List.length_append, writes_out A y.isLt]
      apply Nat.add_le_add_left
      cases query A first y.val <;> simp
    _ = (starts A).length + A.side := by simp [Finset.sum_add_distrib, hCount]
    _ ≤ _ := by have hLen := starts_length_le A; omega

theorem program_mem {A : Arrays} {first : ℕ → ℕ} {op : Operation} :
    op ∈ (program A first).out ↔ ∃ y < A.side,
      (∃ x < A.side, A.f x = some y ∧ op = .write y x true) ∨ query A first y = some op := by
  change op ∈ (List.ofFn fun y : Fin A.side => row A first y.val (writes A y.val)).flatten ↔ _
  rw [List.mem_flatten]
  constructor
  · rintro ⟨r, hr, ho⟩
    obtain ⟨y, rfl⟩ := List.mem_ofFn.mp hr
    exact ⟨y.val, y.isLt, by simpa only [row, List.mem_append, writes_mem y.isLt, Option.mem_toList] using ho⟩
  · rintro ⟨y, hy, ho⟩
    exact ⟨_, List.mem_ofFn.mpr ⟨⟨y, hy⟩, rfl⟩,
      by simpa only [row, List.mem_append, writes_mem hy, Option.mem_toList] using ho⟩

theorem program_write_iff {A : Arrays} {first : ℕ → ℕ} {y x : ℕ} {initial : Bool} :
    Operation.write y x initial ∈ (program A first).out ↔
      initial = true ∧ y < A.side ∧ x < A.side ∧ A.f x = some y := by
  rw [program_mem]
  constructor
  · rintro ⟨t, ht, (⟨z, hz, hf, he⟩ | hq)⟩
    · cases he
      exact ⟨rfl, ht, hz, hf⟩
    · obtain ⟨_, _, _, _, h⟩ := query_eq_some.mp hq
      cases h
  · rintro ⟨rfl, hy, hx, hf⟩
    exact ⟨y, hy, Or.inl ⟨x, hx, hf, rfl⟩⟩

theorem program_query_iff {A : Arrays} {first : ℕ → ℕ} {y lo hi : ℕ} :
    Operation.query y lo hi ∈ (program A first).out ↔
      y < A.side ∧ first y = lo ∧ ∃ z, A.g y = some z ∧ lo ≤ z ∧ z < A.side ∧ hi = z + 1 := by
  rw [program_mem]
  constructor
  · rintro ⟨t, ht, (⟨_, _, _, h⟩ | hq)⟩
    · cases h
    · obtain ⟨z, hg, hlo, hz, h⟩ := query_eq_some.mp hq
      cases h
      exact ⟨ht, rfl, z, hg, hlo, hz, rfl⟩
  · rintro ⟨hy, rfl, z, hg, hlo, hz, rfl⟩
    exact ⟨y, hy, Or.inr (query_eq_some.mpr ⟨z, hg, hlo, hz, rfl⟩)⟩

theorem program_positions (A : Arrays) (first : ℕ → ℕ) :
    (program A first).out.Pairwise (fun q r => q.position ≤ r.position) := by
  have hPos (y : Fin A.side) {q : Operation} (hq : q ∈ row A first y.val (writes A y.val)) :
      q.position = y.val := by
    rw [row, List.mem_append, writes_mem y.isLt, Option.mem_toList] at hq
    rcases hq with ⟨x, _, _, rfl⟩ | hq
    · rfl
    · obtain ⟨hi, _, _, _, rfl⟩ := query_eq_some.mp hq
      rfl
  change (List.ofFn fun y : Fin A.side => row A first y.val (writes A y.val)).flatten.Pairwise _
  rw [List.pairwise_flatten]
  constructor
  · intro r hr
    obtain ⟨y, rfl⟩ := List.mem_ofFn.mp hr
    apply List.pairwise_of_forall_mem_list
    intro q hq r hr
    rw [hPos y hq, hPos y hr]
  · rw [List.pairwise_ofFn]
    intro a b hab q hq r hr
    rw [hPos a hq, hPos b hr]
    exact hab.le

/-- The active numeric keys in the prescribed range after processing row `y`. -/
def liveKeys (A : Arrays) (first : ℕ → ℕ) (y : ℕ) : Finset ℕ :=
  (Finset.range A.side).filter fun x =>
    ((A.f x).isSome && decide ((A.f x).getD 0 ≤ y) && decide (first y ≤ x) &&
      (A.g y).isSome && decide (x ≤ (A.g y).getD 0)) = true

theorem mem_liveKeys {A : Arrays} {first : ℕ → ℕ} {x y : ℕ} :
    x ∈ liveKeys A first y ↔ x < A.side ∧ first y ≤ x ∧
      (∃ f ≤ y, A.f x = some f) ∧ ∃ g, A.g y = some g ∧ x ≤ g := by
  cases hf : A.f x <;> cases hg : A.g y <;> simp [liveKeys, hf, hg, and_assoc, and_comm]

theorem liveKeys_eq_suffixKeys {A : Arrays} {G : OrderedGraph ℕ} (hX : G.Capped)
    (hA : Models G A) (hG : ∀ y x, A.g y = some x → x < A.side)
    (first : ℕ → ℕ) {y : ℕ} (hy : y < A.side) :
    liveKeys A first y = G.suffixKeys (graphCut A.side) (first y) (A.side + y) := by
  classical
  have hyG := graphCut_right.mpr hy
  ext x
  rw [mem_liveKeys, G.mem_suffixKeys hX hyG, graphCut_left]
  constructor
  · rintro ⟨hx, hLo, ⟨f, hf, hFirst⟩, g, hLast, hg⟩
    refine ⟨hx, hLo, (G.cut_adj_iff hX _ (graphCut_left.mpr hx) hyG).mpr ⟨?_, ?_⟩⟩
    · rw [(hA.first hx (hf.trans_lt hy)).mp hFirst]
      exact WithTop.coe_le_coe.mpr (Nat.add_le_add_left hf _)
    · rw [(hA.last (hG y g hLast) hy).mp hLast]
      exact WithBot.coe_le_coe.mpr hg
  · rintro ⟨hx, hLo, hEdge⟩
    have hLeft := graphCut_left.mpr hx
    have hFirst := G.firstAcross_le hyG hEdge
    have hLast := G.le_lastAcross hLeft hEdge
    have hF : G.firstAcross (graphCut A.side) x ≠ ⊤ := by
      intro e
      rw [e] at hFirst
      exact WithTop.not_top_le_coe _ hFirst
    have hL : G.lastAcross (graphCut A.side) (A.side + y) ≠ ⊥ := by
      intro e
      rw [e] at hLast
      exact WithBot.not_coe_le_bot _ hLast
    obtain ⟨f, hf⟩ := WithTop.ne_top_iff_exists.mp hF
    obtain ⟨g, hg⟩ := WithBot.ne_bot_iff_exists.mp hL
    obtain ⟨j, hj, rfl⟩ := graphCut_right_coord ((G.firstAcross_mem hf.symm).1)
    have hgB : g < A.side := graphCut_left.mp ((G.lastAcross_mem hg.symm).1)
    refine ⟨hx, hLo, ⟨j, ?_, (hA.first hx hj).mpr hf.symm⟩, g,
      (hA.last hgB hy).mpr hg.symm, WithBot.coe_le_coe.mp (hg ▸ hLast)⟩
    have hLe : A.side + j ≤ A.side + y := WithTop.coe_le_coe.mp (hf ▸ hFirst)
    omega

end ConvexLean.CutSchedule.VisibleArrays
