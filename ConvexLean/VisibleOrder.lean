import ConvexLean.VisibleSweep

/-! Chronological order of the concrete suffix sweep, including ascending
    left keys tied at an insertion time and the query at the end of a row. -/

namespace ConvexLean.CutSchedule.VisibleOrder

open VisibleArrays

def Within : Operation → Operation → Prop
  | .write _ x _, .write _ z _ => x < z
  | .write .., .query .. => True
  | _, _ => False

def Before (a b : Operation) : Prop :=
  a.position < b.position ∨ a.position = b.position ∧ Within a b

theorem Before.asymm {a b : Operation} (h : Before a b) : ¬ Before b a := by
  intro h'
  rcases h with h | ⟨hP, hW⟩
  · rcases h' with h' | ⟨hE, _⟩ <;> omega
  · rcases h' with h' | ⟨_, hW'⟩
    · omega
    · cases a <;> cases b <;> simp_all [Within]
      omega

theorem Before.ne {a b : Operation} (h : Before a b) : a ≠ b := by
  intro he
  subst b
  exact h.asymm h

private theorem start_shape {A : Arrays} {x : ℕ} {op : Operation} (h : start A x = some op) :
    ∃ y, op = .write y x true := by
  cases hf : A.f x with
  | none => simp [start, hf] at h
  | some y =>
    by_cases hy : y < A.side
    · exact ⟨y, by simpa [start, hf, hy] using h.symm⟩
    · simp [start, hf, hy] at h

theorem writes_sorted (A : Arrays) {y : ℕ} (hy : y < A.side) : (writes A y).Pairwise Within := by
  rw [writes_out A hy]
  apply List.Pairwise.filter
  unfold starts
  apply List.pairwise_filterMap.mpr
  apply List.pairwise_lt_range.imp
  intro x z h x' hx z' hz
  obtain ⟨_, rfl⟩ := start_shape hx
  obtain ⟨_, rfl⟩ := start_shape hz
  exact h

private theorem row_pos (A : Arrays) (first : ℕ → ℕ) (y : Fin A.side) {op : Operation}
    (h : op ∈ VisibleArrays.row A first y (writes A y)) : op.position = y := by
  rw [VisibleArrays.row, List.mem_append, writes_mem y.isLt, Option.mem_toList] at h
  rcases h with ⟨_, _, _, rfl⟩ | h
  · rfl
  · obtain ⟨_, _, _, _, rfl⟩ := query_eq_some.mp h
    rfl

theorem program_before (A : Arrays) (first : ℕ → ℕ) :
    (VisibleArrays.program A first).out.Pairwise Before := by
  change (List.ofFn fun y : Fin A.side => VisibleArrays.row A first y (writes A y)).flatten.Pairwise _
  rw [List.pairwise_flatten]
  constructor
  · intro rs hrs
    obtain ⟨y, rfl⟩ := List.mem_ofFn.mp hrs
    unfold VisibleArrays.row
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · apply (writes_sorted A y.isLt).imp_of_mem
      intro a b ha hb hW
      obtain ⟨_, _, _, rfl⟩ := (writes_mem y.isLt).mp ha
      obtain ⟨_, _, _, rfl⟩ := (writes_mem y.isLt).mp hb
      exact Or.inr ⟨rfl, hW⟩
    · cases query A first y.val <;> simp
    · intro a ha b hb
      obtain ⟨_, _, _, rfl⟩ := (writes_mem y.isLt).mp ha
      obtain ⟨_, _, _, _, rfl⟩ := query_eq_some.mp (Option.mem_toList.mp hb)
      exact Or.inr ⟨rfl, trivial⟩
  · rw [List.pairwise_ofFn]
    intro a b hab x hx z hz
    refine Or.inl ?_
    rw [row_pos A first a hx, row_pos A first b hz]
    exact hab

def time (A : Arrays) (first : ℕ → ℕ) (op : Operation) : ℕ :=
  (VisibleArrays.program A first).out.idxOf op

theorem time_lt_length {A : Arrays} {first : ℕ → ℕ} {op : Operation}
    (h : op ∈ (VisibleArrays.program A first).out) : time A first op < (VisibleArrays.program A first).out.length :=
  List.idxOf_lt_length_of_mem h

theorem time_getElem {A : Arrays} {first : ℕ → ℕ} {op : Operation}
    (h : op ∈ (VisibleArrays.program A first).out) : (VisibleArrays.program A first).out[time A first op]? = some op :=
  List.getElem?_idxOf h

theorem program_nodup (A : Arrays) (first : ℕ → ℕ) : (VisibleArrays.program A first).out.Nodup :=
  (program_before A first).imp Before.ne

theorem mem_marks {A : Arrays} {first : ℕ → ℕ} {a : OccupiedCells.Mark} :
    a ∈ VisibleSweep.marks A first ↔ ∃ op ∈ (VisibleArrays.program A first).out,
      a.1 = time A first op ∧ a.2 ∈ OfflineTimeTree.keysAt (some op) := by
  let ops := (VisibleArrays.program A first).out
  have hFits := (VisibleArrays.program_length_le A first).trans
    ((by omega : 2 * A.side ≤ 6 * A.side).trans (OfflineTimeTree.padHeight_fits A.side))
  change a ∈ (List.range (2 ^ VisibleSweep.height A)).flatMap
    (fun i => (OfflineTimeTree.keysAt (ops.toArray[0+i]?)).map fun k => (i,k)) ↔ _
  simp only [Nat.zero_add, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨i, _, k, hk, rfl⟩
    cases he : ops[i]? with
    | none => simp [he, OfflineTimeTree.keysAt] at hk
    | some op =>
      have hi : i < ops.length := (List.getElem?_eq_some_iff.mp he).choose
      have hGet : ops[i]'hi = op := (List.getElem?_eq_some_iff.mp he).choose_spec
      have hMem : op ∈ ops := hGet ▸ List.getElem_mem hi
      have ht : time A first op = i := hGet ▸ (program_nodup A first).idxOf_getElem i hi
      exact ⟨op, hMem, ht.symm, by simpa only [List.getElem?_toArray, he] using hk⟩
  · rintro ⟨op, ho, he, hk⟩
    refine ⟨time A first op, (time_lt_length ho).trans_le hFits, a.2, ?_, Prod.ext he.symm rfl⟩
    simpa only [List.getElem?_toArray, ops, time_getElem ho] using hk

theorem time_lt_iff {A : Arrays} {first : ℕ → ℕ} {a b : Operation}
    (ha : a ∈ (VisibleArrays.program A first).out) (hb : b ∈ (VisibleArrays.program A first).out) :
    time A first a < time A first b ↔ Before a b := by
  let ops := (VisibleArrays.program A first).out
  have hA := time_lt_length ha
  have hB := time_lt_length hb
  have heA : ops[time A first a]'hA = a := by
    exact Option.some.inj ((List.getElem?_eq_getElem hA).symm.trans (time_getElem ha))
  have heB : ops[time A first b]'hB = b := by
    exact Option.some.inj ((List.getElem?_eq_getElem hB).symm.trans (time_getElem hb))
  have hSort := program_before A first
  refine ⟨fun h => heA ▸ heB ▸ hSort.rel_getElem_of_lt hA hB h, ?_⟩
  intro h
  rcases lt_trichotomy (time A first a) (time A first b) with hLt | he | hGt
  · exact hLt
  · have hGet := time_getElem hb
    rw [← he] at hGet
    exact (h.ne (Option.some.inj ((time_getElem ha).symm.trans hGet))).elim
  · have h' : Before b a := heB ▸ heA ▸ hSort.rel_getElem_of_lt hB hA hGt
    exact (h.asymm h').elim

theorem time_write_before_query {A : Arrays} {first : ℕ → ℕ} {y t x lo hi : ℕ}
    (hW : Operation.write t x true ∈ (VisibleArrays.program A first).out)
    (hQ : Operation.query y lo hi ∈ (VisibleArrays.program A first).out) :
    time A first (.write t x true) < time A first (.query y lo hi) ↔ t ≤ y := by
  rw [time_lt_iff hW hQ]
  simp only [Before, Operation.position, Within, and_true]
  omega

theorem write_mem_take_query_iff {A : Arrays} {first : ℕ → ℕ} {y t x lo hi : ℕ}
    (hQ : Operation.query y lo hi ∈ (VisibleArrays.program A first).out) :
    Operation.write t x true ∈ (VisibleArrays.program A first).out.take (time A first (.query y lo hi)) ↔
      x < A.side ∧ A.f x = some t ∧ t ≤ y := by
  constructor
  · intro h
    have hW := List.mem_of_mem_take h
    obtain ⟨_, _, hx, hf⟩ := program_write_iff.mp hW
    exact ⟨hx, hf, (time_write_before_query hW hQ).mp ((List.mem_take_iff_idxOf_lt hW).mp h)⟩
  · rintro ⟨hx, hf, ht⟩
    have hy := (program_query_iff.mp hQ).1
    have hW : Operation.write t x true ∈ (VisibleArrays.program A first).out :=
      program_write_iff.mpr ⟨rfl, ht.trans_lt hy, hx, hf⟩
    exact (List.mem_take_iff_idxOf_lt hW).mpr ((time_write_before_query hW hQ).mpr ht)

end ConvexLean.CutSchedule.VisibleOrder
