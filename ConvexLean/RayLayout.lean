import ConvexLean.RayRank

/-! Complete dyadic blocks may contain empty padded leaves. This constructs
    verified support tables for such blocks and bounds their retained ranks. -/
noncomputable section
namespace ConvexLean.RayLayout

open RaySearch RayOracle RayRank
variable {V : Type*} [LinearOrder V]

inductive Layout (V : Type*)
  | empty
  | leaf (v : V)
  | fork (left right : Layout V)

def Layout.vertices : Layout V → Finset V
  | .empty => ∅
  | .leaf v => {v}
  | .fork left right => left.vertices ∪ right.vertices

def Layout.slots : Layout V → ℕ
  | .empty | .leaf _ => 1
  | .fork left right => left.slots + right.slots

def Layout.depth : Layout V → ℕ
  | .empty | .leaf _ => 0
  | .fork left right => max left.depth right.depth + 1

def Layout.Ordered : Layout V → Prop
  | .empty | .leaf _ => True
  | .fork left right =>
    left.Ordered ∧ right.Ordered ∧ ∀ x ∈ left.vertices, ∀ y ∈ right.vertices, x < y

structure Built (T : Terrain V) (shape : Layout V) where
  table : Table V
  vertices_eq : table.vertices = shape.vertices
  depth_eq : table.depth = shape.depth
  valid : table.Valid T
  marks_lt_slots : table.marks.card < shape.slots

/-- Fill one verified row per rank, starting from the leaves. This is a
    correctness construction; the cost of obtaining the bridges and rows
    is separate from the probe bound. -/
def build (T : Terrain V) : (shape : Layout V) → shape.Ordered → Built T shape
  | .empty, _ => ⟨.empty, rfl, rfl, trivial, by simp [Table.marks, Layout.slots]⟩
  | .leaf v, _ => ⟨.leaf v, rfl, rfl, trivial, by simp [Table.marks, Layout.slots]⟩
  | .fork left right, h => by
    let l := build T left h.1
    let r := build T right h.2.1
    have hSep : ∀ a ∈ l.table.vertices, ∀ b ∈ r.table.vertices, a < b := by
      intro a ha b hb
      rw [l.vertices_eq] at ha
      rw [r.vertices_eq] at hb
      exact h.2.2 a ha b hb
    let beta := Classical.choose (bridgeOK_exists T hSep)
    let t := assemble l.table r.table beta
    refine ⟨t, ?_, ?_, assemble_valid T l.table r.table beta l.valid r.valid hSep
      (Classical.choose_spec (bridgeOK_exists T hSep)), ?_⟩
    · change l.table.vertices ∪ r.table.vertices = left.vertices ∪ right.vertices
      rw [l.vertices_eq, r.vertices_eq]
    · change max l.table.depth r.table.depth + 1 = max left.depth right.depth + 1
      rw [l.depth_eq, r.depth_eq]
    · have hMarks := assemble_mark_card_le l.table r.table beta
      have hl := l.marks_lt_slots
      have hr := r.marks_lt_slots
      change (assemble l.table r.table beta).marks.card < left.slots + right.slots
      omega

theorem build_words_le (T : Terrain V) (shape : Layout V) (h : shape.Ordered) :
    (build T shape h).table.words ≤ 12 * (shape.slots * (shape.depth + 1)) := by
  induction shape with
  | empty => simp [build, Layout.slots, Layout.depth, Table.words]
  | leaf v => simp [build, Layout.slots, Layout.depth, Table.words]
  | fork left right ihL ihR =>
    let l := build T left h.1
    let r := build T right h.2.1
    have hSep : ∀ a ∈ l.table.vertices, ∀ b ∈ r.table.vertices, a < b := by
      intro a ha b hb
      rw [l.vertices_eq] at ha
      rw [r.vertices_eq] at hb
      exact h.2.2 a ha b hb
    let beta := Classical.choose (bridgeOK_exists T hSep)
    have hNode : (assemble l.table r.table beta).marks.card + 1 ≤ left.slots + right.slots :=
      (build T (.fork left right) h).marks_lt_slots
    let d := max left.depth right.depth
    have hl : l.table.words ≤ 12 * (left.slots * (d + 1)) :=
      (ihL h.1).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.succ_le_succ (Nat.le_max_left left.depth right.depth))))
    have hr : r.table.words ≤ 12 * (right.slots * (d + 1)) :=
      (ihR h.2.1).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.succ_le_succ (Nat.le_max_right left.depth right.depth))))
    change (assemble l.table r.table beta).words ≤
      12 * ((left.slots + right.slots) * (d + 1 + 1))
    calc
      _ ≤ 12 * ((assemble l.table r.table beta).marks.card + 1) +
          l.table.words + r.table.words := assemble_words_le _ _ _
      _ ≤ 12 * (left.slots + right.slots) +
          12 * (left.slots * (d + 1)) + 12 * (right.slots * (d + 1)) :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hNode) hl) hr
      _ = _ := by ring

/-- A source for optional real vertices at consecutive integer positions.
    The recursive base interval has exactly `2^depth` positions. -/
def padded (vertexAt : ℕ → Option V) (base : ℕ) : ℕ → Layout V
  | 0 => match vertexAt base with
    | none => .empty
    | some v => .leaf v
  | d + 1 => .fork (padded vertexAt base d) (padded vertexAt (base + 2 ^ d) d)

theorem padded_slots (vertexAt : ℕ → Option V) (base d : ℕ) :
    (padded vertexAt base d).slots = 2 ^ d := by
  induction d generalizing base with
  | zero => cases h : vertexAt base <;> simp [padded, Layout.slots, h]
  | succ d ih =>
    simp only [padded, Layout.slots, ih, Nat.pow_succ]
    omega

theorem padded_depth (vertexAt : ℕ → Option V) (base d : ℕ) :
    (padded vertexAt base d).depth = d := by
  induction d generalizing base with
  | zero => cases h : vertexAt base <;> simp [padded, Layout.depth, h]
  | succ d ih => simp [padded, Layout.depth, ih]

theorem mem_padded_vertices (vertexAt : ℕ → Option V) (base d : ℕ) (v : V) :
    v ∈ (padded vertexAt base d).vertices ↔ ∃ i, base ≤ i ∧ i < base + 2 ^ d ∧ vertexAt i = some v := by
  induction d generalizing base with
  | zero =>
    have h₀ : (∃ i, base ≤ i ∧ i < base + 2 ^ (0 : ℕ) ∧ vertexAt i = some v) ↔ vertexAt base = some v := by
      refine ⟨?_, fun h => ⟨base, le_rfl, by simp, h⟩⟩
      rintro ⟨i, hl, hi, he⟩
      rw [Nat.pow_zero] at hi
      have : i = base := by omega
      rwa [this] at he
    rw [h₀]
    cases h : vertexAt base <;> simp [padded, Layout.vertices, h, eq_comm]
  | succ d ih =>
    simp only [padded, Layout.vertices, Finset.mem_union, ih, Nat.pow_succ]
    constructor
    · rintro (⟨i, ha, hb, hi⟩ | ⟨i, ha, hb, hi⟩)
      · exact ⟨i, ha, by omega, hi⟩
      · exact ⟨i, by omega, by omega, hi⟩
    · rintro ⟨i, ha, hb, hi⟩
      by_cases he : i < base + 2 ^ d
      · exact Or.inl ⟨i, ha, he, hi⟩
      · exact Or.inr ⟨i, by omega, by omega, hi⟩

theorem padded_ordered (vertexAt : ℕ → Option V)
    (hSlot : ∀ {i j u v}, i < j → vertexAt i = some u → vertexAt j = some v → u < v)
    (base d : ℕ) : (padded vertexAt base d).Ordered := by
  induction d generalizing base with
  | zero => cases h : vertexAt base <;> simp [padded, Layout.Ordered, h]
  | succ d ih =>
    refine ⟨ih base, ih (base + 2 ^ d), fun x hx y hy => ?_⟩
    obtain ⟨i, _, hLeft, hX⟩ := (mem_padded_vertices vertexAt base d x).mp hx
    obtain ⟨j, hRight, _, hY⟩ := (mem_padded_vertices vertexAt (base + 2 ^ d) d y).mp hy
    exact hSlot (hLeft.trans_le hRight) hX hY

def preparePadded (T : Terrain V) (vertexAt : ℕ → Option V)
    (hSlot : ∀ {i j u v}, i < j → vertexAt i = some u → vertexAt j = some v → u < v) (base d : ℕ) :
    Prepared T (padded vertexAt base d).vertices :=
  let b := build T (padded vertexAt base d) (padded_ordered vertexAt hSlot base d)
  ⟨b.table, sortedMarks b.table.marks, b.vertices_eq, b.valid, rfl⟩

theorem preparePadded_bounds (T : Terrain V) (vertexAt : ℕ → Option V)
    (hSlot : ∀ {i j u v}, i < j → vertexAt i = some u → vertexAt j = some v → u < v) (base d : ℕ) :
    (preparePadded T vertexAt hSlot base d).rootMarks.size < 2 ^ d ∧
      (preparePadded T vertexAt hSlot base d).table.depth = d := by
  let b := build T (padded vertexAt base d) (padded_ordered vertexAt hSlot base d)
  change (sortedMarks b.table.marks).size < 2 ^ d ∧ b.table.depth = d
  rw [sortedMarks_size]
  exact ⟨(padded_slots vertexAt base d) ▸ b.marks_lt_slots, b.depth_eq.trans (padded_depth vertexAt base d)⟩

theorem preparePadded_words_le (T : Terrain V) (vertexAt : ℕ → Option V)
    (hSlot : ∀ {i j u v}, i < j → vertexAt i = some u → vertexAt j = some v → u < v) (base d : ℕ) :
    (preparePadded T vertexAt hSlot base d).rootMarks.size +
      (preparePadded T vertexAt hSlot base d).table.words ≤ 13 * (2 ^ d * (d + 1)) := by
  have hWord := build_words_le T (padded vertexAt base d) (padded_ordered vertexAt hSlot base d)
  rw [padded_slots, padded_depth] at hWord
  have hRoot := (preparePadded_bounds T vertexAt hSlot base d).1.le
  have hRoot' := hRoot.trans (Nat.le_mul_of_pos_right (2 ^ d) (by omega : 0 < d + 1))
  change (preparePadded T vertexAt hSlot base d).rootMarks.size +
    (build T (padded vertexAt base d) (padded_ordered vertexAt hSlot base d)).table.words ≤ _
  omega

def preparePartition (T : Terrain V) (vertexAt : ℕ → Option V)
    (hSlot : ∀ {i j u v}, i < j → vertexAt i = some u → vertexAt j = some v → u < v)
    (base k d : ℕ) : List (QueuedBlock T) :=
  List.ofFn fun i : Fin (2 ^ k) =>
    ⟨(padded vertexAt (base + i.val * 2 ^ d) d).vertices,
      preparePadded T vertexAt hSlot (base + i.val * 2 ^ d) d⟩

theorem preparePartition_ordered (T : Terrain V) (vertexAt : ℕ → Option V)
    (hSlot : ∀ {i j u v}, i < j → vertexAt i = some u → vertexAt j = some v → u < v)
    (base k d : ℕ) :
    RayBatch.Ordered ((preparePartition T vertexAt hSlot base k d).map QueuedBlock.members) := by
  unfold RayBatch.Ordered preparePartition
  rw [List.map_ofFn, List.pairwise_ofFn]
  intro i j hij u hu v hv
  obtain ⟨x, _, hx, hX⟩ :=
    (mem_padded_vertices vertexAt (base + i.val * 2 ^ d) d u).mp hu
  obtain ⟨y, hy, _, hY⟩ :=
    (mem_padded_vertices vertexAt (base + j.val * 2 ^ d) d v).mp hv
  have hIdx : i.val + 1 ≤ j.val := Nat.succ_le_of_lt hij
  have hPos := Nat.mul_le_mul_right (2 ^ d) hIdx
  rw [Nat.add_mul, Nat.one_mul] at hPos
  exact hSlot (by omega) hX hY

theorem preparePartition_mem (T : Terrain V) (vertexAt : ℕ → Option V)
    (hSlot : ∀ {i j u v}, i < j → vertexAt i = some u → vertexAt j = some v → u < v)
    (base k d : ℕ) (v : V) :
    v ∈ RayBatch.vertices ((preparePartition T vertexAt hSlot base k d).map QueuedBlock.members) ↔
      ∃ i, base ≤ i ∧ i < base + 2 ^ k * 2 ^ d ∧ vertexAt i = some v := by
  rw [RayBatch.mem_vertices]
  unfold preparePartition
  rw [List.map_ofFn]
  constructor
  · rintro ⟨b, hb, hv⟩
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
    obtain ⟨i, hi, hi', hV⟩ :=
      (mem_padded_vertices vertexAt (base + j.val * 2 ^ d) d v).mp hv
    have hUpper := Nat.mul_le_mul_right (2 ^ d) (Nat.succ_le_of_lt j.isLt)
    rw [Nat.succ_mul] at hUpper
    exact ⟨i, by omega, by omega, hV⟩
  · rintro ⟨i, hi, hEnd, hV⟩
    let w := 2 ^ d
    let j := (i - base) / w
    have hw : 0 < w := Nat.pow_pos (by decide)
    have hj : j < 2 ^ k := (Nat.div_lt_iff_lt_mul hw).mpr (by dsimp [w]; omega)
    have hLo := Nat.div_mul_le_self (i - base) w
    have hEq := Nat.mod_add_div' (i - base) w
    have hMod := Nat.mod_lt (i - base) hw
    refine ⟨(padded vertexAt (base + j * w) d).vertices, List.mem_ofFn.mpr ⟨⟨j, hj⟩, rfl⟩, ?_⟩
    apply (mem_padded_vertices vertexAt (base + j * w) d v).mpr
    refine ⟨i, ?_, ?_, hV⟩
    · change (i - base) / w * w ≤ i - base at hLo
      change base + (i - base) / w * w ≤ i
      omega
    · change i < base + (i - base) / w * w + w
      omega

theorem preparePartition_vertices (T : Terrain V) (vertexAt : ℕ → Option V)
    (hSlot : ∀ {i j u v}, i < j → vertexAt i = some u → vertexAt j = some v → u < v)
    (base k d : ℕ) :
    RayBatch.vertices ((preparePartition T vertexAt hSlot base k d).map QueuedBlock.members) =
      (padded vertexAt base (k + d)).vertices := by
  ext v
  rw [preparePartition_mem, mem_padded_vertices, Nat.pow_add]

/-- The charged batched query consumes consecutive dyadic subblocks with
    prepared tables attached, and reports the stipulated global first hits. -/
theorem prepared_padded_batch_correct_and_steps (T : Terrain V) (vertexAt : ℕ → Option V)
    (hSlot : ∀ {i j u v}, i < j → vertexAt i = some u → vertexAt j = some v → u < v)
    (base sExp : ℕ) {qs : List Ray} {vs : List V}
    (hPositive : 0 < qs.length) (hTarget : qs.length ≤ 2 ^ sExp)
    (hMatches : List.Forall₂ (fun r v => FirstIn (padded vertexAt base sExp).vertices
      (fun j => r.Hits (T.pt j)) v) qs vs) (hMono : vs.Pairwise (· ≤ ·)) :
    let blocks := preparePartition T vertexAt hSlot base qs.length.log2 (sExp - qs.length.log2)
    (RayBatch.charged (queuedProbe T) qs blocks).out = some vs ∧
      (RayBatch.charged (queuedProbe T) qs blocks).steps ≤
        148 * (qs.length * (1 + (2 ^ sExp / qs.length).log2)) := by
  intro blocks
  let k := qs.length.log2
  let d := sExp - k
  have hK : k ≤ sExp := (Nat.pow_le_pow_iff_right (by decide)).mp
    ((Nat.log2_self_le hPositive.ne').trans hTarget)
  have hSize : k + d = sExp := by dsimp [d]; omega
  have hLen : blocks.length = 2 ^ k := by simp [blocks, preparePartition, k]
  have hOrdered : RayBatch.Ordered (blocks.map QueuedBlock.members) :=
    preparePartition_ordered T vertexAt hSlot base k d
  have hMatches' : RayBatch.Matches (fun r v => r.Hits (T.pt v))
      (blocks.map QueuedBlock.members) qs vs := by
    unfold RayBatch.Matches
    change List.Forall₂ (fun r v => FirstIn
      (RayBatch.vertices ((preparePartition T vertexAt hSlot base k d).map QueuedBlock.members))
      (fun j => r.Hits (T.pt j)) v) qs vs
    rw [preparePartition_vertices, hSize]
    exact hMatches
  have hBounds : ∀ b ∈ blocks, b.prepared.rootMarks.size < 2 ^ d ∧ b.prepared.table.depth = d := by
    intro b hb
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
    exact preparePadded_bounds T vertexAt hSlot (base + j.val * 2 ^ d) d
  exact queued_batch_correct_and_steps T sExp hPositive hTarget hLen hOrdered hMatches' hMono
    (fun b hb => (hBounds b hb).1.le) (fun b hb => (hBounds b hb).2.le)

end ConvexLean.RayLayout

