import ConvexLean.Cost
import ConvexLean.MonotoneMarks

/-! Concrete event generation at a cut. Both sibling intervals use local
    coordinates `0, …, side-1`. A split carries the first key on its right. -/
namespace ConvexLean.CutSchedule

open Cost (Counted)

structure Arrays where
  side : ℕ
  firstAcross : Array (Option ℕ)
  lastAcross : Array (Option ℕ)
  firstAcrossLeft : Array (Option ℕ)
  lastAcrossRight : Array (Option ℕ)
  lastInside : Array (Option ℕ)
  firstInside : Array (Option ℕ)

def Arrays.f (A : Arrays) (x : ℕ) : Option ℕ := A.firstAcross.getD x none
def Arrays.g (A : Arrays) (y : ℕ) : Option ℕ := A.lastAcross.getD y none
def Arrays.a (A : Arrays) (y : ℕ) : Option ℕ := A.firstAcrossLeft.getD y none
def Arrays.b (A : Arrays) (x : ℕ) : Option ℕ := A.lastAcrossRight.getD x none
def Arrays.r (A : Arrays) (x : ℕ) : Option ℕ := A.lastInside.getD x none
def Arrays.l (A : Arrays) (y : ℕ) : Option ℕ := A.firstInside.getD y none

inductive Kind
  | initial
  | change
  | split
  deriving DecidableEq

structure Event where
  time : ℕ
  key : ℕ
  kind : Kind
  deriving DecidableEq

def emit (side time key : ℕ) (kind : Kind) : Option Event :=
  if time < side ∧ key < side then some ⟨time, key, kind⟩ else none

theorem emit_eq_some {side time key : ℕ} {kind : Kind} {e : Event} :
    emit side time key kind = some e ↔ time < side ∧ key < side ∧ e = ⟨time, key, kind⟩ := by
  by_cases h : time < side ∧ key < side
  · simp [emit, h, eq_comm]
  · simp [emit, h]
    exact fun ha hb => (h ⟨ha, hb⟩).elim

def initial (A : Arrays) (x : ℕ) : Option Event := do
  let y ← A.f x
  emit A.side y x .initial

def c1 (A : Arrays) (z : ℕ) : Option Event := do
  let x ← A.r z
  let time ← A.f z
  let started ← A.f x
  if z < x ∧ started < time then emit A.side time x .change else none

def c2 (A : Arrays) (y : ℕ) : Option Event := do
  let _ ← A.g y
  let x ← A.a y
  emit A.side (y+1) x .change

def s1 (A : Arrays) (w : ℕ) : Option Event := do
  let y ← A.l w
  let x ← A.g w
  let stop ← A.g y
  if y < w ∧ x < stop then emit A.side y (x+1) .split else none

def s2 (A : Arrays) (x : ℕ) : Option Event := do
  let _ ← A.f x
  let y ← A.b x
  let stop ← A.g y
  if 0 < x ∧ x ≤ stop then emit A.side y x .split else none

def raw (A : Arrays) : List Event :=
  (List.range A.side).flatMap fun i =>
    (initial A i).toList ++ (c1 A i).toList ++ (c2 A i).toList ++ (s1 A i).toList ++ (s2 A i).toList

theorem raw_length_le (A : Arrays) : (raw A).length ≤ 5 * A.side := by
  have h : ∀ xs : List ℕ, (xs.flatMap (fun i => (initial A i).toList ++ (c1 A i).toList ++
      (c2 A i).toList ++ (s1 A i).toList ++ (s2 A i).toList)).length ≤ 5 * xs.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons i xs ih =>
      have hI := Option.length_toList_le (o := initial A i)
      have hC := Option.length_toList_le (o := c1 A i)
      have hD := Option.length_toList_le (o := c2 A i)
      have hS := Option.length_toList_le (o := s1 A i)
      have hT := Option.length_toList_le (o := s2 A i)
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      omega
  simpa only [raw, List.length_range] using h (List.range A.side)

def Generated (A : Arrays) (e : Event) : Prop :=
  ∃ i < A.side, initial A i = some e ∨ c1 A i = some e ∨ c2 A i = some e ∨
    s1 A i = some e ∨ s2 A i = some e

theorem raw_mem {A : Arrays} {e : Event} : e ∈ raw A ↔ Generated A e := by
  simp only [raw, List.mem_flatMap, List.mem_range, List.mem_append, Option.mem_toList, Generated,
    or_assoc]

private theorem emit_bounded {s y x : ℕ} {kind : Kind} {e : Event} (he : emit s y x kind = some e) :
    e.time < s ∧ e.key < s := by
  obtain ⟨hy, hx, rfl⟩ := emit_eq_some.mp he
  exact ⟨hy, hx⟩

theorem raw_bounded {A : Arrays} {e : Event} (he : e ∈ raw A) : e.time < A.side ∧ e.key < A.side := by
  obtain ⟨i, _, hi⟩ := raw_mem.mp he
  rcases hi with h | h | h | h | h
  · obtain ⟨y, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact emit_bounded h
  · obtain ⟨x, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, _, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · exact emit_bounded h
    · contradiction
  · obtain ⟨x, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact emit_bounded h
  · obtain ⟨y, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, _, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · exact emit_bounded h
    · contradiction
  · obtain ⟨y, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, _, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · exact emit_bounded h
    · contradiction

inductive Operation
  | write (position key : ℕ) (first : Bool)
  | query (position lo hi : ℕ)
  deriving DecidableEq

def Operation.position : Operation → ℕ
  | .write y _ _ | .query y _ _ => y

def Operation.marks (time : ℕ) : Operation → List OccupiedCells.Mark
  | .write _ key _ => [(time, key)]
  | .query _ lo hi => [(time, lo), (time, hi - 1)]

/-- A descending scan of split boundaries partitions `[0, stop)`. The
    guard removes duplicates and discards out-of-range boundaries. -/
def partition (y stop : ℕ) : List ℕ → List Operation
  | [] => if stop = 0 then [] else [.query y 0 stop]
  | b :: bs => if 0 < b ∧ b < stop then .query y b stop :: partition y b bs else partition y stop bs

def Operation.covers (op : Operation) (x : ℕ) : Prop :=
  match op with
  | .write .. => False
  | .query _ lo hi => lo ≤ x ∧ x < hi

theorem partition_coverage (y stop x : ℕ) (bs : List ℕ) :
    (∃ q ∈ partition y stop bs, q.covers x) ↔ x < stop := by
  induction bs generalizing stop with
  | nil =>
    by_cases h : stop = 0 <;> simp [partition, h, Operation.covers]
  | cons b bs ih =>
    by_cases h : 0 < b ∧ b < stop
    · rw [partition, ite_eq_left h]
      constructor
      · rintro ⟨q, hq, hx⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hx.2
        · exact ((ih b).mp ⟨q, hq, hx⟩).trans h.2
      · intro hx
        by_cases hxb : x < b
        · obtain ⟨q, hq, hC⟩ := (ih b).mpr hxb
          exact ⟨q, List.mem_cons_of_mem _ hq, hC⟩
        · exact ⟨.query y b stop, by simp, ⟨Nat.le_of_not_gt hxb, hx⟩⟩
    · simpa only [partition, ite_eq_right h] using ih stop

theorem partition_nonempty (y stop : ℕ) (bs : List ℕ) {q : Operation} (hq : q ∈ partition y stop bs) :
    ∃ lo hi, q = .query y lo hi ∧ lo < hi ∧ hi ≤ stop := by
  induction bs generalizing stop with
  | nil =>
    by_cases h : stop = 0
    · simp [partition, h] at hq
    · simp only [partition, ite_eq_right h, List.mem_singleton] at hq
      exact ⟨0, stop, hq, Nat.pos_of_ne_zero h, le_rfl⟩
  | cons b bs ih =>
    by_cases h : 0 < b ∧ b < stop
    · simp only [partition, ite_eq_left h, List.mem_cons] at hq
      rcases hq with he | hq
      · exact ⟨b, stop, he, h.2, le_rfl⟩
      · obtain ⟨lo, hi, he, hne, hle⟩ := ih b hq
        exact ⟨lo, hi, he, hne, hle.trans h.2.le⟩
    · exact ih stop (by simpa only [partition, ite_eq_right h] using hq)

theorem partition_unique (y stop x : ℕ) (bs : List ℕ) :
    (partition y stop bs).Pairwise fun q₁ q₂ => ¬ (q₁.covers x ∧ q₂.covers x) := by
  induction bs generalizing stop with
  | nil => by_cases h : stop = 0 <;> simp [partition, h]
  | cons b bs ih =>
    by_cases h : 0 < b ∧ b < stop
    · rw [partition, ite_eq_left h, List.pairwise_cons]
      refine ⟨?_, ih b⟩
      intro q hq hp
      exact ((partition_coverage y b x bs).mp ⟨q, hq, hp.2⟩).not_ge hp.1.1
    · simpa only [partition, ite_eq_right h] using ih stop

theorem partition_length_le (y stop : ℕ) (bs : List ℕ) :
    (partition y stop bs).length ≤ bs.length + 1 := by
  induction bs generalizing stop with
  | nil => by_cases h : stop = 0 <;> simp [partition, h]
  | cons b bs ih =>
    by_cases h : 0 < b ∧ b < stop
    · simpa only [partition, ite_eq_left h, List.length_cons, Nat.add_assoc] using Nat.succ_le_succ (ih b)
    · have := ih stop
      simp only [partition, ite_eq_right h, List.length_cons]
      omega

theorem partition_respects_boundary (y stop : ℕ) {bs : List ℕ}
    (hDescending : bs.Pairwise (· ≥ ·)) {b : ℕ} (hb : b ∈ bs) (hb0 : 0 < b) (hbS : b ≤ stop)
    {lo hi : ℕ} (hq : Operation.query y lo hi ∈ partition y stop bs) : hi ≤ b ∨ b ≤ lo := by
  induction bs generalizing stop with
  | nil => simp at hb
  | cons a as ih =>
    have hBound : b ≤ a := by
      rcases List.mem_cons.mp hb with rfl | h
      · rfl
      · exact (List.pairwise_cons.mp hDescending).1 b h
    by_cases ha : 0 < a ∧ a < stop
    · simp only [partition, ite_eq_left ha, List.mem_cons] at hq
      rcases hq with he | hq
      · exact Or.inr (by cases he; exact hBound)
      · rcases List.mem_cons.mp hb with he | hb
        · subst b
          obtain ⟨x, z, he, _, h⟩ := partition_nonempty y a as hq
          cases he
          exact Or.inl h
        · exact ih a hDescending.of_cons hb hBound hq
    · simp only [partition, ite_eq_right ha] at hq
      rcases List.mem_cons.mp hb with he | hb
      · subst b
        have he : a = stop := by omega
        obtain ⟨x, z, he', _, h⟩ := partition_nonempty y stop as hq
        cases he'
        exact Or.inl (he ▸ h)
      · exact ih stop hDescending.of_cons hb hbS hq

theorem partition_endpoint_sources (y stop : ℕ) (bs : List ℕ) {lo hi : ℕ}
    (hq : Operation.query y lo hi ∈ partition y stop bs) :
    (lo = 0 ∨ lo ∈ bs) ∧ (hi = stop ∨ hi ∈ bs) := by
  induction bs generalizing stop with
  | nil =>
    by_cases h : stop = 0
    · simp [partition, h] at hq
    · simp [partition, h] at hq
      exact ⟨Or.inl hq.1, Or.inl hq.2⟩
  | cons a as ih =>
    by_cases h : 0 < a ∧ a < stop
    · simp only [partition, ite_eq_left h, List.mem_cons] at hq
      rcases hq with he | hq
      · cases he
        exact ⟨Or.inr (by simp), Or.inl rfl⟩
      · obtain ⟨hL, hR⟩ := ih a hq
        exact ⟨hL.imp_right (List.mem_cons_of_mem _), Or.inr (List.mem_cons.mpr hR)⟩
    · have hq' : Operation.query y lo hi ∈ partition y stop as := by
        simpa only [partition, ite_eq_right h] using hq
      obtain ⟨hl, hr⟩ := ih stop hq'
      exact ⟨hl.imp_right (List.mem_cons_of_mem _), hr.imp_right (List.mem_cons_of_mem _)⟩

end ConvexLean.CutSchedule
