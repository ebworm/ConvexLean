import ConvexLean.CutBuckets

/-! A concrete linear cut scheduler. One stable bucket pass orders the
    rules and their keys, and a second places them at the sweep positions. -/
namespace ConvexLean.CutSchedule

open Cost (Counted)
open scoped BigOperators

def Event.priority (side : ℕ) (e : Event) : ℕ :=
  match e.kind with
  | .initial => e.key
  | .change => side + (side - 1 - e.key)
  | .split => 2 * side + (side - 1 - e.key)

theorem priority_lt {side : ℕ} {e : Event} (h : e.key < side) : e.priority side < 3 * side := by
  rcases e with ⟨y, x, kind⟩
  cases kind <;> simp [Event.priority] at * <;> omega

def squash : List ℕ → List ℕ
  | [] => []
  | [a] => [a]
  | a :: b :: rest => if a = b then squash (b :: rest) else a :: squash (b :: rest)

theorem squash_mem (xs : List ℕ) (j : ℕ) : j ∈ squash xs ↔ j ∈ xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs =>
      by_cases h : a = b
      · subst b
        simpa [squash] using ih
      · simp [squash, h, ih]

theorem squash_sublist (xs : List ℕ) : (squash xs).Sublist xs := by
  induction xs with
  | nil => exact .slnil
  | cons a as ih =>
    cases as with
    | nil => exact List.Sublist.refl _
    | cons b bs =>
      by_cases h : a = b
      · simpa only [squash, ite_eq_left h] using ih.cons a
      · simpa only [squash, ite_eq_right h] using ih.cons_cons a

theorem squash_descending {xs : List ℕ} (h : xs.Pairwise (· ≥ ·)) : (squash xs).Pairwise (· > ·) := by
  induction xs with
  | nil => exact .nil
  | cons a as ih =>
    cases as with
    | nil => simp [squash]
    | cons b bs =>
      by_cases he : a = b
      · simpa only [squash, ite_eq_left he] using ih h.of_cons
      · rw [squash, ite_eq_right he, List.pairwise_cons]
        refine ⟨?_, ih h.of_cons⟩
        intro x hx
        have hx' := (squash_mem (b :: bs) x).mp hx
        have hab := (List.pairwise_cons.mp h).1 b (by simp)
        rcases List.mem_cons.mp hx' with rfl | hx'
        · exact lt_of_le_of_ne hab (Ne.symm he)
        · exact ((List.pairwise_cons.mp h.of_cons).1 x hx').trans_lt (lt_of_le_of_ne hab (Ne.symm he))

theorem squash_ascending {xs : List ℕ} (h : xs.Pairwise (· ≤ ·)) : (squash xs).Pairwise (· < ·) := by
  induction xs with
  | nil => exact .nil
  | cons a as ih =>
    cases as with
    | nil => simp [squash]
    | cons b bs =>
      by_cases he : a = b
      · simpa only [squash, ite_eq_left he] using ih h.of_cons
      · rw [squash, ite_eq_right he, List.pairwise_cons]
        refine ⟨?_, ih h.of_cons⟩
        intro x hx
        exact (lt_of_le_of_ne ((List.pairwise_cons.mp h).1 b (by simp)) he).trans_le
          (by
            rcases List.mem_cons.mp ((squash_mem (b :: bs) x).mp hx) with rfl | hx'
            · exact le_rfl
            · exact (List.pairwise_cons.mp h.of_cons).1 x hx')

def keysOf (kind : Kind) (es : List Event) : List ℕ :=
  (es.filter (fun e => decide (e.kind = kind))).map Event.key

theorem keysOf_mem {kind : Kind} {es : List Event} {x : ℕ} :
    x ∈ keysOf kind es ↔ ∃ e ∈ es, e.kind = kind ∧ e.key = x := by
  simp only [keysOf, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨e, ⟨he, hk⟩, hx⟩
    exact ⟨e, he, hk, hx⟩
  · rintro ⟨e, he, hk, hx⟩
    exact ⟨e, ⟨he, hk⟩, hx⟩

theorem keysOf_length_sum (es : List Event) :
    (keysOf .initial es).length + (keysOf .change es).length + (keysOf .split es).length = es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases he : e.kind <;> simp [keysOf, he] at ih ⊢ <;> omega

def row (A : Arrays) (y : ℕ) (es : List Event) : List Operation :=
  (keysOf .initial es).map (fun x => .write y x true) ++
    (squash (keysOf .change es)).map (fun x => .write y x false) ++
    (match A.g y with
      | none => []
      | some last => partition y (last + 1) (keysOf .split es))

theorem row_length_le (A : Arrays) (y : ℕ) (es : List Event) : (row A y es).length ≤ es.length + 1 := by
  have hs := (squash_sublist (keysOf .change es)).length_le
  have hLen := keysOf_length_sum es
  cases hg : A.g y with
  | none => simp [row, hg]; omega
  | some last =>
    have hP := partition_length_le y (last + 1) (keysOf .split es)
    simp [row, hg]
    omega

theorem row_position (A : Arrays) (y : ℕ) (es : List Event) {q : Operation} (hq : q ∈ row A y es) :
    q.position = y := by
  simp only [row, List.mem_append] at hq
  rcases hq with (h | h) | h
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
    rfl
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
    rfl
  · cases hg : A.g y with
    | none => simp [hg] at h
    | some last =>
      rw [hg] at h
      obtain ⟨lo, hi, rfl, _, _⟩ := partition_nonempty y (last + 1) (keysOf .split es) h
      rfl

def byPriority (A : Arrays) : Counted (List Event) := arrange (3 * A.side) (Event.priority A.side) (raw A)

def byPosition (A : Arrays) : Counted (Array (List Event)) := bucket A.side Event.time (byPriority A).out

def eventsAt (A : Arrays) (y : ℕ) : List Event := (byPosition A).out.getD y []

theorem byPriority_perm (A : Arrays) : (byPriority A).out.Perm (raw A) :=
  arrange_perm _ _ _ (fun _ hx => priority_lt (raw_bounded hx).2)

theorem eventsAt_out (A : Arrays) {y : ℕ} (hy : y < A.side) :
    eventsAt A y = (byPriority A).out.filter (fun e => decide (e.time = y)) :=
  bucket_get _ _ _ hy

theorem eventsAt_mem {A : Arrays} {y : ℕ} (hy : y < A.side) {e : Event} :
    e ∈ eventsAt A y ↔ Generated A e ∧ e.time = y := by
  rw [eventsAt_out A hy, List.mem_filter, (byPriority_perm A).mem_iff, raw_mem, decide_eq_true_eq]

theorem eventsAt_order (A : Arrays) {y : ℕ} (hy : y < A.side) :
    (eventsAt A y).Pairwise (fun a b => a.priority A.side ≤ b.priority A.side) := by
  rw [eventsAt_out A hy]
  exact (arrange_order _ _ _).filter _

theorem keysOf_order {A : Arrays} {y : ℕ} (hy : y < A.side) (kind : Kind) :
    (keysOf kind (eventsAt A y)).Pairwise (fun a b => if kind = .initial then a ≤ b else b ≤ a) := by
  rw [keysOf, List.pairwise_map]
  apply (eventsAt_order A hy |>.filter _).imp_of_mem
  intro e f he hf hOrder
  obtain ⟨he, hE⟩ := List.mem_filter.mp he
  obtain ⟨hf, hF⟩ := List.mem_filter.mp hf
  have hMe := raw_bounded (raw_mem.mpr ((eventsAt_mem hy).mp he).1)
  have hMf := raw_bounded (raw_mem.mpr ((eventsAt_mem hy).mp hf).1)
  have hE' : e.kind = kind := of_decide_eq_true hE
  have hF' : f.kind = kind := of_decide_eq_true hF
  cases kind <;> simp [Event.priority, hE', hF'] at hOrder ⊢ <;> omega

def program (A : Arrays) : Counted (List Operation) :=
  let codes := byPriority A
  let positions := bucket A.side Event.time codes.out
  ⟨(List.ofFn fun y : Fin A.side => row A y.val (positions.out.getD y.val [])).flatten,
    codes.steps + positions.steps + 48 * A.side + 24 * codes.out.length + 8⟩

theorem program_steps_le (A : Arrays) : (program A).steps ≤ 336 * A.side + 20 := by
  have hLen := (byPriority_perm A).length_eq
  have hRaw := raw_length_le A
  simp only [program, byPriority, arrange_steps, bucket, scatter_steps] at ⊢
  change _ + _ + 48 * A.side + 24 * (byPriority A).out.length + 8 ≤ _
  change _ + (12 * (byPriority A).out.length + 4 + 4 * A.side) + _ + _ + _ ≤ _
  omega

theorem program_length_le (A : Arrays) : (program A).out.length ≤ 6 * A.side := by
  have hSort := arrange_perm A.side Event.time (byPriority A).out (fun e he =>
    (raw_bounded ((byPriority_perm A).mem_iff.mp he)).1)
  have hCount := hSort.length_eq
  rw [arrange_out, List.length_flatten, List.map_ofFn, List.sum_ofFn] at hCount
  have hRow : (program A).out.length ≤ (byPriority A).out.length + A.side := by
    change (List.ofFn fun y : Fin A.side => row A y.val (eventsAt A y.val)).flatten.length ≤ _
    rw [List.length_flatten, List.map_ofFn, List.sum_ofFn, ← hCount]
    calc
      _ ≤ ∑ y : Fin A.side, (((byPriority A).out.filter (fun e => decide (e.time = y.val))).length + 1) :=
        Finset.sum_le_sum fun y _ => eventsAt_out A y.isLt ▸ row_length_le A y.val (eventsAt A y.val)
      _ = _ := by simp [Finset.sum_add_distrib]
  have hRaw := raw_length_le A
  have hLen := (byPriority_perm A).length_eq
  omega

theorem program_mem (A : Arrays) {q : Operation} : q ∈ (program A).out ↔
    q.position < A.side ∧ q ∈ row A q.position (eventsAt A q.position) := by
  change q ∈ (List.ofFn fun y : Fin A.side => row A y.val (eventsAt A y.val)).flatten ↔ _
  rw [List.mem_flatten]
  constructor
  · rintro ⟨rs, hr, hq⟩
    obtain ⟨y, rfl⟩ := List.mem_ofFn.mp hr
    have hp := row_position A y.val (eventsAt A y.val) hq
    exact ⟨by simpa only [hp] using y.isLt, by simpa only [hp] using hq⟩
  · rintro ⟨hp, hq⟩
    exact ⟨_, List.mem_ofFn.mpr ⟨⟨q.position, hp⟩, rfl⟩, hq⟩

theorem program_positions (A : Arrays) :
    (program A).out.Pairwise (fun q r => q.position ≤ r.position) := by
  change (List.ofFn fun y : Fin A.side => row A y.val (eventsAt A y.val)).flatten.Pairwise _
  rw [List.pairwise_flatten]
  constructor
  · intro r hr
    obtain ⟨y, rfl⟩ := List.mem_ofFn.mp hr
    apply List.pairwise_of_forall_mem_list
    intro q hq r hr
    simpa only [row_position _ _ _ hq, row_position _ _ _ hr] using (Nat.le_refl y.val)
  · rw [List.pairwise_ofFn]
    intro i j hij q hq r hr
    simpa only [row_position _ _ _ hq, row_position _ _ _ hr] using (show i.val ≤ j.val from hij.le)

end ConvexLean.CutSchedule
