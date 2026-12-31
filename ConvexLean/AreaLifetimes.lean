import ConvexLean.AreaBatch

/-! Reverse replay computes write lifetimes in linear time. Unreachable
writes still reset a key's next timestamp. -/

namespace ConvexLean.AreaBuckets

open Cost (Counted)
open AreaEnvelope (Lift)

inductive AreaEvent (keys : Nat) where
  | write (key : Fin keys) (state : Option (Nat × Lift))
  | query (id lo hi : Nat) (point : Point)
  | discard

structure Lives (keys : Nat) where
  next : Vector Nat keys
  writes : List Write
  queries : List TaggedQuery

def timeWrite (t stop : Nat) (x : Fin keys) (state : Option (Nat × Lift)) : List Write :=
  match state with
  | none => []
  | some (id, lift) => [⟨id, t, stop, x.val, lift⟩]

def compileLives (stop : Nat) : Nat → List (AreaEvent keys) → Counted (Lives keys)
  | _, [] => ⟨⟨Vector.replicate keys stop, [], []⟩, 4 * keys + 4⟩
  | t, e :: es =>
    let tail := compileLives stop (t + 1) es
    match e with
    | .discard => ⟨tail.out, tail.steps + 8⟩
    | .write x state =>
      let prior := tail.out.next.get x
      ⟨⟨tail.out.next.set x t, timeWrite t prior x state ++ tail.out.writes, tail.out.queries⟩, tail.steps + 32⟩
    | .query id lo hi q =>
      ⟨⟨tail.out.next, tail.out.writes, ⟨id, ⟨t, lo, hi, q⟩⟩ :: tail.out.queries⟩, tail.steps + 16⟩

def nextTime (stop : Nat) (key : Fin keys) : Nat → List (AreaEvent keys) → Nat
  | _, [] => stop
  | t, .write x _ :: es => if x = key then t else nextTime stop key (t + 1) es
  | t, .query .. :: es => nextTime stop key (t + 1) es
  | t, .discard :: es => nextTime stop key (t + 1) es

theorem compileLives_next (stop t : Nat) (es : List (AreaEvent keys)) (x : Fin keys) :
    (compileLives stop t es).out.next.get x = nextTime stop x t es := by
  induction es generalizing t with
  | nil => simp [compileLives, nextTime, Vector.get]
  | cons e es ih =>
    cases e with
    | write y s =>
      by_cases h : y = x
      · subst y
        simp only [compileLives, nextTime, ite_eq_left rfl]
        change ((compileLives stop (t + 1) es).out.next.set x t)[x.val]'x.isLt = t
        rw [Vector.getElem_set_self]
      · have hne : y.val ≠ x.val := fun he => h (Fin.ext he)
        simp only [compileLives, nextTime, ite_eq_right h]
        change ((compileLives stop (t + 1) es).out.next.set y t)[x.val]'x.isLt = _
        rw [Vector.getElem_set_ne y.isLt x.isLt hne]
        exact ih (t + 1)
    | query id lo hi q => simp [compileLives, nextTime, ih]
    | discard => simp [compileLives, nextTime, ih]

theorem compileLives_steps (stop t : Nat) (es : List (AreaEvent keys)) :
    (compileLives stop t es).steps ≤ 32 * es.length + 4 * keys + 4 := by
  induction es generalizing t with
  | nil => simp [compileLives]
  | cons e es ih =>
    have h := ih (t + 1)
    cases e <;> simp only [compileLives, List.length_cons, Nat.mul_succ] <;> omega

theorem compileLives_length (stop t : Nat) (es : List (AreaEvent keys)) :
    (compileLives stop t es).out.writes.length + (compileLives stop t es).out.queries.length ≤ es.length := by
  induction es generalizing t with
  | nil => simp [compileLives]
  | cons e es ih =>
    have h := ih (t + 1)
    cases e with
    | discard => simp only [compileLives, List.length_cons]; omega
    | write x s =>
      cases s <;> simp [compileLives, timeWrite] <;> omega
    | query id lo hi q => simp only [compileLives, List.length_cons]; omega

def writeInfo : AreaEvent keys → Option (Fin keys × Option (Nat × Lift))
  | .write x payload => some (x, payload)
  | .query .. => none
  | .discard => none

theorem nextTime_gt {keys : Nat} (stop base time : Nat) (x : Fin keys) (es : List (AreaEvent keys))
    (hStop : time < stop) :
    time < nextTime stop x base es ↔
      ∀ j event payload, es[j]? = some event → writeInfo event = some (x, payload) → time < base + j := by
  induction es generalizing base with
  | nil => simpa [nextTime] using hStop
  | cons e es ih =>
    have hTail : time < nextTime stop x (base + 1) es ↔
        ∀ j event payload, es[j]? = some event → writeInfo event = some (x, payload) → time < base + (j + 1) := by
      simpa only [Nat.add_right_comm base 1, Nat.add_assoc] using ih (base + 1)
    have hSplit : (∀ j event payload, (e :: es)[j]? = some event → writeInfo event = some (x, payload) →
        time < base + j) ↔ ((∀ payload, writeInfo e = some (x, payload) → time < base) ∧
          ∀ j event payload, es[j]? = some event → writeInfo event = some (x, payload) → time < base + (j + 1)) := by
      constructor
      · intro h
        exact ⟨fun p hp => by simpa using h 0 e p rfl hp,
          fun j a p hj hp => h (j + 1) a p (by simpa using hj) hp⟩
      · rintro ⟨hHead, hLater⟩ j a p hj hp
        cases j with
        | zero =>
          have he : e = a := by simpa using hj
          simpa using hHead p (he.symm ▸ hp)
        | succ j => exact hLater j a p (by simpa using hj) hp
    rw [hSplit, ← hTail]
    cases e with
    | discard => simp [writeInfo, nextTime]
    | query id lo hi p => simp [writeInfo, nextTime]
    | write y payload =>
      by_cases h : y = x
      · subst y
        simp only [writeInfo, Option.some.injEq, Prod.mk.injEq, true_and, nextTime, ite_true, forall_eq']
        exact ⟨fun ht => ⟨ht, hTail.mpr (fun j _ _ _ _ => ht.trans_le (Nat.le_add_right _ _))⟩, And.left⟩
      · simp [writeInfo, nextTime, h]

private theorem compileLives_writes_cons (stop t : Nat) (e : AreaEvent keys) (es : List (AreaEvent keys))
    (w : Write) : w ∈ (compileLives stop t (e :: es)).out.writes ↔
      (∃ x id lift, e = .write x (some (id, lift)) ∧
        w = ⟨id, t, nextTime stop x (t + 1) es, x.val, lift⟩) ∨
      w ∈ (compileLives stop (t + 1) es).out.writes := by
  cases e with
  | discard => simp [compileLives]
  | query id lo hi p => simp [compileLives]
  | write x payload =>
    cases payload with
    | none => simp [compileLives, timeWrite]
    | some p =>
      rcases p with ⟨id, lift⟩
      rcases lift with ⟨⟨u, v⟩, value⟩
      simp [compileLives, timeWrite, compileLives_next]

theorem compileLives_write_origin (stop base : Nat) (es : List (AreaEvent keys)) (w : Write) :
    w ∈ (compileLives stop base es).out.writes ↔
      ∃ before after x id lift, es = before ++ .write x (some (id, lift)) :: after ∧
        w = ⟨id, base + before.length, nextTime stop x (base + before.length + 1) after, x.val, lift⟩ := by
  induction es generalizing base with
  | nil => simp [compileLives]
  | cons e es ih =>
    rw [compileLives_writes_cons, ih]
    constructor
    · rintro (⟨x, id, lift, rfl, rfl⟩ | ⟨before, after, x, id, lift, hEs, he⟩)
      · exact ⟨[], es, x, id, lift, rfl, by simp⟩
      · refine ⟨e :: before, after, x, id, lift, ?_, ?_⟩
        · simp only [List.cons_append, List.cons.injEq, true_and]; exact hEs
        · simpa only [List.length_cons, Nat.add_right_comm base 1, Nat.add_assoc] using he
    · rintro ⟨before, after, x, id, lift, hEs, he⟩
      cases before with
      | nil =>
        have ⟨he', hEs'⟩ := List.cons.inj (by simpa using hEs : e :: es = .write x (some (id, lift)) :: after)
        subst e
        subst after
        exact Or.inl ⟨x, id, lift, rfl, by simpa using he⟩
      | cons y ys =>
        have hEs' : es = ys ++ .write x (some (id, lift)) :: after :=
          (List.cons.inj (by simpa using hEs : e :: es = y :: (ys ++ .write x (some (id, lift)) :: after))).2
        exact Or.inr ⟨ys, after, x, id, lift, hEs', by
          simpa only [List.length_cons, Nat.add_right_comm base 1, Nat.add_assoc] using he⟩

theorem compileLives_write_current (stop base time : Nat) (es : List (AreaEvent keys)) (w : Write)
    (hStop : time < stop) :
    (w ∈ (compileLives stop base es).out.writes ∧ w.start ≤ time ∧ time < w.stop) ↔
      ∃ before after x id lift, es = before ++ .write x (some (id, lift)) :: after ∧ w.id = id ∧ w.lift = lift ∧
        w.key = x.val ∧ w.start = base + before.length ∧
        w.stop = nextTime stop x (base + before.length + 1) after ∧
        base + before.length ≤ time ∧
        ∀ j e payload, after[j]? = some e → writeInfo e = some (x, payload) → time < base + before.length + 1 + j := by
  constructor
  · rintro ⟨hw, hs, ht⟩
    obtain ⟨before, after, x, id, lift, hEs, rfl⟩ := (compileLives_write_origin stop base es w).mp hw
    exact ⟨before, after, x, id, lift, hEs, rfl, rfl, rfl, rfl, rfl, hs,
      (nextTime_gt stop _ time x after hStop).mp ht⟩
  · rintro ⟨before, after, x, id, lift, hEs, hId, hLift, hKey, hStart, hEnd, hs, ht⟩
    have he : w = ⟨id, base + before.length, nextTime stop x (base + before.length + 1) after, x.val, lift⟩ := by
      cases w
      exact Write.mk.injEq .. |>.mpr ⟨hId, hStart, hEnd, hKey, hLift⟩
    exact ⟨(compileLives_write_origin stop base es w).mpr ⟨before, after, x, id, lift, hEs, he⟩,
      by rwa [hStart], by rw [hEnd]; exact (nextTime_gt stop _ time x after hStop).mpr ht⟩

end ConvexLean.AreaBuckets
