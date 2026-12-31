import ConvexLean.EmptySparseWords

/-! Integer-backed assembly for the slope-indexed ray search tables. A
stored key is a pair of vertex IDs. Comparisons evaluate just the fixed
secant formulas, and the rows carry winner IDs and natural-number offsets. -/
namespace ConvexLean.EmptySparseWords

open Cost (Counted)
open GeometricWordSize WordArithmetic RaySearch RayOracle

variable {n : ℕ} {V : Type*}

def keyOperand (rev : Bool) (p : Fin n) (id : V → Fin n) (key : V × V) : Operand n :=
  .secant rev p (id key.1, id key.2)

noncomputable def keyValue (d : Coordinates n) (rev : Bool) (p : Fin n) (id : V → Fin n)
    (key : V × V) : ℝ :=
  (keyOperand rev p id key).formula.value d

theorem keyValue_eq_slope [LinearOrder V] {d : Coordinates n} {rev : Bool} {p : Fin n}
    {id : V → Fin n} {T : Terrain V} (h : TerrainRealizes T d rev p id) (key : V × V) :
    keyValue d rev p id key = slope (T.pt key.1) (T.pt key.2) :=
  secant_value h key.1 key.2

theorem key_indices_fit (id : V → Fin n) {bits : ℕ} (hn : n ≤ 2 ^ bits)
    (key : V × V) :
    (id key.1).val < 2 ^ bits ∧ (id key.2).val < 2 ^ bits :=
  ⟨(id key.1).isLt.trans_le hn, (id key.2).isLt.trans_le hn⟩

variable (d : Coordinates n) (rev : Bool) (p : Fin n) (id : V → Fin n)

theorem key_comparison_products_fit {B : ℤ} (hB : 2 ≤ B)
    (hInput : ∀ s, (d.fraction s).Fits B) (a b : V × V) :
    let av := (keyOperand rev p id a).formula.eval d.fraction
    let bv := (keyOperand rev p id b).formula.eval d.fraction
    |av.num * bv.den| ≤ heightBound B 16 ^ 2 ∧ |bv.num * av.den| ≤ heightBound B 16 ^ 2 :=
  compareRun_products d hB hInput (keyOperand rev p id a) (keyOperand rev p id b)

private def keyLT (a b : V × V) : Counted Bool :=
  compareRun d (keyOperand rev p id a) (keyOperand rev p id b)

private def keyLE (a b : V × V) : Counted Bool :=
  compareLERun d (keyOperand rev p id a) (keyOperand rev p id b)

private theorem keyLT_iff (a b : V × V) :
    (keyLT d rev p id a b).out = true ↔ keyValue d rev p id a < keyValue d rev p id b :=
  compareRun_spec ..

private theorem keyLE_iff (a b : V × V) :
    (keyLE d rev p id a b).out = true ↔ keyValue d rev p id a ≤ keyValue d rev p id b :=
  compareLERun_spec ..

private theorem keyLT_steps (a b : V × V) : (keyLT d rev p id a b).steps ≤ 1179640 :=
  compareRun_steps ..

private theorem keyLE_steps (a b : V × V) : (keyLE d rev p id a b).steps ≤ 1179641 :=
  compareLERun_steps ..

def mergeWordSecants : List (V × V) → List (V × V) → Counted (List (V × V))
  | [], ys => ⟨ys, 4⟩
  | xs, [] => ⟨xs, 4⟩
  | x :: xs, y :: ys =>
    let c := keyLT d rev p id x y
    if c.out then
      let rest := mergeWordSecants xs (y :: ys)
      ⟨x :: rest.out, rest.steps + c.steps + 16⟩
    else
      let c' := keyLT d rev p id y x
      if c'.out then
        let rest := mergeWordSecants (x :: xs) ys
        ⟨y :: rest.out, rest.steps + c.steps + c'.steps + 16⟩
      else
        let rest := mergeWordSecants xs ys
        ⟨x :: rest.out, rest.steps + c.steps + c'.steps + 16⟩
termination_by xs ys => xs.length + ys.length
decreasing_by
  all_goals simp_wf
  omega

theorem mergeWordSecants_bounds (xs ys : List (V × V)) :
    let ans := mergeWordSecants d rev p id xs ys
    ans.out.length ≤ xs.length + ys.length ∧
      ans.steps ≤ 2360000 * (xs.length + ys.length) + 4 := by
  induction xs generalizing ys with
  | nil => simp [mergeWordSecants]
  | cons x xs ih =>
    induction ys with
    | nil => simp [mergeWordSecants]
    | cons y ys ihY =>
      have hX := keyLT_steps d rev p id x y
      have hY := keyLT_steps d rev p id y x
      by_cases hxy : (keyLT d rev p id x y).out = true
      · obtain ⟨hLen,hCost⟩ := ih (y :: ys)
        constructor <;> simp only [mergeWordSecants, hxy, ite_true, List.length_cons] at * <;> omega
      · by_cases hyx : (keyLT d rev p id y x).out = true
        · obtain ⟨hLen,hCost⟩ := ihY
          constructor <;> simp only [mergeWordSecants, hxy, hyx, Bool.false_eq_true, ite_false,
            ite_true, List.length_cons] at * <;> omega
        · obtain ⟨hLen,hCost⟩ := ih ys
          constructor <;> simp only [mergeWordSecants, hxy, hyx, Bool.false_eq_true, ite_false,
            List.length_cons] at * <;> omega

theorem mergeWordSecants_refines (xs ys : List (V × V)) :
    (mergeWordSecants d rev p id xs ys).out.map (keyValue d rev p id) =
      (RayMerge.merge (xs.map (keyValue d rev p id)) (ys.map (keyValue d rev p id))).out := by
  induction xs generalizing ys with
  | nil => simp [mergeWordSecants, RayMerge.merge]
  | cons x xs ih =>
    induction ys with
    | nil => simp [mergeWordSecants, RayMerge.merge]
    | cons y ys ihY =>
      by_cases hxy : (keyLT d rev p id x y).out = true
      · have he := (keyLT_iff d rev p id x y).mp hxy
        simpa only [mergeWordSecants, hxy, ite_true, List.map_cons, RayMerge.merge,
          ite_eq_left he, List.cons.injEq, true_and] using ih (y :: ys)
      · have he : ¬ keyValue d rev p id x < keyValue d rev p id y :=
          fun h => hxy ((keyLT_iff d rev p id x y).mpr h)
        by_cases hyx : (keyLT d rev p id y x).out = true
        · have he' := (keyLT_iff d rev p id y x).mp hyx
          simpa only [mergeWordSecants, hxy, hyx, Bool.false_eq_true, ite_false, ite_true, List.map_cons,
            RayMerge.merge, ite_eq_right he, ite_eq_left he', List.cons.injEq, true_and] using ihY
        · have he' : ¬ keyValue d rev p id y < keyValue d rev p id x :=
            fun h => hyx ((keyLT_iff d rev p id y x).mpr h)
          simpa only [mergeWordSecants, hxy, hyx, Bool.false_eq_true, ite_false, List.map_cons,
            RayMerge.merge, ite_eq_right he, ite_eq_right he', List.cons.injEq, true_and] using ih ys

def mergeWordKeys (left right : List (V × V)) (bridge : Option (V × V)) :
    Counted (List (V × V)) :=
  let children := mergeWordSecants d rev p id left right
  let keys := mergeWordSecants d rev p id children.out bridge.toList
  ⟨keys.out, children.steps + keys.steps + 4⟩

theorem mergeWordKeys_bounds (left right : List (V × V)) (bridge : Option (V × V)) :
    let keys := mergeWordKeys d rev p id left right bridge
    keys.out.length ≤ left.length + right.length + 1 ∧
      keys.steps ≤ 4720000 * (left.length + right.length) + 2360012 := by
  let children := mergeWordSecants d rev p id left right
  obtain ⟨hl,hs⟩ := mergeWordSecants_bounds d rev p id left right
  obtain ⟨hl',hs'⟩ := mergeWordSecants_bounds d rev p id children.out bridge.toList
  have hb : bridge.toList.length ≤ 1 := by cases bridge <;> simp
  change children.out.length ≤ _ at hl
  change children.steps ≤ _ at hs
  constructor
  · change (mergeWordSecants d rev p id children.out bridge.toList).out.length ≤ _
    omega
  · change children.steps + (mergeWordSecants d rev p id children.out bridge.toList).steps + 4 ≤ _
    omega

theorem mergeWordKeys_refines (left right : List (V × V)) (bridge : Option (V × V)) :
    (mergeWordKeys d rev p id left right bridge).out.map (keyValue d rev p id) =
      (RayAssembly.mergeKeys (left.map (keyValue d rev p id)) (right.map (keyValue d rev p id))
        (bridge.map (keyValue d rev p id))).out := by
  unfold mergeWordKeys RayAssembly.mergeKeys
  simp only [mergeWordSecants_refines]
  cases bridge <;> rfl

private def advanceWord (event : V × V) : List (V × V) → Counted (ℕ × List (V × V))
  | [] => ⟨(0, []), 4⟩
  | x :: xs =>
    let cmp := keyLE d rev p id x event
    ⟨if cmp.out then (1, xs) else (0, x :: xs), cmp.steps + 8⟩

private theorem advanceWord_steps (event : V × V) (xs : List (V × V)) :
    (advanceWord d rev p id event xs).steps ≤ 1179649 := by
  cases xs with
  | nil => simp [advanceWord]
  | cons x xs => exact Nat.add_le_add_right (keyLE_steps d rev p id x event) _

private noncomputable def advanceDecoded (event : ℝ) : List ℝ → ℕ × List ℝ
  | [] => (0, [])
  | x :: xs => if x ≤ event then (1, xs) else (0, x :: xs)

private theorem advanceWord_refines (event : V × V) (xs : List (V × V)) :
    let ans := (advanceWord d rev p id event xs).out
    (ans.1, ans.2.map (keyValue d rev p id)) =
      advanceDecoded (keyValue d rev p id event) (xs.map (keyValue d rev p id)) := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    by_cases h : (keyLE d rev p id x event).out = true
    · simp [advanceWord, advanceDecoded, h, (keyLE_iff d rev p id x event).mp h]
    · have he : ¬ keyValue d rev p id x ≤ keyValue d rev p id event :=
        fun ht => h ((keyLE_iff d rev p id x event).mpr ht)
      simp [advanceWord, advanceDecoded, h, he]

private def rankZeroWinner (bridge : Option (V × V)) (left right : Option V) : Option V :=
  match left, right with
  | none, r => r
  | some l, none => some l
  | some l, some r => if bridge.isSome then some r else some l

private def pickWordWinner (bridge : Option (V × V)) (event : V × V) (left right : Option V) :
    Counted (Option V) :=
  match left, right with
  | none, r => ⟨r, 4⟩
  | some l, none => ⟨some l, 4⟩
  | some l, some r =>
    match bridge with
    | none => ⟨some l, 4⟩
    | some b =>
      let cmp := keyLE d rev p id b event
      ⟨if cmp.out then some l else some r, cmp.steps + 8⟩

private theorem pickWordWinner_steps (bridge : Option (V × V)) (event : V × V) (left right : Option V) :
    (pickWordWinner d rev p id bridge event left right).steps ≤ 1179649 := by
  cases left <;> cases right <;> cases bridge <;> simp only [pickWordWinner]
  all_goals first | decide | exact Nat.add_le_add_right (keyLE_steps d rev p id _ _) _

private theorem pickWordWinner_refines (bridge : Option (V × V)) (event : V × V) (left right : Option V) :
    (pickWordWinner d rev p id bridge event left right).out =
      pickWinner (bridge.map (keyValue d rev p id)) (keyValue d rev p id event) left right := by
  cases left with
  | none => rfl
  | some l =>
    cases right with
    | none => rfl
    | some r =>
      cases bridge with
      | none => simp [pickWordWinner, pickWinner]
      | some b =>
        by_cases h : (keyLE d rev p id b event).out = true
        · simp [pickWordWinner, pickWinner, h, (keyLE_iff d rev p id b event).mp h]
        · have he : ¬ keyValue d rev p id b ≤ keyValue d rev p id event :=
            fun ht => h ((keyLE_iff d rev p id b event).mpr ht)
          simp [pickWordWinner, pickWinner, h, he]

def transferWordRows (left right : ℕ → Option V) (bridge : Option (V × V)) :
    List (V × V) → List (V × V) → List (V × V) → ℕ → ℕ → Counted (List (Row V))
  | [], _, _, _, _ => ⟨[], 4⟩
  | event :: tail, lk, rk, li, ri =>
    let l := advanceWord d rev p id event lk
    let r := advanceWord d rev p id event rk
    let li' := li + l.out.1
    let ri' := ri + r.out.1
    let winner := pickWordWinner d rev p id bridge event (left li') (right ri')
    let rest := transferWordRows left right bridge tail l.out.2 r.out.2 li' ri'
    ⟨⟨winner.out, li', ri'⟩ :: rest.out, l.steps + r.steps + winner.steps + rest.steps + 48⟩

theorem transferWordRows_steps (left right : ℕ → Option V) (bridge : Option (V × V))
    (parent lk rk : List (V × V)) (li ri : ℕ) :
    (transferWordRows d rev p id left right bridge parent lk rk li ri).steps ≤
      3540000 * parent.length + 4 := by
  induction parent generalizing lk rk li ri with
  | nil => simp [transferWordRows]
  | cons event tail ih =>
    let l := advanceWord d rev p id event lk
    let r := advanceWord d rev p id event rk
    let li' := li + l.out.1
    let ri' := ri + r.out.1
    have hL : l.steps ≤ 1179649 := advanceWord_steps d rev p id event lk
    have hR : r.steps ≤ 1179649 := advanceWord_steps d rev p id event rk
    have hWinner := pickWordWinner_steps d rev p id bridge event (left li') (right ri')
    have hRest := ih l.out.2 r.out.2 li' ri'
    change l.steps + r.steps + (pickWordWinner d rev p id bridge event (left li') (right ri')).steps +
      (transferWordRows d rev p id left right bridge tail l.out.2 r.out.2 li' ri').steps + 48 ≤ _
    simp only [List.length_cons]
    omega

theorem transferWordRows_refines [LinearOrder V] (left right : Table V) (bridge : Option (V × V))
    (parent lk rk : List (V × V)) (li ri : ℕ) :
    (transferWordRows d rev p id left.lookup right.lookup bridge parent lk rk li ri).out =
      (RayRows.transfer left right (bridge.map (keyValue d rev p id))
        (parent.map (keyValue d rev p id)) (lk.map (keyValue d rev p id))
        (rk.map (keyValue d rev p id)) li ri).out := by
  induction parent generalizing lk rk li ri with
  | nil => rfl
  | cons event tail ih =>
    let value := keyValue d rev p id
    let l := (advanceWord d rev p id event lk).out
    let r := (advanceWord d rev p id event rk).out
    let decodeL := advanceDecoded (value event) (lk.map value)
    let decodeR := advanceDecoded (value event) (rk.map value)
    have hL : (l.1, l.2.map value) = decodeL := advanceWord_refines d rev p id event lk
    have hR : (r.1, r.2.map value) = decodeR := advanceWord_refines d rev p id event rk
    simp only [List.map_cons, transferWordRows, RayRows.transfer]
    change ⟨(pickWordWinner d rev p id bridge event (left.lookup (li+l.1))
        (right.lookup (ri+r.1))).out, li+l.1, ri+r.1⟩ ::
        (transferWordRows d rev p id left.lookup right.lookup bridge tail l.2 r.2
          (li+l.1) (ri+r.1)).out =
      ⟨pickWinner (bridge.map value) (value event) (left.lookup (li+decodeL.1))
        (right.lookup (ri+decodeR.1)), li+decodeL.1, ri+decodeR.1⟩ ::
        (RayRows.transfer left right (bridge.map value) (tail.map value) decodeL.2 decodeR.2
          (li+decodeL.1) (ri+decodeR.1)).out
    rw [← hL, ← hR]
    simp only [pickWordWinner_refines, ih]
    rfl

def assembleWordRows (left right : ℕ → Option V) (bridge : Option (V × V))
    (lk rk : List (V × V)) : Counted (List (V × V) × Array (Row V)) :=
  let parent := mergeWordKeys d rev p id lk rk bridge
  let rows := transferWordRows d rev p id left right bridge parent.out lk rk 0 0
  let first : Row V := ⟨rankZeroWinner bridge (left 0) (right 0), 0, 0⟩
  ⟨(parent.out, (first :: rows.out).toArray), parent.steps + rows.steps + 16 * (parent.out.length + 1) + 16⟩

theorem assembleWordRows_steps (left right : ℕ → Option V) (bridge : Option (V × V))
    (lk rk : List (V × V)) :
    (assembleWordRows d rev p id left right bridge lk rk).steps ≤
      8300000 * (lk.length + rk.length + 1) := by
  let parent := mergeWordKeys d rev p id lk rk bridge
  obtain ⟨hLen,hMerge⟩ := mergeWordKeys_bounds d rev p id lk rk bridge
  have hRows := transferWordRows_steps d rev p id left right bridge parent.out lk rk 0 0
  change parent.out.length ≤ _ at hLen
  change parent.steps ≤ _ at hMerge
  change parent.steps + (transferWordRows d rev p id left right bridge parent.out lk rk 0 0).steps +
    16 * (parent.out.length + 1) + 16 ≤ _
  omega

private theorem rankZeroWinner_refines (bridge : Option (V × V)) (left right : Option V) :
    rankZeroWinner bridge left right =
      pickWinner (bridge.map (keyValue d rev p id))
        ((bridge.map (keyValue d rev p id)).getD 0 - 1) left right := by
  have hBelow (b : V × V) : ¬ keyValue d rev p id b ≤ keyValue d rev p id b - 1 := by linarith
  cases left <;> cases right <;> cases bridge <;> simp [rankZeroWinner, pickWinner, hBelow]

theorem assembleWordRows_refines [LinearOrder V] (left right : Table V) (bridge : Option (V × V))
    (lk rk : List (V × V)) (hLK : (lk.map (keyValue d rev p id)).Pairwise (· < ·))
    (hRK : (rk.map (keyValue d rev p id)).Pairwise (· < ·)) :
    let word := (assembleWordRows d rev p id left.lookup right.lookup bridge lk rk).out
    let real := (RayAssembly.assembleLinear left right (bridge.map (keyValue d rev p id))
      (lk.map (keyValue d rev p id)) (rk.map (keyValue d rev p id)) hLK hRK).out
    word.1.map (keyValue d rev p id) = real.1 ∧
      real.2 = .branch real.2.marks word.2 left right := by
  intro word real
  let value := keyValue d rev p id
  let parent := (mergeWordKeys d rev p id lk rk bridge).out
  let realKeys := (RayAssembly.mergeKeys (lk.map value) (rk.map value) (bridge.map value)).out
  have hKeys : parent.map value = realKeys := mergeWordKeys_refines d rev p id lk rk bridge
  refine ⟨hKeys, ?_⟩
  simp only [real, RayAssembly.assembleLinear, Table.marks, word, assembleWordRows, RayRows.linearRows,
    Table.branch.injEq, true_and, and_true]
  change (⟨pickWinner (bridge.map value) ((bridge.map value).getD 0 - 1) (left.lookup 0) (right.lookup 0), 0, 0⟩ ::
        (RayRows.transfer left right (bridge.map value) realKeys (lk.map value) (rk.map value) 0 0).out).toArray =
    (⟨rankZeroWinner bridge (left.lookup 0) (right.lookup 0), 0, 0⟩ ::
        (transferWordRows d rev p id left.lookup right.lookup bridge parent lk rk 0 0).out).toArray
  rw [rankZeroWinner_refines d rev p id, transferWordRows_refines d rev p id, hKeys]

end ConvexLean.EmptySparseWords
