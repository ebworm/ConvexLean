import ConvexLean.GeometricWordSize
import ConvexLean.RankInput
import ConvexLean.ShortStartsComplete

/-! Interpret the actual short-word registers as formulas over the original
point indices, including the reflected chain search in a finite frame. -/

noncomputable section

namespace ConvexLean.ShortWordBridge

open Cost (Counted)
open GeometricWordSize
open ChainReplacement (Edge Entry get key)

variable {n : Nat}

abbrev PreparedRank (P : Input n) := RankInput.Ranked (CoordinateCost.run P).out

def originEdge {P : Input n} (R : PreparedRank P) (e : Edge n) : Endpoints n :=
  (R.origin e.1, R.origin e.2)

theorem precheck_orientation_word (P : Input n) (d : Coordinates n) (hd : d.Realizes P)
    (a b c : Fin n) :
    ((Operand.turn a b c).formula.run d.fraction).out.value = orient (P.pt a) (P.pt b) (P.pt c) := by
  rw [WordArithmetic.Expr.run_out]
  change (orientExpr (fixedPoint a) (fixedPoint b) (fixedPoint c)).value d = _
  rw [orientExpr_value, fixedPoint_value d P hd, fixedPoint_value d P hd, fixedPoint_value d P hd]
  exact orient_shear _ _ _ _

theorem precheck_nonzero_word (P : Input n) (d : Coordinates n) (hd : d.Realizes P)
    (a b c : Fin n) :
    orient (P.pt a) (P.pt b) (P.pt c) ≠ 0 ↔
      ((Operand.turn a b c).formula.run d.fraction).out.num ≠ 0 := by
  let f := ((Operand.turn a b c).formula.run d.fraction).out
  have h := precheck_orientation_word P d hd a b c
  rw [← h]
  change f.value ≠ 0 ↔ f.num ≠ 0
  simp [WordArithmetic.Fraction.value, div_eq_zero_iff, f.value_den_pos.ne']

theorem fixedPoint_ranked (P : Input n) (R : PreparedRank P) (d : Coordinates n)
    (hd : d.Realizes P) (i : Fin n) :
    (fixedPoint (R.origin i)).value d = R.input.pt i := by
  rw [fixedPoint_value d P hd, ← CoordinateCost.run_out P]
  rfl

theorem basePoint_ranked (P : Input n) (R : PreparedRank P) (d : Coordinates n)
    (hd : d.Realizes P) (tag : Bool) (i : Fin n) :
    (basePoint tag (R.origin i)).value d = (StartWindows.inRun R.input tag).pt i := by
  rw [basePoint_value d P hd, ← CoordinateCost.run_out P]
  cases tag <;> rfl

theorem rank_sort_word (P : Input n) (d : Coordinates n) (hd : d.Realizes P) (a b : Fin n) :
    RankInput.byHorizontal (CoordinateCost.run P).out a b =
      !(compareRun d (.markedX false none b) (.markedX false none a)).out := by
  have ht := compareRun_spec d (Operand.markedX false none b) (Operand.markedX false none a)
  change (compareRun d (.markedX false none b) (.markedX false none a)).out = true ↔
    ((fixedPoint b).value d).1 < ((fixedPoint a).value d).1 at ht
  rw [fixedPoint_value d P hd, fixedPoint_value d P hd, ← CoordinateCost.run_out P] at ht
  cases he : (compareRun d (.markedX false none b) (.markedX false none a)).out with
  | false =>
    have hle := le_of_not_gt (fun h => Bool.noConfusion (he.symm.trans (ht.mpr h)))
    simp [RankInput.byHorizontal, hle]
  | true =>
    have hn := not_le_of_gt (ht.mp he)
    simp [RankInput.byHorizontal, hn]

theorem baseSlope_ranked (P : Input n) (R : PreparedRank P) (d : Coordinates n)
    (hd : d.Realizes P) (tag : Bool) (e : Edge n) :
    (slopeExpr (basePoint tag (R.origin e.1)) (basePoint tag (R.origin e.2))).value d =
      Directions.edgeSlope (StartWindows.inRun R.input tag) e := by
  rw [slopeExpr_value, basePoint_ranked P R d hd, basePoint_ranked P R d hd]
  rfl

abbrev Cut (n : Nat) := Option (Endpoints n × Endpoints n)

def CutSpells (d : Coordinates n) (tag : Bool) (cut : Cut n) (mark : PackedCounts.Mark n) : Prop :=
  mark.slope = cut.map fun (lo, hi) => (midpointExpr tag lo hi).value d

theorem finite_cut_references (P : Input n) (R : PreparedRank P) (d : Coordinates n)
    (hd : d.Realizes P) (tag : Bool) (mark : StartWindows.Mark n)
    (hm : mark ∈ StartWindows.globalMarks (StartWindows.inRun R.input tag)) :
    ∃ cut, CutSpells d tag (some cut) (ShortMark.finite mark) := by
  obtain ⟨a, ha, b, hb, _, _, hSlope⟩ := (StartWindows.globalMarks_mem _ _).mp hm
  obtain ⟨e, _, he⟩ := Finset.mem_image.mp ha
  obtain ⟨f, _, hf⟩ := Finset.mem_image.mp hb
  refine ⟨(originEdge R e, originEdge R f), ?_⟩
  change some mark.slope = some ((midpointExpr tag (originEdge R e) (originEdge R f)).value d)
  congr 1
  rw [midpointExpr_value, ← slopeExpr_value, ← slopeExpr_value]
  simp only [originEdge, baseSlope_ranked P R d hd, he, hf]
  exact hSlope

def activeFrame {P : Input n} (R : PreparedRank P) (tag : Bool)
    (mark : PackedCounts.Mark n) (upper : Bool) : Input n :=
  let base := mark.frame (StartWindows.inRun R.input tag)
  if upper then ShortMark.reflected base else base

theorem marked_frame_reference (P : Input n) (R : PreparedRank P) (d : Coordinates n)
    (hd : d.Realizes P) (tag : Bool) (mark : PackedCounts.Mark n) (cut : Cut n)
    (hcut : CutSpells d tag cut mark) (i : Fin n) :
    (marked tag cut (R.origin i)).value d = (activeFrame R tag mark false).pt i := by
  cases cut with
  | none =>
    have he : mark.slope = none := hcut
    simpa [marked, activeFrame, PackedCounts.Mark.frame, he] using basePoint_ranked P R d hd tag i
  | some edge =>
    obtain ⟨lo, hi⟩ := edge
    have he : mark.slope = some ((midpointExpr tag lo hi).value d) := hcut
    simp [marked, frameExpr_value, basePoint_ranked P R d hd, activeFrame, PackedCounts.Mark.frame, he, framed]

def signed (upper : Bool) (value : ℝ) : ℝ := if upper then -value else value

theorem marked_x_reference (P : Input n) (R : PreparedRank P) (d : Coordinates n)
    (hd : d.Realizes P) (tag upper : Bool) (mark : PackedCounts.Mark n) (cut : Cut n)
    (hcut : CutSpells d tag cut mark) (i : Fin n) :
    (Operand.markedX tag cut (R.origin i)).formula.value d = ((activeFrame R tag mark upper).pt i).1 := by
  have h := congrArg Prod.fst (marked_frame_reference P R d hd tag mark cut hcut i)
  cases upper <;> exact h

theorem marked_slope_reference (P : Input n) (R : PreparedRank P) (d : Coordinates n)
    (hd : d.Realizes P) (tag upper : Bool) (mark : PackedCounts.Mark n) (cut : Cut n)
    (hcut : CutSpells d tag cut mark) (e : Edge n) :
    Directions.edgeSlope (activeFrame R tag mark upper) e =
      signed upper ((Operand.markedSlope tag cut (originEdge R e)).formula.value d) := by
  simp only [Operand.formula, slopeExpr_value, originEdge, marked_frame_reference P R d hd tag mark cut hcut]
  cases upper with
  | false => rfl
  | true =>
    let Q := activeFrame R tag mark false
    change slope (reflect (Q.pt e.1)) (reflect (Q.pt e.2)) = -slope (Q.pt e.1) (Q.pt e.2)
    simp only [slope, reflect]
    rw [show -(Q.pt e.2).2 - -(Q.pt e.1).2 = -((Q.pt e.2).2 - (Q.pt e.1).2) by ring, neg_div]

theorem marked_line_reference (P : Input n) (R : PreparedRank P) (d : Coordinates n)
    (hd : d.Realizes P) (tag upper : Bool) (mark : PackedCounts.Mark n) (cut : Cut n)
    (hcut : CutSpells d tag cut mark) (e : Edge n) (i : Fin n) :
    ChainReplacement.lineAt (activeFrame R tag mark upper) i
      (Directions.edgeSlope (activeFrame R tag mark upper) e) =
      signed upper ((Operand.markedRay tag cut (originEdge R e) (R.origin i)).formula.value d) := by
  rw [marked_slope_reference P R d hd tag upper mark cut hcut]
  simp only [Operand.formula, rayExpr_value, slopeExpr_value, originEdge,
    marked_frame_reference P R d hd tag mark cut hcut]
  cases upper with
  | false => simp [activeFrame, ChainReplacement.lineAt, RaySearch.intercept, signed]
  | true =>
    simp [activeFrame, ChainReplacement.lineAt, RaySearch.intercept, ShortMark.reflected, reflect, signed]
    ring

theorem stored_entry_edge (Q : Input n) (p q : Fin n) (level : Nat)
    (hx : Function.Injective fun i => (Q.pt i).1) {entry : Entry n}
    (he : get (FastChains.tables Q Finset.univ p ⊥ (level + 1)).out.1 q = some entry) :
    ∃ u, entry.prev = some u ∧ entry.last = key Q (u, q) := by
  obtain ⟨u, hu⟩ := (FastChains.next_from_scores hx (FastChains.tables_score Q Finset.univ p ⊥ hx level)).2.1 q entry he
  obtain ⟨_, _, _, _, _, rfl⟩ := (ChainReplacement.candidate_iff _ _ _ _ _ _).mp hu
  exact ⟨u, rfl, rfl⟩

theorem activation_edge (Q : Input n) (p : Fin n) (level : Nat)
    (hx : Function.Injective fun i => (Q.pt i).1) (a : DynamicSweep.Activation n)
    (ha : a ∈ (DynamicSweep.prepare (FastChains.tables Q Finset.univ p ⊥ (level + 1)).out.1).out) :
    ∃ u, a.time = Directions.edgeSlope Q (u, a.vertex) := by
  obtain ⟨c, hGet, hLast⟩ := DynamicSweep.threshold_iff.mp ((DynamicSweep.prepare_membership _ _).mp ha)
  obtain ⟨u, _, hKey⟩ := stored_entry_edge Q p a.vertex level hx hGet
  exact ⟨u, by simpa [key] using hLast.symm.trans hKey⟩

theorem meeting_edge (Q : Input n) (e : Edge n) (m : MeetingTree.Meeting n)
    (hm : MeetingTree.meeting Q e = some m) :
    m.pair = e ∧ m.time = Directions.edgeSlope Q e := by
  unfold MeetingTree.meeting at hm
  split at hm
  · cases hm
    exact ⟨rfl, rfl⟩
  · simp at hm

theorem actual_layer_last_word (P : Input n) (R : PreparedRank P) (d : Coordinates n)
    (hd : d.Realizes P) (tag upper : Bool) (mark : PackedCounts.Mark n) (cut : Cut n)
    (hcut : CutSpells d tag cut mark) (q : Fin n) (level : Nat)
    (hx : Function.Injective fun i => ((activeFrame R tag mark upper).pt i).1)
    {entry : Entry n}
    (he : get (FastChains.tables (activeFrame R tag mark upper) Finset.univ
      mark.point ⊥ (level + 1)).out.1 q = some entry) :
    ∃ u, entry.prev = some u ∧ entry.last =
      (signed upper ((Operand.markedSlope tag cut (originEdge R (u, q))).formula.value d) :
        ChainReplacement.Threshold) := by
  obtain ⟨u, hp, he⟩ := stored_entry_edge _ _ _ _ hx he
  refine ⟨u, hp, ?_⟩
  rw [he, key, marked_slope_reference P R d hd tag upper mark cut hcut]

def signedLess (upper : Bool) (d : Coordinates n) (left right : Operand n) : Counted Bool :=
  if upper then compareRun d right left else compareRun d left right

theorem signedLess_spec (upper : Bool) (d : Coordinates n) (left right : Operand n) :
    (signedLess upper d left right).out = true ↔
      signed upper (left.formula.value d) < signed upper (right.formula.value d) := by
  cases upper <;> simp [signedLess, signed, compareRun_spec, neg_lt_neg_iff]

theorem signedLess_steps (upper : Bool) (d : Coordinates n) (left right : Operand n) :
    (signedLess upper d left right).steps ≤ 1179640 := by
  cases upper
  · exact compareRun_steps d left right
  · exact compareRun_steps d right left

def statusCompare (upper after : Bool) (d : Coordinates n) (a b ax bx : Operand n) : Counted Bool :=
  let less := signedLess upper d a b
  let greater := signedLess upper d b a
  let tie := if after then compareRun d bx ax else compareRun d ax bx
  ⟨less.out || (!greater.out && tie.out), less.steps + greater.steps + tie.steps + 12⟩

theorem statusCompare_steps (upper after : Bool) (d : Coordinates n) (a b ax bx : Operand n) :
    (statusCompare upper after d a b ax bx).steps ≤ 3538932 := by
  have hl := signedLess_steps upper d a b
  have hg := signedLess_steps upper d b a
  have ht := compareRun_steps d ax bx
  have ht' := compareRun_steps d bx ax
  cases after <;> simp only [statusCompare, Bool.false_eq_true, ite_false, ite_true] <;> omega

private theorem status_order {a b : ℝ} {tie : Prop} :
    a < b ∨ (¬ b < a) ∧ tie ↔ a ≤ b ∧ (a = b → tie) := by
  constructor
  · rintro (hlt | ⟨hle, ht⟩)
    · exact ⟨hlt.le, fun hEq => (hlt.ne hEq).elim⟩
    · exact ⟨le_of_not_gt hle, fun _ => ht⟩
  · rintro ⟨hle, hTie⟩
    rcases lt_or_eq_of_le hle with hlt | he
    · exact Or.inl hlt
    · exact Or.inr ⟨not_lt_of_ge hle, hTie he⟩

theorem statusCompare_spec (upper after : Bool) (d : Coordinates n) (first second fx sx : Operand n) :
    (statusCompare upper after d first second fx sx).out = true ↔
      let a := signed upper (first.formula.value d)
      let b := signed upper (second.formula.value d)
      a ≤ b ∧ (a = b → if after then sx.formula.value d < fx.formula.value d else fx.formula.value d < sx.formula.value d) := by
  have hn : (!(signedLess upper d second first).out) = true ↔
      ¬ signed upper (second.formula.value d) < signed upper (first.formula.value d) := by
    rw [← signedLess_spec upper d second first]
    cases (signedLess upper d second first).out <;> decide
  cases after <;>
    simp only [statusCompare, Bool.false_eq_true, ite_false, ite_true, Bool.or_eq_true, Bool.and_eq_true,
      hn, signedLess_spec, compareRun_spec] <;> exact status_order

theorem actual_status_word (P : Input n) (R : PreparedRank P) (d : Coordinates n)
    (hd : d.Realizes P) (tag upper after : Bool) (mark : PackedCounts.Mark n) (cut : Cut n)
    (hcut : CutSpells d tag cut mark) (e : Edge n) (a b : Fin n) :
    (statusCompare upper after d
      (.markedRay tag cut (originEdge R e) (R.origin a))
      (.markedRay tag cut (originEdge R e) (R.origin b))
      (.markedX tag cut (R.origin a)) (.markedX tag cut (R.origin b))).out = true ↔
      let Q := activeFrame R tag mark upper
      let time := Directions.edgeSlope Q e
      if after then MeetingTree.After Q time a b else MeetingTree.Before Q time a b := by
  rw [statusCompare_spec]
  dsimp only
  rw [← marked_line_reference P R d hd tag upper mark cut hcut e a,
    ← marked_line_reference P R d hd tag upper mark cut hcut e b,
    marked_x_reference P R d hd tag upper mark cut hcut a,
    marked_x_reference P R d hd tag upper mark cut hcut b]
  cases after <;> rfl

theorem bounded_integer_counter {n wordBits degree count : Nat}
    (hBits : n ≤ 2 ^ wordBits) (hCount : count ≤ n ^ degree) :
    count ≤ 2 ^ (wordBits * degree) := by
  rw [Nat.pow_mul]
  exact hCount.trans (Nat.pow_le_pow_left hBits degree)

end ConvexLean.ShortWordBridge
