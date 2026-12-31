import ConvexLean.OrdinaryMarkedActivation

/-! Local active-tree cache operations using the original coordinate words.
    The reference cache shape is preserved, including leftmost tie priority. -/
noncomputable section
namespace ConvexLean.OrdinaryWordCache

open Cost (Counted)
open GeometricWordSize
open ChainReplacement (Edge)
open MeetingTree (Meeting Tree)
open ShortWordBridge (PreparedRank Cut CutSpells activeFrame originEdge signed signedLess)
open WordArithmetic (Fraction)

variable {n : ℕ}

private def slopeOperand {P : Input n} (R : PreparedRank P) (tag : Bool) (cut : Cut n) (e : Edge n) : Operand n :=
  .markedSlope tag cut (originEdge R e)

private def signedSlope (upper : Bool) (a : Fraction) : Fraction :=
  if upper then ⟨-a.num, a.den, a.den_pos⟩ else a

private theorem signedSlope_value (upper : Bool) (a : Fraction) :
    (signedSlope upper a).value = signed upper a.value := by
  cases upper <;> simp [signedSlope, signed, Fraction.value, neg_div]

private def meeting (d : Coordinates n) {P : Input n} (R : PreparedRank P) (tag upper : Bool) (cut : Cut n)
    (e : Edge n) : Counted (Option (Meeting n)) :=
  let before := compareRun d (.markedX tag cut (R.origin e.1)) (.markedX tag cut (R.origin e.2))
  if before.out then
    let t := (slopeOperand R tag cut e).formula.run d.fraction
    ⟨some ⟨e, (signedSlope upper t.out).value⟩, before.steps + t.steps + 16⟩
  else ⟨none, before.steps + 8⟩

private theorem meeting_steps (d : Coordinates n) {P : Input n} (R : PreparedRank P) (tag upper : Bool) (cut : Cut n)
    (e : Edge n) : (meeting d R tag upper cut e).steps ≤ 1769472 := by
  have hCmp := compareRun_steps d (.markedX tag cut (R.origin e.1)) (.markedX tag cut (R.origin e.2))
  have hSlope := (slopeOperand R tag cut e).operationsBound
  unfold meeting
  dsimp only
  split <;> simp only [WordArithmetic.Expr.run_steps] <;> omega

private theorem meeting_ref (P : Input n) (d : Coordinates n) (hd : d.Realizes P) (R : PreparedRank P)
    (tag upper : Bool) (mark : PackedCounts.Mark n) (cut : Cut n) (hCut : CutSpells d tag cut mark) (e : Edge n) :
    (meeting d R tag upper cut e).out = MeetingTree.meeting (activeFrame R tag mark upper) e := by
  let Q := activeFrame R tag mark upper
  have hCmp : (compareRun d (.markedX tag cut (R.origin e.1)) (.markedX tag cut (R.origin e.2))).out = true ↔
      (Q.pt e.1).1 < (Q.pt e.2).1 := by
    rw [compareRun_spec, ShortWordBridge.marked_x_reference P R d hd tag upper mark cut hCut e.1,
      ShortWordBridge.marked_x_reference P R d hd tag upper mark cut hCut e.2]
  have hTime : (signedSlope upper ((slopeOperand R tag cut e).formula.run d.fraction).out).value = Directions.edgeSlope Q e := by
    rw [signedSlope_value, WordArithmetic.Expr.run_out]
    exact (ShortWordBridge.marked_slope_reference P R d hd tag upper mark cut hCut e).symm
  change (meeting d R tag upper cut e).out = MeetingTree.meeting Q e
  by_cases h : (Q.pt e.1).1 < (Q.pt e.2).1
  · simp only [meeting, MeetingTree.meeting, ite_eq_left (hCmp.mpr h), ite_eq_left h, hTime]
  · simp only [meeting, MeetingTree.meeting, ite_eq_right (mt hCmp.mp h), ite_eq_right h]

private def earlier (d : Coordinates n) {P : Input n} (R : PreparedRank P) (tag upper : Bool) (cut : Cut n)
    (a b : Meeting n) : Counted Bool :=
  let less := signedLess upper d (slopeOperand R tag cut b.pair) (slopeOperand R tag cut a.pair)
  ⟨!less.out, less.steps + 8⟩

private theorem earlier_steps (d : Coordinates n) {P : Input n} (R : PreparedRank P) (tag upper : Bool) (cut : Cut n)
    (a b : Meeting n) : (earlier d R tag upper cut a b).steps ≤ 1179648 :=
  Nat.add_le_add_right (ShortWordBridge.signedLess_steps _ _ _ _) 8

private theorem earlier_ref (P : Input n) (d : Coordinates n) (hd : d.Realizes P) (R : PreparedRank P)
    (tag upper : Bool) (mark : PackedCounts.Mark n) (cut : Cut n) (hCut : CutSpells d tag cut mark)
    (a b : Meeting n) (ha : MeetingTree.meeting (activeFrame R tag mark upper) a.pair = some a)
    (hb : MeetingTree.meeting (activeFrame R tag mark upper) b.pair = some b) :
    (earlier d R tag upper cut a b).out = true ↔ a.time ≤ b.time := by
  let Q := activeFrame R tag mark upper
  have hA := (ShortWordBridge.meeting_edge Q a.pair a ha).2
  have hB := (ShortWordBridge.meeting_edge Q b.pair b hb).2
  let cmp := signedLess upper d (slopeOperand R tag cut b.pair) (slopeOperand R tag cut a.pair)
  have hCmp : cmp.out = true ↔ b.time < a.time := by
    rw [hA, hB,
      ShortWordBridge.marked_slope_reference P R d hd tag upper mark cut hCut a.pair,
      ShortWordBridge.marked_slope_reference P R d hd tag upper mark cut hCut b.pair]
    exact ShortWordBridge.signedLess_spec upper d _ _
  change (!cmp.out) = true ↔ _
  rw [← not_lt, ← hCmp]
  cases cmp.out <;> decide

def join (d : Coordinates n) {P : Input n} (R : PreparedRank P) (tag upper : Bool) (cut : Cut n)
    (a b : Tree n) : Counted (Tree n) :=
  let cache := MeetingTree.combineWith (meeting d R tag upper cut) (earlier d R tag upper cut) a.root b.root
  ⟨.branch a b cache.out, cache.steps + 12⟩

theorem join_ref (P : Input n) (d : Coordinates n) (hd : d.Realizes P) (R : PreparedRank P)
    (tag upper : Bool) (mark : PackedCounts.Mark n) (cut : Cut n) (hCut : CutSpells d tag cut mark)
    {a b : Tree n} (ha : MeetingTree.Valid (activeFrame R tag mark upper) a)
    (hb : MeetingTree.Valid (activeFrame R tag mark upper) b) :
    (join d R tag upper cut a b).out = MeetingTree.join (activeFrame R tag mark upper) a b := by
  let Q := activeFrame R tag mark upper
  have eq := MeetingTree.combineWith_ref Q (meeting d R tag upper cut) (earlier d R tag upper cut)
    (meeting_ref P d hd R tag upper mark cut hCut) (earlier_ref P d hd R tag upper mark cut hCut) a.root b.root
    (fun m h => ((MeetingTree.root_spec ha).2.2.2 m h).2)
    (fun m h => ((MeetingTree.root_spec hb).2.2.2 m h).2)
  exact congrArg (Tree.branch a b) eq

theorem join_steps (d : Coordinates n) {P : Input n} (R : PreparedRank P) (tag upper : Bool) (cut : Cut n)
    (a b : Tree n) : (join d R tag upper cut a b).steps ≤ 4200000 := by
  have h := MeetingTree.combineWith_steps (meeting d R tag upper cut) (earlier d R tag upper cut)
    1769472 1179648 (meeting_steps d R tag upper cut) (earlier_steps d R tag upper cut) a.root b.root
  change (MeetingTree.combineWith (meeting d R tag upper cut) (earlier d R tag upper cut) a.root b.root).steps + 12 ≤ _
  exact (Nat.add_le_add_right h 12).trans (by decide)

end ConvexLean.OrdinaryWordCache
