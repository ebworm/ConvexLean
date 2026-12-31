import ConvexLean.OrdinaryProjectedGeometry

/-! Local active-tree cache operations using the original coordinate words.
    The reference cache shape is preserved, including leftmost tie priority. -/
noncomputable section
namespace ConvexLean.OrdinaryProjectedCache

open Cost (Counted)
open GeometricWordSize
open ChainReplacement (Edge)
open MeetingTree (Meeting Tree)
open ShortWordBridge (signed signedLess)
open WordArithmetic (Fraction)

open OrdinaryProjectedGeometry (Operands Realizes)

variable {m n : ℕ}

private def signedSlope (upper : Bool) (a : Fraction) : Fraction :=
  if upper then ⟨-a.num, a.den, a.den_pos⟩ else a

private theorem signedSlope_value (upper : Bool) (a : Fraction) :
    (signedSlope upper a).value = signed upper a.value := by
  cases upper <;> simp [signedSlope, signed, Fraction.value, neg_div]

private def meeting (d : Coordinates n) (G : Operands m n)
    (e : Edge m) : Counted (Option (Meeting m)) :=
  let before := compareRun d (G.x e.1) (G.x e.2)
  if before.out then
    let t := (G.slope e).formula.run d.fraction
    ⟨some ⟨e, (signedSlope G.upper t.out).value⟩, before.steps + t.steps + 16⟩
  else ⟨none, before.steps + 8⟩

private theorem meeting_steps (d : Coordinates n) (G : Operands m n)
    (e : Edge m) : (meeting d G e).steps ≤ 1769472 := by
  have hCmp := compareRun_steps d (G.x e.1) (G.x e.2)
  have hSlope := (G.slope e).operationsBound
  unfold meeting
  dsimp only
  split <;> simp only [WordArithmetic.Expr.run_steps] <;> omega

private theorem meeting_ref (Q : Input m) (d : Coordinates n) (G : Operands m n) (hG : Realizes G d Q) (e : Edge m) :
    (meeting d G e).out = MeetingTree.meeting Q e := by
  have hCmp : (compareRun d (G.x e.1) (G.x e.2)).out = true ↔
      (Q.pt e.1).1 < (Q.pt e.2).1 := by
    rw [compareRun_spec, hG.x e.1, hG.x e.2]
  have hTime : (signedSlope G.upper ((G.slope e).formula.run d.fraction).out).value = Directions.edgeSlope Q e := by
    rw [signedSlope_value, WordArithmetic.Expr.run_out]
    exact hG.slope e
  change (meeting d G e).out = MeetingTree.meeting Q e
  by_cases h : (Q.pt e.1).1 < (Q.pt e.2).1
  · simp only [meeting, MeetingTree.meeting, ite_eq_left (hCmp.mpr h), ite_eq_left h, hTime]
  · simp only [meeting, MeetingTree.meeting, ite_eq_right (mt hCmp.mp h), ite_eq_right h]

private def earlier (d : Coordinates n) (G : Operands m n)
    (a b : Meeting m) : Counted Bool :=
  let less := signedLess G.upper d (G.slope b.pair) (G.slope a.pair)
  ⟨!less.out, less.steps + 8⟩

private theorem earlier_steps (d : Coordinates n) (G : Operands m n)
    (a b : Meeting m) : (earlier d G a b).steps ≤ 1179648 :=
  Nat.add_le_add_right (ShortWordBridge.signedLess_steps _ _ _ _) 8

private theorem earlier_ref (Q : Input m) (d : Coordinates n) (G : Operands m n) (hG : Realizes G d Q)
    (a b : Meeting m) (ha : MeetingTree.meeting Q a.pair = some a)
    (hb : MeetingTree.meeting Q b.pair = some b) :
    (earlier d G a b).out = true ↔ a.time ≤ b.time := by
  have hA := (ShortWordBridge.meeting_edge Q a.pair a ha).2
  have hB := (ShortWordBridge.meeting_edge Q b.pair b hb).2
  let cmp := signedLess G.upper d (G.slope b.pair) (G.slope a.pair)
  have hCmp : cmp.out = true ↔ b.time < a.time := by
    rw [hA, hB,
      ← hG.slope a.pair,
      ← hG.slope b.pair]
    exact ShortWordBridge.signedLess_spec G.upper d _ _
  change (!cmp.out) = true ↔ _
  rw [← not_lt, ← hCmp]
  cases cmp.out <;> decide

def join (d : Coordinates n) (G : Operands m n)
    (a b : Tree m) : Counted (Tree m) :=
  let cache := MeetingTree.combineWith (meeting d G) (earlier d G) a.root b.root
  ⟨.branch a b cache.out, cache.steps + 12⟩

theorem join_ref (Q : Input m) (d : Coordinates n) (G : Operands m n) (hG : Realizes G d Q)
    {a b : Tree m} (ha : MeetingTree.Valid Q a)
    (hb : MeetingTree.Valid Q b) :
    (join d G a b).out = MeetingTree.join Q a b := by
  have eq := MeetingTree.combineWith_ref Q (meeting d G) (earlier d G)
    (meeting_ref Q d G hG) (earlier_ref Q d G hG) a.root b.root
    (fun m h => ((MeetingTree.root_spec ha).2.2.2 m h).2)
    (fun m h => ((MeetingTree.root_spec hb).2.2.2 m h).2)
  exact congrArg (Tree.branch a b) eq

theorem join_steps (d : Coordinates n) (G : Operands m n)
    (a b : Tree m) : (join d G a b).steps ≤ 4200000 := by
  have h := MeetingTree.combineWith_steps (meeting d G) (earlier d G)
    1769472 1179648 (meeting_steps d G) (earlier_steps d G) a.root b.root
  change (MeetingTree.combineWith (meeting d G) (earlier d G) a.root b.root).steps + 12 ≤ _
  exact (Nat.add_le_add_right h 12).trans (by decide)

end ConvexLean.OrdinaryProjectedCache
