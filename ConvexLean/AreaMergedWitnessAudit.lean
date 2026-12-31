import ConvexLean.AreaMergedWitnesses

/-! The measured two-list sweep equals a stable filter of the old
witnesses. The segment pointer never skips a segment that could contain
the ordinate of a later witness. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped Classical

def witnessSegmentAt {n : Nat} (y : ℝ) : List (BridgeSegment n) → Option (BridgeSegment n)
  | [] => none
  | p :: tail => if (p.top.map fun top => decide (top < y)).getD false then witnessSegmentAt y tail else some p

def witnessSurvives {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (pieces : List (BridgeSegment n)) (w : UpperHullWitness n) : Bool :=
  match witnessSegmentAt w.query.2 pieces with
  | none => false
  | some p =>
    let x := (bridgeLine (lift p.left) (lift p.right)).eval w.query.2
    if isLeft w.site then decide (w.query.1 < x) else decide (x < w.query.1)

private theorem witnessSegmentAt_skip {n : Nat} (p : BridgeSegment n) {x y : ℝ}
    (hxy : x ≤ y) (hSkip : (p.top.map fun top => decide (top < x)).getD false = true) :
    (p.top.map fun top => decide (top < y)).getD false = true := by
  cases h : p.top with
  | none => simp [h] at hSkip
  | some top =>
    have hAt : top < x := by simpa [h] using hSkip
    simpa [h] using hAt.trans_le hxy

theorem filterUpperWitnesses_exact {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (witnesses : List (UpperHullWitness n)) (pieces : List (BridgeSegment n))
    (hSorted : witnesses.Pairwise (fun a b => a.query.2 ≤ b.query.2)) :
    (filterUpperWitnesses lift isLeft witnesses pieces).out = witnesses.filter (witnessSurvives lift isLeft pieces) := by
  induction witnesses generalizing pieces with
  | nil => simp [filterUpperWitnesses]
  | cons w witnesses ih =>
    induction pieces with
    | nil => simp [filterUpperWitnesses, witnessSurvives, witnessSegmentAt]
    | cons p pieces ihPieces =>
      have hTail := ih (p :: pieces) hSorted.of_cons
      by_cases hp : ((p.top.map fun top => decide (top < w.query.2)).getD false) = true
      · simp only [filterUpperWitnesses, ite_eq_left hp]
        rw [ihPieces]
        apply List.filter_congr
        intro v hv
        have hY : w.query.2 ≤ v.query.2 := by
          rcases List.mem_cons.mp hv with he | hv
          · rw [he]
          · exact (List.pairwise_cons.mp hSorted).1 _ hv
        have hLater := witnessSegmentAt_skip p hY hp
        simp only [witnessSurvives, witnessSegmentAt, ite_eq_left hLater]
      · have hW : witnessSegmentAt w.query.2 (p :: pieces) = some p := by
          simp only [witnessSegmentAt, ite_eq_right hp]
        simp only [filterUpperWitnesses, ite_eq_right hp, hTail, List.filter_cons]
        have hDecision : witnessSurvives lift isLeft (p :: pieces) w =
            if isLeft w.site then decide (w.query.1 < (bridgeLine (lift p.left) (lift p.right)).eval w.query.2)
            else decide ((bridgeLine (lift p.left) (lift p.right)).eval w.query.2 < w.query.1) := by
          simp only [witnessSurvives, hW]
        rw [hDecision]
        rfl

theorem filterUpperWitnesses_sorted {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (witnesses : List (UpperHullWitness n)) (pieces : List (BridgeSegment n))
    (hSorted : witnesses.Pairwise (fun a b => a.query.2 ≤ b.query.2)) :
    (filterUpperWitnesses lift isLeft witnesses pieces).out.Pairwise (fun a b => a.query.2 ≤ b.query.2) := by
  rw [filterUpperWitnesses_exact lift isLeft witnesses pieces hSorted]
  exact hSorted.sublist List.filter_sublist

end ConvexLean.AreaEnvelope
