import ConvexLean.AreaBoundaryCursor

/-! A bridge follows two current boundary pieces until their next break
or until its line meets a west or east boundary. Each test is affine in
the ordinate and takes a constant number of arithmetic operations. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)

def WithinEnd (bound : Option ℝ) (y : ℝ) : Prop :=
  match bound with
  | none => True
  | some top => y ≤ top

def earlierEnd : Option ℝ → Option ℝ → Option ℝ
  | none, b => b
  | some a, none => some a
  | some a, some b => some (min a b)

theorem earlierEnd_within (a b : Option ℝ) (y : ℝ) :
    WithinEnd (earlierEnd a b) y ↔ WithinEnd a y ∧ WithinEnd b y := by
  cases a <;> cases b <;> simp [earlierEnd, WithinEnd, le_min_iff]

def AffineLine.exitTime (low high : AffineLine) : Option ℝ :=
  if high.slope < low.slope then some ((high.intercept - low.intercept) / (low.slope - high.slope)) else none

theorem AffineLine.exitTime_spec (low high : AffineLine) {start y : ℝ}
    (hInitial : low.eval start ≤ high.eval start) (hAfter : start ≤ y) :
    WithinEnd (low.exitTime high) y ↔ low.eval y ≤ high.eval y := by
  by_cases h : high.slope < low.slope
  · simp only [AffineLine.exitTime, ite_eq_left h, WithinEnd, le_div_iff₀ (sub_pos.mpr h), AffineLine.eval]
    constructor <;> intro hh <;> nlinarith only [hh]
  · have hM : low.slope ≤ high.slope := le_of_not_gt h
    have hGrowth := mul_nonneg (sub_nonneg.mpr hM) (sub_nonneg.mpr hAfter)
    simp only [AffineLine.exitTime, ite_eq_right h, WithinEnd, true_iff]
    unfold AffineLine.eval at hInitial ⊢
    nlinarith only [hInitial, hGrowth]

def BoundaryPiece.westAllows {V : Type*} (piece : BoundaryPiece V) (y x : ℝ) : Prop :=
  match piece.west with
  | none => True
  | some bound => bound.line.eval y ≤ x

def BoundaryPiece.eastAllows {V : Type*} (piece : BoundaryPiece V) (y x : ℝ) : Prop :=
  match piece.east with
  | none => True
  | some bound => x ≤ bound.line.eval y

def BoundaryPiece.allows {V : Type*} (piece : BoundaryPiece V) (y x : ℝ) : Prop :=
  WithinEnd piece.endsAt y ∧ piece.westAllows y x ∧ piece.eastAllows y x

def BoundaryPiece.bridgeExit {V : Type*} (piece : BoundaryPiece V) (bridge : AffineLine) : Counted (Option ℝ) :=
  let west := piece.west.bind (fun bound => bound.line.exitTime bridge)
  let east := piece.east.bind (fun bound => bridge.exitTime bound.line)
  ⟨earlierEnd piece.endsAt (earlierEnd west east), 52⟩

theorem BoundaryPiece.bridgeExit_spec {V : Type*} (piece : BoundaryPiece V) (bridge : AffineLine) {start y : ℝ}
    (hInitial : piece.allows start (bridge.eval start)) (hAfter : start ≤ y) :
    WithinEnd (piece.bridgeExit bridge).out y ↔ piece.allows y (bridge.eval y) := by
  have hWest : WithinEnd (piece.west.bind fun bound => bound.line.exitTime bridge) y ↔
      piece.westAllows y (bridge.eval y) := by
    cases hp : piece.west with
    | none => simp [hp, WithinEnd, BoundaryPiece.westAllows]
    | some bound =>
      have hStart : bound.line.eval start ≤ bridge.eval start := by
        simpa only [BoundaryPiece.westAllows, hp] using hInitial.2.1
      simpa only [hp, Option.bind_some, BoundaryPiece.westAllows] using bound.line.exitTime_spec bridge hStart hAfter
  have hEast : WithinEnd (piece.east.bind fun bound => bridge.exitTime bound.line) y ↔
      piece.eastAllows y (bridge.eval y) := by
    cases hp : piece.east with
    | none => simp [hp, WithinEnd, BoundaryPiece.eastAllows]
    | some bound =>
      have hStart : bridge.eval start ≤ bound.line.eval start := by
        simpa only [BoundaryPiece.eastAllows, hp] using hInitial.2.2
      simpa only [hp, Option.bind_some, BoundaryPiece.eastAllows] using bridge.exitTime_spec bound.line hStart hAfter
  simp only [BoundaryPiece.bridgeExit, earlierEnd_within, hWest, hEast, BoundaryPiece.allows]

def bridgeNextEvent {V : Type*} (left right : BoundaryPiece V) (bridge : AffineLine) : Counted (Option ℝ) :=
  let a := left.bridgeExit bridge
  let b := right.bridgeExit bridge
  ⟨earlierEnd a.out b.out, a.steps + b.steps + 8⟩

theorem bridgeNextEvent_verified {V : Type*} (left right : BoundaryPiece V) (bridge : AffineLine) {start : ℝ}
    (hL : left.allows start (bridge.eval start)) (hR : right.allows start (bridge.eval start)) :
    let step := bridgeNextEvent left right bridge
    (∀ y, start ≤ y →
      (WithinEnd step.out y ↔ left.allows y (bridge.eval y) ∧ right.allows y (bridge.eval y))) ∧
      step.steps = 112 := by
  constructor
  · intro y hy
    simp only [bridgeNextEvent, earlierEnd_within, left.bridgeExit_spec bridge hL hy,
      right.bridgeExit_spec bridge hR hy]
  · rfl

end ConvexLean.AreaEnvelope
