import ConvexLean.OrdinaryWindowWidths

/-! A projected work set keeps local vertex indices and reads coordinate
    formulae through the original input ranks. -/
noncomputable section
namespace ConvexLean.OrdinaryProjectedGeometry

open GeometricWordSize
open ShortWordBridge (PreparedRank activeFrame Cut CutSpells signed originEdge)
open ChainReplacement (Edge lineAt)
open StartWindows (Slice inRun)

structure Operands (m n : ℕ) where
  upper : Bool
  x : Fin m → Operand n
  slope : Edge m → Operand n
  ray : Edge m → Fin m → Operand n

structure Realizes {m n : ℕ} (G : Operands m n) (d : Coordinates n) (Q : Input m) : Prop where
  x : ∀ u, (G.x u).formula.value d = (Q.pt u).1
  slope : ∀ e, signed G.upper ((G.slope e).formula.value d) = Directions.edgeSlope Q e
  ray : ∀ e u, signed G.upper ((G.ray e u).formula.value d) = lineAt Q u (Directions.edgeSlope Q e)

variable {n : ℕ}

def localFrame {P : Input n} (R : PreparedRank P) (tag : Bool) (W : Slice n) : Operands W.count n :=
  let origin := fun u => R.origin (W.embed u)
  ⟨false, fun u => .markedX tag none (origin u),
    fun e => .markedSlope tag none (origin e.1, origin e.2),
    fun e u => .markedRay tag none (origin e.1, origin e.2) (origin u)⟩

theorem localFrame_realizes (P : Input n) (R : PreparedRank P) (d : Coordinates n) (hd : d.Realizes P)
    (tag : Bool) (W : Slice n) : Realizes (localFrame R tag W) d (W.input (inRun R.input tag)) := by
  let Q := W.input (inRun R.input tag)
  let origin := fun u => R.origin (W.embed u)
  have hPoint (u : Fin W.count) : (basePoint tag (origin u)).value d = Q.pt u :=
    OrdinaryWordCoverage.windowPoint_word P R d hd tag W u
  refine ⟨fun u => congrArg Prod.fst (hPoint u), ?_, ?_⟩
  · intro e
    exact OrdinaryWordCoverage.windowSlope_word P R d hd tag W e.1 e.2
  · intro e u
    change (rayExpr (slopeExpr (basePoint tag (origin e.1)) (basePoint tag (origin e.2)))
      (basePoint tag (origin u))).value d = lineAt Q u (Directions.edgeSlope Q e)
    simp only [rayExpr_value, slopeExpr_value, hPoint] <;> rfl

def markedFrame {Q : Input n} (R : RankInput.Ranked Q) (tag upper : Bool) (cut : Cut n) : Operands n n :=
  ⟨upper, fun u => .markedX tag cut (R.origin u),
    fun e => .markedSlope tag cut (R.origin e.1, R.origin e.2),
    fun e u => .markedRay tag cut (R.origin e.1, R.origin e.2) (R.origin u)⟩

theorem markedFrame_realizes (P : Input n) (R : PreparedRank P) (d : Coordinates n) (hd : d.Realizes P)
    (tag upper : Bool) (mark : PackedCounts.Mark n) (cut : Cut n) (hc : CutSpells d tag cut mark) :
    Realizes (markedFrame R tag upper cut) d (activeFrame R tag mark upper) :=
  ⟨ShortWordBridge.marked_x_reference P R d hd tag upper mark cut hc,
    fun e => (ShortWordBridge.marked_slope_reference P R d hd tag upper mark cut hc e).symm,
    fun e u => (ShortWordBridge.marked_line_reference P R d hd tag upper mark cut hc e u).symm⟩

end ConvexLean.OrdinaryProjectedGeometry
