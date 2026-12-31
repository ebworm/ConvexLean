import ConvexLean.EmptyTriangleClockwiseGeometry

namespace ConvexLean.EmptyTriangleClockwiseIndex

open EmptyTriangleDualBayGeometry (crossing)

variable {n : Nat} {P : Input n}

theorem EditContext.timed_context {edge slot : Edge n} {line stop : Option (Fin n)}
    {before after old new : Shape n} {right : Option ℝ}
    (hEdit : EditContext slot stop old new edge line before after)
    (hBefore : before.Timed P line right) :
    ∃ cutRight, old.Timed P stop cutRight ∧ (new.Timed P stop cutRight → after.Timed P line right) := by
  induction hEdit generalizing right with
  | here => exact ⟨right,hBefore,id⟩
  | upper hEdit hEdge hSibling hJoints ih =>
    obtain ⟨r,hOld,hNew⟩ := ih hBefore.2.1
    exact ⟨r,hOld,fun hp => ⟨hBefore.1,hNew hp,hBefore.2.2⟩⟩
  | lower hEdit hEdge hSibling hJoints ih =>
    obtain ⟨r,hOld,hNew⟩ := ih hBefore.2.2
    exact ⟨r,hOld,fun hp => ⟨hBefore.1,hBefore.2.1,hNew hp⟩⟩

theorem Shape.split_time {target : Shape n} {line : Option (Fin n)} {right : Option ℝ}
    (a : Fin n) (hRight : Earlier (line.map (crossing P a)) right)
    (hLeft : target.Timed P line (line.map (crossing P a))) :
    (Shape.fork a (.leaf a) target).Timed P line right :=
  ⟨hRight,True.intro,hLeft⟩

inductive HitWindow (P : Input n) (a : Fin n) (hit : Hit n) :
    Shape n → Edge n → Option (Fin n) → Option ℝ → Prop where
  | here {target edge line right} : hit.edge = edge → hit.stop = line →
      Earlier (line.map (crossing P a)) right → target.Timed P line (line.map (crossing P a)) →
      HitWindow P a hit target edge line right
  | down {edge line right i upper lower} :
      HitWindow P a hit upper (.upper i) (some i) (line.map (crossing P i)) →
      HitWindow P a hit (.fork i upper lower) edge line right

theorem HitWindow.windows {a : Fin n} {hit : Hit n} {edge : Edge n} {line : Option (Fin n)}
    {shape : Shape n} {right : Option ℝ} (hHit : HitWindow P a hit shape edge line right) :
    ∃ (target : Shape n) (bound : Option ℝ) (depth : Nat),
      UpperCut shape target depth ∧ (Shape.fork a (.leaf a) target).Timed P hit.stop bound := by
  induction hHit with
  | here hEdge hStop hRight hLeft =>
    exact ⟨_,_,0,.here,by rw [hStop]; exact Shape.split_time a hRight hLeft⟩
  | down h ih =>
    obtain ⟨target,bound,depth,hCut,hTime⟩ := ih
    exact ⟨target,bound,depth+1,.higher hCut,hTime⟩

end ConvexLean.EmptyTriangleClockwiseIndex
