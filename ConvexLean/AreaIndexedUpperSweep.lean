import ConvexLean.AreaIndexedBridgeStop
import ConvexLean.AreaIndexedBridgeEvent
import ConvexLean.AreaUpperMergeSweep

/-! The upward bridge chain with its concrete indexed contact provider.
Each transition updates the boundary cursors, returned side rows, and
stamps in the same execution. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)
open scoped Classical

structure IndexedUpperSweepState (n : Nat) where
  rows : Array (BoundaryCursorData (Fin n))
  contacts : Array (List (Fin n))
  marks : Array Nat
  stamp : Nat
  y : ℝ
  left : Fin n
  right : Fin n

structure IndexedUpperTransition (n : Nat) where
  state : IndexedUpperSweepState n
  segment : Option (BridgeSegment n)
  continues : Bool
  complete : Bool
  contactWork : Nat

def stepIndexedUpperSweep {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (isLeft : Fin n → Bool) (s : IndexedUpperSweepState n) : Counted (IndexedUpperTransition n) :=
  let line := bridgeLine (lift s.left) (lift s.right)
  let cursor := advanceIndexedBridge s.rows s.y line s.left s.right
  let after := {s with rows := cursor.out.rows}
  match cursor.out.pieces, cursor.out.top with
  | none, _ => ⟨⟨after, none, false, false, 0⟩, cursor.steps + 36⟩
  | some _, none => ⟨⟨after, some ⟨s.left, s.right, s.y, none⟩, false, true, 0⟩, cursor.steps + 36⟩
  | some _, some next =>
    if s.y < next then
      let q : Point := (line.eval next, next)
      let leftCap := value q (lift s.left)
      let rightCap := value q (lift s.right)
      let leftEligible := fun i => isLeft i && decide (value q (lift i) = leftCap)
      let rightEligible := fun i => !isLeft i && decide (value q (lift i) = rightCap)
      let event := prepareIndexedBridgeEvent lift hX next s.stamp isLeft leftEligible rightEligible
        cursor.out.rows s.contacts s.marks s.left s.right
      let piece := some ⟨s.left, s.right, s.y, some next⟩
      let updated : IndexedUpperSweepState n :=
        ⟨event.out.cursors, event.out.contacts, event.out.event.marks, s.stamp + 4, next, s.left, s.right⟩
      match event.out.event.outgoing with
      | none => ⟨⟨updated, piece, false, false, event.steps⟩, cursor.steps + event.steps + 68⟩
      | some bridge =>
        let state := {updated with left := bridge.left, right := bridge.right}
        ⟨⟨state, piece, true, false, event.steps⟩, cursor.steps + event.steps + 68⟩
    else ⟨⟨after, none, false, false, 0⟩, cursor.steps + 36⟩

structure IndexedUpperSweepRun (n : Nat) where
  state : IndexedUpperSweepState n
  segments : List (BridgeSegment n)
  complete : Bool
  events : Nat
  contactWork : Nat

def runIndexedUpperSweep {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (isLeft : Fin n → Bool) : Nat → IndexedUpperSweepState n → Counted (IndexedUpperSweepRun n)
  | 0, s => ⟨⟨s, [], false, 0, 0⟩, 4⟩
  | fuel + 1, s =>
    let here := stepIndexedUpperSweep lift hX isLeft s
    if here.out.continues then
      let tail := runIndexedUpperSweep lift hX isLeft fuel here.out.state
      ⟨⟨tail.out.state, here.out.segment.toList ++ tail.out.segments, tail.out.complete,
        tail.out.events + 1, here.out.contactWork + tail.out.contactWork⟩, here.steps + tail.steps + 16⟩
    else ⟨⟨here.out.state, here.out.segment.toList, here.out.complete, 1, here.out.contactWork⟩, here.steps + 16⟩

def startIndexedUpperSweep {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (isLeft : Fin n → Bool) (sites : List (Fin n)) (rows : Array (BoundaryCursorData (Fin n)))
    (start : ℝ) (fuel : Nat) : Counted (Option (IndexedUpperSweepRun n)) :=
  let bridge := prepareSpatialBridge lift hX start isLeft sites
  match bridge.out with
  | none => ⟨none, bridge.steps + 12⟩
  | some b =>
    let q : Point := (b.abscissa, start)
    let leftCap := value q (lift b.left)
    let rightCap := value q (lift b.right)
    let leftEligible := fun i => isLeft i && decide (value q (lift i) = leftCap)
    let rightEligible := fun i => !isLeft i && decide (value q (lift i) = rightCap)
    let contact := prepareIndexedBridgeEvent lift hX start 1 isLeft leftEligible rightEligible rows
      (Array.replicate n []) (Array.replicate n 0) b.left b.right
    match contact.out.event.outgoing with
    | none => ⟨none, bridge.steps + contact.steps + 16 * n + 48⟩
    | some first =>
      let state : IndexedUpperSweepState n :=
        ⟨contact.out.cursors, contact.out.contacts, contact.out.event.marks, 5, start, first.left, first.right⟩
      let sweep := runIndexedUpperSweep lift hX isLeft fuel state
      ⟨some sweep.out, bridge.steps + contact.steps + sweep.steps + 16 * n + 48⟩

end ConvexLean.AreaEnvelope
