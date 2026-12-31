import ConvexLean.EmptyTriangleClockwiseMirror
import ConvexLean.EmptyTriangleClockwiseShift

namespace ConvexLean.EmptyTriangleClockwiseIndex

open Cost (Counted)
open EmptyTriangleDualSweep (Lines State Parents setAt initialCut ready bayStop emit)

variable {n : Nat}

structure SweepState (n : Nat) where
  cut : State n
  upper : Index n
  lower : Index n

def initialSweep (L : Lines n) (ordered : List (Fin n)) : Counted (SweepState n) :=
  let cut := initialCut L ordered
  let upper := buildIndex cut.out.upper ordered
  let lower := buildIndex cut.out.lower ordered.reverse
  ⟨⟨cut.out,upper.out,lower.out⟩,cut.steps+upper.steps+lower.steps+16*ordered.length+12⟩

def commit (s : State n) (i : Nat) (a b : Fin n) (rest : List Nat) (up down : Option (Fin n)) : State n :=
  let output := setAt (setAt s.output a (b::s.output.get a)) b (a::s.output.get b)
  let order := (s.order.setIfInBounds i b).setIfInBounds (i+1) a
  let pending := if i = 0 then i::(i+1)::rest else (i-1)::i::(i+1)::rest
  ⟨order,setAt s.upper a up,setAt s.lower b down,pending,output,s.crossed+1⟩

def clockEmit (L : Lines n) (s : SweepState n) (i : Nat) (a b : Fin n) (rest : List Nat) : Counted (SweepState n) :=
  let upper := update L s.upper a b
  let lower := update (reverseLines L) s.lower b a
  match upper.out, lower.out with
  | some (u,up),some (l,down) =>
    ⟨⟨commit s.cut i a b rest up down,u,l⟩,upper.steps+lower.steps+64⟩
  | _,_ => ⟨{s with cut := {s.cut with pending := rest}},upper.steps+lower.steps+32⟩

def clockTick (L : Lines n) (s : SweepState n) : Counted (SweepState n) :=
  match s.cut.pending with
  | [] => ⟨s,4⟩
  | i::rest =>
    match s.cut.order[i]?,s.cut.order[i+1]? with
    | some a,some b =>
      if ready L s.cut a b then clockEmit L s i a b rest
      else ⟨{s with cut := {s.cut with pending := rest}},24⟩
    | _,_ => ⟨{s with cut := {s.cut with pending := rest}},24⟩

def clockRun (L : Lines n) : Nat → SweepState n → Counted (SweepState n)
  | 0,s => ⟨s,4⟩
  | fuel+1,s =>
    if s.cut.pending.isEmpty then ⟨s,4⟩
    else
      let first := clockTick L s
      let later := clockRun L fuel first.out
      ⟨later.out,first.steps+later.steps+8⟩

def clockRows (L : Lines n) (ordered : List (Fin n)) : Counted (Vector (List (Fin n)) n) :=
  let start := initialSweep L ordered
  let result := clockRun L (4*(n*n)+n+1) start.out
  ⟨result.out.cut.output.map List.reverse,start.steps+result.steps+16*result.out.cut.crossed+16*n+8⟩

theorem commit_eq_emit (L : Lines n) (s : State n) (i : Nat) (a b : Fin n) (rest : List Nat) :
    commit s i a b rest
      (bayStop L true s.upper a (n+1) s.order[i+2]?).out
      (bayStop L false s.lower b (n+1) (if i = 0 then none else s.order[i-1]?)).out =
      (emit L s i a b rest).out := rfl

theorem clockEmit_refines (L : Lines n) (s : SweepState n) (i : Nat) (a b : Fin n) (rest : List Nat)
    {u l : Index n} {up down : Option (Fin n)}
    (hU : (update L s.upper a b).out = some (u,up))
    (hL : (update (reverseLines L) s.lower b a).out = some (l,down))
    (hUpper : up = (bayStop L true s.cut.upper a (n+1) s.cut.order[i+2]?).out)
    (hLower : down = (bayStop L false s.cut.lower b (n+1) (if i = 0 then none else s.cut.order[i-1]?)).out) :
    (clockEmit L s i a b rest).out = ⟨(emit L s.cut i a b rest).out,u,l⟩ := by
  simp only [clockEmit,hU,hL,hUpper,hLower,commit_eq_emit]

end ConvexLean.EmptyTriangleClockwiseIndex
