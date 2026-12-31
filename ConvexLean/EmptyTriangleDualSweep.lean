import ConvexLean.EmptyTriangleDualHorizon
import Init.Data.Vector.Lemmas

/-! Indexed elementary steps of a dual topological sweep. The moving line
    follows the two horizon paths until it meets the boundary again. -/
namespace ConvexLean.EmptyTriangleDualSweep

open Cost (Counted)
open EmptyTriangleDualHorizon (Contacts initialUpper initialLower)

variable {n : Nat}

structure Lines (n : Nat) where
  slope : Fin n → Int
  leftTurn : Fin n → Fin n → Fin n → Bool

abbrev Parents (n : Nat) := Vector (Option (Fin n)) n

def setAt {A : Type} (row : Vector A n) (i : Fin n) (x : A) : Vector A n :=
  row.set i.val x i.isLt

@[simp] theorem get_setAt {A : Type} (row : Vector A n) (i j : Fin n) (x : A) :
    (setAt row i x).get j = if j = i then x else row.get j := by
  by_cases he : j = i
  · subst j
    change (row.set i.val x i.isLt)[i.val] = _
    simp
  · have hn : i.val ≠ j.val := fun h => he (Fin.ext h.symm)
    change (row.set i.val x i.isLt)[j.val] = _
    simp [Vector.getElem_set_ne _ _ hn,he]
    rfl

/-- An upper path follows successively steeper lines. The lower path uses
    the opposite slope test and the same crossing comparison. -/
def bayStop (L : Lines n) (upper : Bool) (parents : Parents n) (moving : Fin n) :
    Nat → Option (Fin n) → Counted (Option (Fin n))
  | 0, _ => ⟨none,4⟩
  | _+1, none => ⟨none,4⟩
  | fuel+1, some line =>
    let parent := parents.get line
    let passes := if upper then decide (L.slope moving < L.slope line)
      else decide (L.slope line < L.slope moving)
    let crossesHere := passes && (parent.elim true fun next => L.leftTurn moving line next)
    if crossesHere then ⟨some line,24⟩
    else
      let later := bayStop L upper parents moving fuel parent
      ⟨later.out,later.steps+24⟩

theorem bayStop_fuel_rate (L : Lines n) (upper : Bool) (parents : Parents n) (moving : Fin n)
    (fuel : Nat) (first : Option (Fin n)) : (bayStop L upper parents moving fuel first).steps ≤ 24*fuel+4 := by
  induction fuel generalizing first with
  | zero => rfl
  | succ fuel ih =>
    cases first with
    | none => simp [bayStop]
    | some i =>
      have h := ih (parents.get i)
      by_cases hit : ((if upper then decide (L.slope moving < L.slope i)
        else decide (L.slope i < L.slope moving)) &&
          ((parents.get i).elim true fun next => L.leftTurn moving i next)) = true
      · simp only [bayStop,ite_eq_left hit]
        omega
      · simp only [bayStop,ite_eq_right hit]
        omega

structure State (n : Nat) where
  order : Array (Fin n)
  upper : Parents n
  lower : Parents n
  pending : List Nat
  output : Vector (List (Fin n)) n
  crossed : Nat

def nextCrossing (L : Lines n) (s : State n) (a : Fin n) : Option (Fin n) :=
  match s.upper.get a, s.lower.get a with
  | none, lower => lower
  | upper, none => upper
  | some u, some l => if L.leftTurn a l u then some u else some l

def ready (L : Lines n) (s : State n) (a b : Fin n) : Bool :=
  decide (L.slope a < L.slope b) && (nextCrossing L s a == some b) && (nextCrossing L s b == some a)

def replaceContact (rows : Contacts (Fin n)) (empty : Parents n) : Parents n :=
  rows.foldl (fun tbl r => setAt tbl r.1 r.2) empty

def initialCut (L : Lines n) (slopeOrdered : List (Fin n)) : Counted (State n) :=
  let up := initialUpper L.leftTurn slopeOrdered
  let down := initialLower L.leftTurn slopeOrdered
  let empty := Vector.replicate n none
  let u := replaceContact up.out.2 empty
  let l := replaceContact (down.out.2.map fun (a,b) => (OrderDual.ofDual a,b.map OrderDual.ofDual)) empty
  ⟨⟨slopeOrdered.toArray,u,l,(List.range n).reverse,Vector.replicate n [],0⟩,
    up.steps+down.steps+72*slopeOrdered.length+32*n+16⟩

def emit (L : Lines n) (s : State n) (i : Nat) (a b : Fin n) (rest : List Nat) : Counted (State n) :=
  let up := bayStop L true s.upper a (n+1) s.order[i+2]?
  let down := bayStop L false s.lower b (n+1) (if i = 0 then none else s.order[i-1]?)
  let output := setAt (setAt s.output a (b::s.output.get a)) b (a::s.output.get b)
  let order := (s.order.setIfInBounds i b).setIfInBounds (i+1) a
  let pending := if i = 0 then i::(i+1)::rest else (i-1)::i::(i+1)::rest
  ⟨⟨order,setAt s.upper a up.out,setAt s.lower b down.out,pending,output,s.crossed+1⟩,up.steps+down.steps+64⟩

/-- Inspect one candidate crossing. A stale candidate is discarded. -/
def tick (L : Lines n) (s : State n) : Counted (State n) :=
  match s.pending with
  | [] => ⟨s,4⟩
  | i::rest =>
    match s.order[i]?, s.order[i+1]? with
    | some a, some b =>
      if ready L s a b then emit L s i a b rest
      else ⟨{s with pending := rest},24⟩
    | _, _ => ⟨{s with pending := rest},24⟩

def run (L : Lines n) : Nat → State n → Counted (State n)
  | 0, s => ⟨s,4⟩
  | fuel+1, s =>
    if s.pending.isEmpty then ⟨s,4⟩
    else
      let here := tick L s
      let rest := run L fuel here.out
      ⟨rest.out,here.steps+rest.steps+8⟩

def sweepRows (L : Lines n) (ordered : List (Fin n)) : Counted (Vector (List (Fin n)) n) :=
  let start := initialCut L ordered
  let result := run L (4*(n*n)+n+1) start.out
  ⟨result.out.output.map List.reverse,start.steps+result.steps+16*result.out.crossed+16*n+8⟩

end ConvexLean.EmptyTriangleDualSweep
