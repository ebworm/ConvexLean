import ConvexLean.EmptyTriangleDualSweep
import ConvexLean.EmptyTriangleClockwiseWeight

/-! Mutable links for a clockwise upper-horizon search. The mirrored lower
    horizon can use the same links and the negated slope ordering. -/
namespace ConvexLean.EmptyTriangleClockwiseIndex

open Cost (Counted)
open EmptyTriangleDualSweep (Lines Parents setAt)

inductive Node (n : Nat) where
  | dummy
  | leaf (line : Fin n)
  | joint (line : Fin n)
  deriving DecidableEq, Repr

inductive Edge (n : Nat) where
  | root
  | upper (joint : Fin n)
  | lower (joint : Fin n)
  deriving DecidableEq, Repr

structure Joint (n : Nat) where
  upper : Node n
  lower : Node n
  incoming : Edge n
  stop : Option (Fin n)
  deriving Repr

structure Index (n : Nat) where
  root : Node n
  joints : Vector (Joint n) n
  leaves : Vector (Edge n) n
  dummy : Edge n
  deriving Repr

variable {n : Nat}

def Index.empty (n : Nat) : Index n :=
  ⟨.dummy,Vector.replicate n ⟨.dummy,.dummy,.root,none⟩,Vector.replicate n .root,.root⟩

def Index.child (t : Index n) : Edge n → Node n
  | .root => t.root
  | .upper i => (t.joints.get i).upper
  | .lower i => (t.joints.get i).lower

def Index.parent (t : Index n) : Node n → Edge n
  | .dummy => t.dummy
  | .leaf i => t.leaves.get i
  | .joint i => (t.joints.get i).incoming

def Index.writeChild (t : Index n) (node : Node n) : Edge n → Index n
  | .root => {t with root := node}
  | .upper i => {t with joints := setAt t.joints i {t.joints.get i with upper := node}}
  | .lower i => {t with joints := setAt t.joints i {t.joints.get i with lower := node}}

def Index.writeParent (t : Index n) (edge : Edge n) : Node n → Index n
  | .dummy => {t with dummy := edge}
  | .leaf i => {t with leaves := setAt t.leaves i edge}
  | .joint i => {t with joints := setAt t.joints i {t.joints.get i with incoming := edge}}

def Index.rewire (t : Index n) (edge : Edge n) (node : Node n) : Index n :=
  (t.writeChild node edge).writeParent edge node

def Index.insert (t : Index n) (edge : Edge n) (a : Fin n) (stop : Option (Fin n)) : Index n :=
  let old := t.child edge
  let saved := {t with joints := setAt t.joints a {t.joints.get a with stop := stop}}
  let first := saved.rewire edge (.joint a)
  let second := first.rewire (.upper a) (.leaf a)
  second.rewire (.lower a) old

def Index.removeReady (t : Index n) (a b : Fin n) : Index n :=
  t.rewire (t.parent (.joint a)) (.leaf b)

/-- The next lower slope attaches after all contacts already installed on
    its parent's line. It splits the edge entering that parent's joint. -/
def buildIndex (parents : Parents n) (ordered : List (Fin n)) : Counted (Index n) :=
  let result := ordered.reverse.foldl (fun t a =>
    let p := parents.get a
    t.insert (p.elim .root Edge.upper) a p) (Index.empty n)
  ⟨result,68*ordered.length+20*n+8⟩

structure Hit (n : Nat) where
  edge : Edge n
  stop : Option (Fin n)
  deriving Repr

def reaches (L : Lines n) (a : Fin n) (node : Node n) : Option (Fin n) → Bool
  | none => match node with
    | .joint d => decide (L.slope d < L.slope a)
    | _ => false
  | some p => decide (L.slope a < L.slope p) && match node with
    | .joint d => L.leftTurn a p d
    | _ => true

/-- A dummy edge represents the horizon at positive infinity. Each finite
    descent tests whether the extension meets the current segment before
    the next junction, then proceeds down its upper child if it misses. -/
def descend (L : Lines n) (t : Index n) (a : Fin n) :
    Nat → Edge n → Option (Fin n) → Counted (Option (Hit n))
  | 0, _, _ => ⟨none,4⟩
  | fuel+1, edge, line =>
    let node := t.child edge
    if reaches L a node line then ⟨some ⟨edge,line⟩,24⟩
    else match node with
      | .dummy => ⟨some ⟨edge,none⟩,16⟩
      | .leaf _ => ⟨none,16⟩
      | .joint d =>
        let rest := descend L t a fuel (.upper d) (some d)
        ⟨rest.out,rest.steps+24⟩

def update (L : Lines n) (t : Index n) (a b : Fin n) : Counted (Option (Index n × Option (Fin n))) :=
  let cut := t.removeReady a b
  let found := descend L cut a (n+1) (.lower b) (cut.joints.get b).stop
  ⟨found.out.map (fun hit => (cut.insert hit.edge a hit.stop,hit.stop)),found.steps+64⟩

theorem buildIndex_rate (parents : Parents n) (ordered : List (Fin n)) :
    (buildIndex parents ordered).steps = 68*ordered.length+20*n+8 := rfl

theorem descend_fuel_rate (L : Lines n) (t : Index n) (a : Fin n)
    (fuel : Nat) (edge : Edge n) (line : Option (Fin n)) :
    (descend L t a fuel edge line).steps ≤ 24*fuel+4 := by
  induction fuel generalizing edge line with
  | zero => rfl
  | succ fuel ih =>
    by_cases hit : reaches L a (t.child edge) line = true
    · simp only [descend,ite_eq_left hit]
      omega
    · simp only [descend,ite_eq_right hit]
      cases t.child edge with
      | dummy => change 16 ≤ 24*(fuel+1)+4; omega
      | leaf d => change 16 ≤ 24*(fuel+1)+4; omega
      | joint d =>
        have h := ih (.upper d) (some d)
        change (descend L t a fuel (.upper d) (some d)).steps+24 ≤ 24*(fuel+1)+4
        omega

end ConvexLean.EmptyTriangleClockwiseIndex
