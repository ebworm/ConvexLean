import ConvexLean.PolygonMonotoneCertified

/-! Triangulate a list of monotone pieces in time linear in its total chain
length. Each component's faces are copied once when forming the final list. -/

namespace ConvexLean.PolygonVisibility.MonotoneTriangulation

open Cost (Counted)
open scoped Topology
noncomputable section

variable {n : ℕ} {P : Input n}

structure Piece (n : ℕ) where
  left : Fin n
  right : Fin n
  lower : List (Fin n)
  upper : List (Fin n)

def Piece.mass (p : Piece n) : ℕ := p.lower.length+p.upper.length

def Piece.boundary (p : Piece n) : List (Fin n) :=
  counterclockwiseLoop p.left p.right p.lower p.upper

def Piece.triangulate (P : Input n) (p : Piece n) : Counted (List (BoundaryTriangle n)) :=
  run P p.left p.right p.lower p.upper

structure Piece.Certified (P : Input n) (p : Piece n) (R : Set Point) : Prop where
  compact : IsCompact R
  exterior : IsPreconnected Rᶜ
  separated : chainSeparated P p.left p.right p.lower p.upper
  lower_sorted : p.lower.Pairwise (fun a b => abscissa P a ≤ abscissa P b)
  upper_sorted : p.upper.Pairwise (fun a b => abscissa P a ≤ abscissa P b)
  unique_x : ((p.lower ++ p.upper).map (abscissa P)).Nodup
  starts : ∀ v ∈ p.lower ++ p.upper, abscissa P p.left < abscissa P v
  ends : ∀ v ∈ p.left :: (p.lower ++ p.upper), abscissa P v < abscissa P p.right
  simple : p.boundary.Nodup
  length : 3 ≤ p.boundary.length
  sides : ∃ S : PolygonSides P R, S.LeftNeighborhood ∧
    (ParentJournal.Trace.ofCycle p.boundary simple ((by decide : 2 ≤ 3).trans length)).edges = S.sides

theorem Piece.Certified.verified {p : Piece n} {R : Set Point} (h : p.Certified P R)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1) :
    BoundaryMesh P R (p.triangulate P).out := by
  obtain ⟨S,hLeft,hSide⟩ := h.sides
  exact (run_verified P S hLeft h.compact h.exterior hGP hX _ _ _ _ h.separated
    h.lower_sorted h.upper_sorted h.unique_x h.starts h.ends h.simple h.length hSide).1

inductive PiecePartition (P : Input n) : List (Piece n) → Set Point → Prop
  | nil : PiecePartition P [] ∅
  | cons {p : Piece n} {ps : List (Piece n)} {A B : Set Point}
      (head : p.Certified P A) (tail : PiecePartition P ps B)
      (disjoint : Disjoint (interior A) (interior B)) : PiecePartition P (p :: ps) (A ∪ B)

def triangulatePieces (P : Input n) : List (Piece n) → Counted (List (BoundaryTriangle n))
  | [] => ⟨[],4⟩
  | p :: ps =>
    let a := p.triangulate P
    let b := triangulatePieces P ps
    ⟨a.out ++ b.out,a.steps+b.steps+12*a.out.length+16⟩

theorem triangulatePieces_count_and_steps (P : Input n) (pieces : List (Piece n)) :
    let r := triangulatePieces P pieces
    r.out.length = (pieces.map Piece.mass).sum ∧
      r.steps ≤ 144*(pieces.map Piece.mass).sum+52*pieces.length+4 := by
  induction pieces with
  | nil => simp [triangulatePieces]
  | cons p ps ih =>
    obtain ⟨hCount,hSteps⟩ := run_count_and_steps P p.left p.right p.lower p.upper
    obtain ⟨hCount',hSteps'⟩ := ih
    change (p.triangulate P).out.length = p.mass at hCount
    change (p.triangulate P).steps ≤ 132*p.mass+36 at hSteps
    simp only [triangulatePieces,List.length_append,List.map_cons,List.sum_cons,List.length_cons]
    constructor <;> omega

theorem triangulatePieces_verified {pieces : List (Piece n)} {R : Set Point}
    (h : PiecePartition P pieces R) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) :
    BoundaryMesh P R (triangulatePieces P pieces).out := by
  induction h with
  | nil =>
    refine ⟨?_,by simp [triangulatePieces],by simp [triangulatePieces]⟩
    ext x
    simp [triangulatePieces,triangleUnion]
  | cons hp _ hDisjoint ih =>
    exact (hp.verified hGP hX).append ih hDisjoint

end

end ConvexLean.PolygonVisibility.MonotoneTriangulation
