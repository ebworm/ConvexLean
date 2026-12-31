import ConvexLean.EmptyTriangleMinimumReal
import ConvexLean.QuadSparseMeasured

namespace ConvexLean.EmptyQuadIncidence

open Cost (Counted)
open EmptyTriangleDualRanks (ComparisonData DualRows prepareRow prepareRow_rate rankTurn anchorInput)
open EmptyTriangleMinimum (dualRow_length_le preparedSize_le)
open EmptyTriangleQueueGeometry (anchoredEmptyPairs report_anchor_exact report_anchor_rate)
open EmptyTriangleSparseLayer (emptyTriangles all_anchor_triangles_eq)
open Projection (EmptyTriangle GeneralPosition terrainPoint)
open scoped BigOperators

noncomputable section

variable {n : Nat} {P : Input n}

structure TriangleReport (n : Nat) where
  a : Fin n
  b : Fin n
  c : Fin n
  deriving DecidableEq

def TriangleReport.Valid (P : Input n) (t : TriangleReport n) : Prop :=
  (P.pt t.a).1 < (P.pt t.b).1 ∧ (P.pt t.a).1 < (P.pt t.c).1 ∧
    slope (P.pt t.a) (P.pt t.b) < slope (P.pt t.a) (P.pt t.c) ∧ EmptyTriangle P t.a t.b t.c

def triangleRow (d : ComparisonData P) (p : Fin n) (xs : List (Fin n)) : Counted (List (TriangleReport n)) :=
  let vertices := prepareRow d p xs
  let reported := EmptyTriangleQueues.report (rankTurn d vertices.out)
  ⟨reported.out.edges.map (fun (a,b) => ⟨p,vertices.out[a.val],vertices.out[b.val]⟩),
    vertices.steps+reported.steps+16*reported.out.edges.length+8⟩

def trianglesFromRows (d : ComparisonData P) (rows : Fin n → List (Fin n)) : List (Fin n) → Counted (List (TriangleReport n))
  | [] => ⟨[],4⟩
  | p :: tail =>
    let row := triangleRow d p (rows p)
    let rest := trianglesFromRows d rows tail
    ⟨row.out ++ rest.out,row.steps+rest.steps+8*row.out.length+8⟩

theorem trianglesFromRows_list (d : ComparisonData P) (rows : Fin n → List (Fin n)) (anchors : List (Fin n)) :
    (trianglesFromRows d rows anchors).out = anchors.flatMap fun p => (triangleRow d p (rows p)).out := by
  induction anchors with
  | nil => rfl
  | cons p tail ih => simp [trianglesFromRows,ih]

private theorem triangleRow_view (d : ComparisonData P) (D : DualRows P) (p : Fin n) :
    let A := anchorInput d D p
    (triangleRow d p (D.row p)).out = (EmptyTriangleQueues.report A.turn).out.edges.map
      (fun (a,b) => ⟨p,(A.vertex a).val,(A.vertex b).val⟩) := rfl

theorem triangleRow_exact (d : ComparisonData P) (D : DualRows P) (p : Fin n)
    (hGP : GeneralPosition P) (t : TriangleReport n) :
    t ∈ (triangleRow d p (D.row p)).out ↔ t.a = p ∧ t.Valid P := by
  let A := anchorInput d D p
  rw [triangleRow_view]
  constructor
  · rintro h
    obtain ⟨⟨a,b⟩,he,rfl⟩ := List.mem_map.mp h
    have hh := (report_anchor_exact P p hGP A.vertex A.ranked A.turn A.turn_correct a b).mp he
    exact ⟨rfl,(A.vertex a).property,(A.vertex b).property,A.ranked hh.1,hh.2⟩
  · rcases t with ⟨q,a,b⟩
    rintro ⟨rfl,ha,hb,hAngle,hEmpty⟩
    obtain ⟨i,hi⟩ := A.vertex.surjective ⟨a,ha⟩
    obtain ⟨j,hj⟩ := A.vertex.surjective ⟨b,hb⟩
    have hlt : i < j := A.ranked.lt_iff_lt.mp (by simpa [hi,hj,terrainPoint,Projection.project] using hAngle)
    have hReport := (report_anchor_exact P q hGP A.vertex A.ranked A.turn A.turn_correct i j).mpr
      ⟨hlt,by simpa [hi,hj] using hEmpty⟩
    refine List.mem_map.mpr ⟨(i,j),hReport,?_⟩
    change (⟨q,(A.vertex i).val,(A.vertex j).val⟩ : TriangleReport n) = ⟨q,a,b⟩
    rw [hi,hj]

theorem triangleRow_nodup (d : ComparisonData P) (D : DualRows P) (p : Fin n) :
    (triangleRow d p (D.row p)).out.Nodup := by
  let A := anchorInput d D p
  rw [triangleRow_view]
  apply (EmptyTriangleQueues.report_complete A.turn).2.2.map
  intro a b he
  apply Prod.ext
  · exact A.vertex.injective (Subtype.ext (congrArg TriangleReport.b he))
  · exact A.vertex.injective (Subtype.ext (congrArg TriangleReport.c he))

theorem trianglesFromRows_exact (d : ComparisonData P) (D : DualRows P) (hGP : GeneralPosition P) (t : TriangleReport n) :
    t ∈ (trianglesFromRows d D.row (List.finRange n)).out ↔ t.Valid P := by
  rw [trianglesFromRows_list,List.mem_flatMap]
  constructor
  · rintro ⟨p,_,hp⟩
    exact ((triangleRow_exact d D p hGP t).mp hp).2
  · exact fun h => ⟨t.a,List.mem_finRange t.a,(triangleRow_exact d D t.a hGP t).mpr ⟨rfl,h⟩⟩

theorem trianglesFromRows_nodup (d : ComparisonData P) (D : DualRows P) (hGP : GeneralPosition P) :
    (trianglesFromRows d D.row (List.finRange n)).out.Nodup := by
  rw [trianglesFromRows_list,List.nodup_flatMap]
  refine ⟨fun p _ => triangleRow_nodup d D p,?_⟩
  apply (List.nodup_finRange n).imp
  intro p q hNe t hP hQ
  exact hNe (((triangleRow_exact d D p hGP t).mp hP).1.symm.trans ((triangleRow_exact d D q hGP t).mp hQ).1)

theorem triangleRow_rate (d : ComparisonData P) (D : DualRows P) (p : Fin n) (hGP : GeneralPosition P) :
    let A := anchorInput d D p
    let k := (anchoredEmptyPairs P p A.vertex).card
    (triangleRow d p (D.row p)).out.length = k ∧
      (triangleRow d p (D.row p)).steps ≤ 144*k+88*n+40 := by
  intro A k
  obtain ⟨hlen,hreport⟩ := report_anchor_rate P p hGP A.vertex A.ranked A.turn A.turn_correct
  have hprep := (prepareRow_rate d p (D.row p)).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left 24 (dualRow_length_le D p)) 12)
  have hSize : A.size ≤ n := preparedSize_le d D p
  refine ⟨?_,?_⟩
  · rw [triangleRow_view,List.length_map,hlen]
  · change (prepareRow d p (D.row p)).steps+(EmptyTriangleQueues.report A.turn).steps+
      16*(EmptyTriangleQueues.report A.turn).out.edges.length+8 ≤ _
    omega

theorem trianglesFromRows_rate (d : ComparisonData P) (D : DualRows P) (hGP : GeneralPosition P)
    (hx : Function.Injective fun i => (P.pt i).1) :
    (trianglesFromRows d D.row (List.finRange n)).out.length = (emptyTriangles P).card ∧
      (trianglesFromRows d D.row (List.finRange n)).steps ≤ 152*(emptyTriangles P).card+(88*n+48)*n+4 := by
  let amount (p : Fin n) := (anchoredEmptyPairs P p (anchorInput d D p).vertex).card
  have hLocal (anchors : List (Fin n)) :
      (trianglesFromRows d D.row anchors).out.length = (anchors.map amount).sum ∧
        (trianglesFromRows d D.row anchors).steps ≤ 152*(anchors.map amount).sum+(88*n+48)*anchors.length+4 := by
    induction anchors with
    | nil => simp [trianglesFromRows]
    | cons p rest ih =>
      obtain ⟨hL,hR⟩ := triangleRow_rate d D p hGP
      change (triangleRow d p (D.row p)).out.length = amount p at hL
      change (triangleRow d p (D.row p)).steps ≤ 144*amount p+88*n+40 at hR
      simp only [trianglesFromRows,List.length_append,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      exact ⟨congrArg₂ (·+·) hL ih.1,by omega⟩
  have hAll : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by ext i; simp
  have h := hLocal (List.finRange n)
  rw [← List.sum_toFinset _ (List.nodup_finRange n),hAll,List.length_finRange] at h
  exact (all_anchor_triangles_eq (anchorInput d D) hGP hx) ▸ h

end
end ConvexLean.EmptyQuadIncidence
