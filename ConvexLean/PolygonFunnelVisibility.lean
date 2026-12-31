import ConvexLean.PolygonVisibilityTest

/-! Exact vertex visibility comparisons for the reference funnel producer. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

private def crossesBool (a b c d : Point) : Bool :=
  decide (orient a b c * orient a b d < 0) && decide (orient c d a * orient c d b < 0)

private theorem crossesBool_correct (a b c d : Point) :
    crossesBool a b c d = true ↔ VisibilityTest.Crosses a b c d := by
  simp [crossesBool,VisibilityTest.Crosses]

private def wedgeBool {p : Fin n} (L : LocalAngle P R p) (q : Point) : Bool :=
  let a := P.pt L.previous
  let b := P.pt p
  let c := P.pt L.next
  let onLeft := decide (0 ≤ orient a b q)
  let onRight := decide (0 ≤ orient b c q)
  if 0 < orient a b c then onLeft && onRight else onLeft || onRight

private theorem wedgeBool_correct {p : Fin n} (L : LocalAngle P R p) (q : Point) :
    wedgeBool L q = true ↔ VisibilityTest.InWedge L q := by
  by_cases h : 0 < orient (P.pt L.previous) (P.pt p) (P.pt L.next) <;>
    simp [wedgeBool,VisibilityTest.InWedge,h]

private def scanClear (P : Input n) (a b : Point) : List (Fin n × Fin n) → Counted Bool
  | [] => ⟨true,4⟩
  | e :: edges =>
    if crossesBool a b (P.pt e.1) (P.pt e.2) then ⟨false,16⟩
    else let rest := scanClear P a b edges; ⟨rest.out,rest.steps+16⟩

private theorem scanClear_verified (P : Input n) (a b : Point) (edges : List (Fin n × Fin n)) :
    ((scanClear P a b edges).out = true ↔ ∀ e ∈ edges, ¬ VisibilityTest.Crosses a b (P.pt e.1) (P.pt e.2)) ∧
    (scanClear P a b edges).steps ≤ 16 * edges.length + 4 := by
  induction edges with
  | nil => simp [scanClear]
  | cons e edges ih =>
    by_cases he : crossesBool a b (P.pt e.1) (P.pt e.2) = true
    · have hCross := (crossesBool_correct _ _ _ _).mp he
      exact ⟨by simp [scanClear,he,hCross],by simp [scanClear,he]; omega⟩
    · have hCross : ¬ VisibilityTest.Crosses a b (P.pt e.1) (P.pt e.2) :=
        fun h => he ((crossesBool_correct _ _ _ _).mpr h)
      refine ⟨?_,?_⟩
      · simp [scanClear,he,hCross,ih.1]
      · have hCost := ih.2
        simp only [scanClear,ite_eq_right he,List.length_cons]
        omega

private def testRightwardSight (F : FanModel P R) (rows : List (Fin n × Fin n)) (a b : Fin n) : Counted Bool :=
  if wedgeBool (F.angle a) (P.pt b) then
    let clear := scanClear P (P.pt a) (P.pt b) rows
    ⟨clear.out,clear.steps+16⟩
  else ⟨false,16⟩

private theorem testRightwardSight_verified (S : PolygonSides P R) (F : FanModel P R)
    (rows : List (Fin n × Fin n)) (hRows : ∀ e, e ∈ rows ↔ e ∈ S.sides)
    {a b : Fin n} (hRight : (P.pt a).1 < (P.pt b).1) :
    ((testRightwardSight F rows a b).out = true ↔ Sees R (P.pt a) (P.pt b)) ∧
      (testRightwardSight F rows a b).steps ≤ 16 * rows.length + 20 := by
  rw [VisibilityTest.sees_iff S F hRight]
  have hClear := scanClear_verified P (P.pt a) (P.pt b) rows
  by_cases hw : wedgeBool (F.angle a) (P.pt b) = true
  · have hWedge := (wedgeBool_correct _ _).mp hw
    exact ⟨by simp [testRightwardSight,hw,hWedge,hClear.1,hRows],by
      simp only [testRightwardSight,ite_eq_left hw]; omega⟩
  · have hWedge : ¬ VisibilityTest.InWedge (F.angle a) (P.pt b) := fun h => hw ((wedgeBool_correct _ _).mpr h)
    exact ⟨by simp [testRightwardSight,hw,hWedge],by simp [testRightwardSight,hw]⟩

/-- Test visibility by checking the endpoint wedge and the explicit boundary edges. -/
def testVertexSight (F : FanModel P R) (rows : List (Fin n × Fin n)) (a b : Fin n) : Counted Bool :=
  if a = b then ⟨true,8⟩ else
    let tested := if (P.pt a).1 < (P.pt b).1 then testRightwardSight F rows a b else testRightwardSight F rows b a
    ⟨tested.out,tested.steps+8⟩

theorem testVertexSight_verified (S : PolygonSides P R) (F : FanModel P R)
    (rows : List (Fin n × Fin n)) (hRows : ∀ e, e ∈ rows ↔ e ∈ S.sides)
    (hX : Function.Injective fun v => (P.pt v).1) (a b : Fin n) :
    ((testVertexSight F rows a b).out = true ↔ Sees R (P.pt a) (P.pt b)) ∧
      (testVertexSight F rows a b).steps ≤ 16 * rows.length + 28 := by
  by_cases hEqual : a = b
  · subst b
    have hIn : P.pt a ∈ R := by simpa only [S.closed.closure_eq] using frontier_subset_closure (S.vertices a)
    exact ⟨by simp [testVertexSight,Sees,segment_same,hIn],by simp [testVertexSight]⟩
  by_cases hRight : (P.pt a).1 < (P.pt b).1
  · have hTest := testRightwardSight_verified S F rows hRows hRight
    exact ⟨by simpa [testVertexSight,hEqual,hRight] using hTest.1,by simp [testVertexSight,hEqual,hRight]; omega⟩
  · have hRev : (P.pt b).1 < (P.pt a).1 := lt_of_le_of_ne (le_of_not_gt hRight) (fun he => hEqual (hX he.symm))
    have hTest := testRightwardSight_verified S F rows hRows hRev
    have hSame : Sees R (P.pt b) (P.pt a) ↔ Sees R (P.pt a) (P.pt b) := by
      change segment ℝ (P.pt b) (P.pt a) ⊆ R ↔ segment ℝ (P.pt a) (P.pt b) ⊆ R
      rw [segment_symm ℝ (P.pt b) (P.pt a)]
    exact ⟨by simpa [testVertexSight,hEqual,hRight] using hTest.1.trans hSame,
      by simp [testVertexSight,hEqual,hRight]; omega⟩

end

end ConvexLean.PolygonVisibility.ParentJournal
