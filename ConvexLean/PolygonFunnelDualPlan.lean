import ConvexLean.PolygonFunnelRankUpdate

/-! Compile the rooted dual-triangle directory into the binary traversal
used by the counted shortest-path tree builder. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal

open Cost (Counted)
open MeetingTree (Tree)

noncomputable section

variable {n faces : ℕ}

/-- A directed entry into a triangle specifies its face and entering edge. -/
structure Entry (faces : ℕ) where
  face : Fin faces
  incoming : Fin 3

/-- The label opposite the entering edge and the entries through the two
remaining edges, in their boundary order. -/
structure DirectoryRow (n faces : ℕ) where
  opposite : Fin n
  left : Option (Entry faces)
  right : Option (Entry faces)

/-- Two indexed reads retrieve a directed face entry. -/
abbrev Directory (n faces : ℕ) := Vector (Vector (DirectoryRow n faces) 3) faces

def Directory.find (dir : Directory n faces) (entry : Entry faces) : DirectoryRow n faces :=
  (dir.get entry.face).get entry.incoming

/-- Read the directed dual rows. The fuel protects the execution from
cycles in an unverified input directory. -/
def compilePlan (dir : Directory n faces) :
    ℕ → Option (Entry faces) → Counted (Option (Plan n))
  | _, none => ⟨some .done,8⟩
  | 0, some _ => ⟨none,8⟩
  | fuel+1, some entry =>
    let row := dir.find entry
    let left := compilePlan dir fuel row.left
    match left.out with
    | none => ⟨none,left.steps+32⟩
    | some l =>
      let right := compilePlan dir fuel row.right
      match right.out with
      | none => ⟨none,left.steps+right.steps+32⟩
      | some r => ⟨some (.triangle row.opposite l r),left.steps+right.steps+32⟩

/-- The ordinary rooted dual-tree certificate records the traversed face
labels as well as the intended triangle plan. -/
inductive DirectoryVisits (dir : Directory n faces) :
    Option (Entry faces) → Plan n → List (Fin faces) → Prop
  | done : DirectoryVisits dir none .done []
  | enter {entry : Entry faces} {row : DirectoryRow n faces}
      {left right : Plan n} {leftFaces rightFaces : List (Fin faces)}
      (hRow : dir.find entry = row)
      (hLeft : DirectoryVisits dir row.left left leftFaces)
      (hRight : DirectoryVisits dir row.right right rightFaces) :
      DirectoryVisits dir (some entry) (.triangle row.opposite left right)
        (entry.face :: (leftFaces ++ rightFaces))

/-- Every certified directory row is read once and contributes one triangle
to the compiled plan, including all empty successor reads in the bound. -/
theorem compilePlan_verified {dir : Directory n faces} {entry : Option (Entry faces)}
    {plan : Plan n} {visited : List (Fin faces)} (hVisit : DirectoryVisits dir entry plan visited)
    {fuel : ℕ} (hFuel : visited.length ≤ fuel) :
    (compilePlan dir fuel entry).out = some plan ∧
      (compilePlan dir fuel entry).steps ≤ 40 * visited.length + 8 ∧
      plan.size = visited.length := by
  induction hVisit generalizing fuel with
  | done => simp [compilePlan,Plan.size]
  | @enter entry row left right leftFaces rightFaces hRow _ _ ihLeft ihRight =>
    simp only [List.length_cons,List.length_append] at hFuel
    cases fuel with
    | zero => omega
    | succ fuel =>
      obtain ⟨hLeft,hLeftCost,hLeftSize⟩ := ihLeft (by omega : leftFaces.length ≤ fuel)
      obtain ⟨hRight,hRightCost,hRightSize⟩ := ihRight (by omega : rightFaces.length ≤ fuel)
      refine ⟨?_,?_,?_⟩
      · simp [compilePlan,hRow,hLeft,hRight]
      · simp only [compilePlan,hRow,hLeft,hRight,List.length_cons,List.length_append]
        omega
      · simp [Plan.size,hLeftSize,hRightSize]

/-- A rooted dual with no repeated face can be compiled with the available
number of faces as fuel. -/
theorem compilePlan_distinct_verified {dir : Directory n faces} {entry : Option (Entry faces)}
    {plan : Plan n} {visited : List (Fin faces)} (hVisit : DirectoryVisits dir entry plan visited)
    (hDistinct : visited.Nodup) :
    (compilePlan dir faces entry).out = some plan ∧
      (compilePlan dir faces entry).steps ≤ 40 * faces + 8 ∧ plan.size ≤ faces := by
  have hCount : visited.length ≤ faces := by
    rw [← List.toFinset_card_of_nodup hDistinct]
    simpa using Finset.card_le_univ visited.toFinset
  obtain ⟨hOut,hCost,hSize⟩ := compilePlan_verified hVisit hCount
  exact ⟨hOut,hCost.trans (by omega),hSize.le.trans hCount⟩

/-- Compile the directory and perform the parent and distance writes in one
counted invocation. -/
def runFromDirectory (P : Input n) (dir : Directory n faces) (entry : Option (Entry faces))
    (step : Step n) (chain : Tree n) (state : State n) : Counted (Option (State n)) :=
  let program := compilePlan dir faces entry
  match program.out with
  | none => ⟨none,program.steps+8⟩
  | some plan =>
    let output := run P step plan chain state
    ⟨output.out,program.steps+output.steps+8⟩

/-- The counted invocation includes the raw directed directory traversal,
the local queries, and all distinct correct parent and distance writes. -/
theorem runFromDirectory_verified {P : Input n} {dir : Directory n faces} {entry : Option (Entry faces)}
    {step : Step n} {budget : ℕ} {parent : Fin n → Option (Fin n)}
    {plan : Plan n} {visited : List (Fin faces)} {chain : Tree n} {state final : State n}
    (hVisit : DirectoryVisits dir entry plan visited) (hDistinct : visited.Nodup)
    (hRun : CorrectRun P step budget parent plan chain state final)
    (hExisting : ∀ edge ∈ state.writes, parent edge.1 = some edge.2)
    (hInitial : (state.writes.map Prod.fst).Nodup) :
    (runFromDirectory P dir entry step chain state).out = some final ∧
      (runFromDirectory P dir entry step chain state).steps ≤ (budget+112)*faces+24 ∧
      final.writes.length = state.writes.length+plan.size ∧
      (∀ edge ∈ final.writes, parent edge.1 = some edge.2) ∧ (final.writes.map Prod.fst).Nodup := by
  obtain ⟨hCompile,hCompileCost,hSize⟩ := compilePlan_distinct_verified hVisit hDistinct
  obtain ⟨hOut,hOutCost,hLength,hRows,hLabels⟩ := run_verified hRun hExisting hInitial
  refine ⟨?_,?_,hLength,hRows,hLabels⟩
  · simp [runFromDirectory,hCompile,hOut]
  · simp only [runFromDirectory,hCompile]
    have hWork := hOutCost.trans (Nat.add_le_add_right (Nat.mul_le_mul_left (budget+72) hSize) 8)
    simp only [Nat.add_mul] at hWork ⊢
    omega

end

end ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal
