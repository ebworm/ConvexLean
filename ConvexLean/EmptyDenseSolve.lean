import ConvexLean.CutDAGAdapter

/-! A closed dense anchored solver. The combinatorial sizes and the
    longest-path work are bounded separately from geometric preparation. -/
noncomputable section
namespace ConvexLean.EmptyDenseSolve

open Cost (Counted)
open CutDAGAdapter Projection EmptyDagSolve

variable {n : ℕ}

def denseAnchors (P : Input n) (hGP : GeneralPosition P) (p : Fin n) : AnchorDAG (sheared P) p :=
  prepareAnchorDense (sheared P) p ((generalPosition_sheared_iff P).mpr hGP)

def scan (prepare : (p : Fin n) → AnchorDAG P p) (base : List (Fin n)) : List (Fin n) → List (Fin n)
  | [] => base
  | p :: ps =>
    let rest := scan prepare base ps
    match (solveAt (prepare p)).out with
    | none => rest
    | some here => if here.length ≤ rest.length then rest else here

theorem scan_eq_charged {P : Input n} (prepare : (p : Fin n) → AnchorDAG P p)
    (charge : Fin n → ℕ) (base order : List (Fin n)) :
    scan prepare base order = (scanAnchors (fun p => ⟨prepare p, charge p⟩) base order).out := by
  induction order with
  | nil => rfl
  | cons p ps ih =>
    rw [scan, scanAnchors, fromPreparer]
    cases he : (solveAt (prepare p)).out <;> simp [he, ih]

def solve (P : Input n) (hGP : GeneralPosition P) : List (Fin n) :=
  scan (denseAnchors P hGP) ((List.finRange n).take 2) (List.finRange n)

theorem solve_optimal (P : Input n) (hGP : GeneralPosition P) : EmptyOptimal P (solve P hGP) := by
  unfold solve
  rw [scan_eq_charged (denseAnchors P hGP) (fun _ => 0)]
  exact EmptyDagSolve.solve_optimal P hGP (fun p => ⟨denseAnchors P hGP p, 0⟩)

def maxNodes (n : ℕ) : ℕ := n * (n+1) + 2

theorem dense_anchor_size_le {P : Input n} {p : Fin n} (hGP : GeneralPosition P) :
    (prepareAnchorDense P p hGP).size ≤ maxNodes n := by
  let k := Nat.card (RightVertex P p)
  have hk : k ≤ n := by
    classical
    letI := Fintype.ofFinite (RightVertex P p)
    rw [show k = Fintype.card (RightVertex P p) from Nat.card_eq_fintype_card]
    simpa using Fintype.card_le_of_injective Subtype.val (Subtype.val_injective :
      Function.Injective (Subtype.val : RightVertex P p → Fin n))
  change 1 + (k * (k+1) + 1) ≤ n * (n+1) + 2
  rw [show 1 + (k * (k+1) + 1) = k * (k+1) + 2 by omega]
  exact Nat.add_le_add_right (Nat.mul_le_mul hk (Nat.succ_le_succ hk)) 2

theorem arcCount_le_square {m : ℕ} (d : DagDP.Indexed m) : d.arcCount ≤ m * m := by
  have hRow (u : Fin m) : (d.successors u).length ≤ m := by
    have h := (d.successors u).toFinset.card_le_univ
    simpa only [List.toFinset_card_of_nodup (d.successors_nodup u), Fintype.card_fin] using h
  have hTotal (us : List (Fin m)) : ((us.map fun u => (d.successors u).length).sum) ≤ us.length * m := by
    induction us with
    | nil => simp
    | cons u us ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      exact (Nat.add_le_add (hRow u) ih).trans_eq (Nat.add_comm ..)
  simpa [DagDP.Indexed.arcCount] using hTotal (List.finRange m)

def anchorPathBudget (n : ℕ) : ℕ := 30 * maxNodes n + 12 * (maxNodes n * maxNodes n) + 2*n + 19

theorem dense_anchor_path_budget (P : Input n) (hGP : GeneralPosition P) (p : Fin n) :
    30 * (denseAnchors P hGP p).size + 12 * (denseAnchors P hGP p).dag.arcCount + 2*n + 19 ≤
      anchorPathBudget n := by
  have hs : (denseAnchors P hGP p).size ≤ maxNodes n := dense_anchor_size_le _
  have he := (arcCount_le_square (denseAnchors P hGP p).dag).trans (Nat.mul_le_mul hs hs)
  unfold anchorPathBudget
  omega

theorem charged_post_preparation_steps (P : Input n) (hGP : GeneralPosition P)
    (preparation : Fin n → ℕ) (B : ℕ) (hB : ∀ p, preparation p ≤ B) :
    (EmptyDagSolve.solve P (fun p => ⟨denseAnchors P hGP p, preparation p⟩)).steps ≤
      n * (B + anchorPathBudget n) + 2 := by
  apply (EmptyDagSolve.solve_steps P hGP _).trans
  let fee := fun p => preparation p + 30 * (denseAnchors P hGP p).size +
      12 * (denseAnchors P hGP p).dag.arcCount + 2*n + 19
  have hEach (p : Fin n) : fee p ≤ B + anchorPathBudget n := by
    calc
      _ = preparation p + (30 * (denseAnchors P hGP p).size +
          12 * (denseAnchors P hGP p).dag.arcCount + 2*n + 19) := by dsimp [fee]; ac_rfl
      _ ≤ _ := Nat.add_le_add (hB p) (dense_anchor_path_budget P hGP p)
  have h (xs : List (Fin n)) : (xs.map fee).sum ≤ xs.length * (B + anchorPathBudget n) := by
    induction xs with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      exact (Nat.add_le_add (hEach p) ih).trans_eq (Nat.add_comm ..)
  have hN := h (List.finRange n)
  simp only [List.length_finRange] at hN
  exact Nat.add_le_add_right hN 2

def materialized (test : Fin n → Fin n → Bool) (advance : ∀ {a b}, test a b = true → a < b)
    (fee : ℕ) : Counted (DagDP.Indexed n) :=
  let candidates := List.finRange n
  let rows := Array.ofFn (fun a : Fin n => candidates.filter (test a))
  let table : DagDP.Indexed n := {
    successors := fun a => rows[a.val]'(by simp [rows])
    advances := by
      intro a b h
      change b ∈ rows[a.val]'(by simp [rows]) at h
      simpa only [rows, Array.getElem_ofFn] using advance (List.mem_filter.mp
        (show b ∈ candidates.filter (test a) from by simpa only [rows, Array.getElem_ofFn] using h)).2
    successors_nodup := by
      intro a
      change (rows[a.val]'(by simp [rows])).Nodup
      simpa only [rows, Array.getElem_ofFn] using
        (List.nodup_finRange n).sublist (List.filter_sublist (p := test a))
  }
  ⟨table, (fee + 8) * n * n + 16 * n + 8⟩

theorem materialized_successors (test : Fin n → Fin n → Bool)
    (advance : ∀ {a b}, test a b = true → a < b) (fee : ℕ) (a : Fin n) :
    (materialized test advance fee).out.successors a = (List.finRange n).filter (test a) := by
  simp [materialized]

def directGroups (G : OrderedGraph (Fin n)) : CliquePrefix.Groups G where
  input := fun _ x => x
  output := fun _ w => w
  same_row := by intro x x' v w _ _ _ he; subst x'; rfl
  same_column := by intro x v w w' _ _ _ he; subst w'; rfl

theorem singletonGroups_eq (G : OrderedGraph (Fin n)) :
    (singletonPorts G).groups = directGroups G := by
  have hIn : (singletonPorts G).groups.input = (directGroups G).input := by
    funext v x
    exact CutDAGAdapter.singletonPorts_input_eq G v x
  have hOut : (singletonPorts G).groups.output = (directGroups G).output := by
    funext v w
    exact CutDAGAdapter.singletonPorts_output_eq G v w
  cases a : (singletonPorts G).groups
  cases b : directGroups G
  simpa only [a, b, CliquePrefix.Groups.mk.injEq] using And.intro hIn hOut

def denseCandidate (edge : Fin n → Fin n → Bool) : CliquePrefix.Node n → CliquePrefix.Node n → Bool
  | .source, .initial _ => true
  | .arrived _ _, .sink => true
  | .initial v, .arrived w i => decide (v = i) && edge v w
  | .arrived v i, .arrived w j => decide (v = j) && edge i v && edge v w && edge i w
  | _, _ => false

theorem denseCandidate_spec (G : OrderedGraph (Fin n)) (edge : Fin n → Fin n → Bool)
    (he : ∀ x y, edge x y = true ↔ G.edge x y) (a b : CliquePrefix.Node n) :
    denseCandidate edge a b = true ↔ PolygonStep (directGroups G) a b := by
  constructor
  · intro h
    cases a <;> cases b <;> simp [denseCandidate, he] at h
    · exact ⟨.start _, trivial⟩
    · obtain ⟨rfl, hE⟩ := h
      exact ⟨.fromInitial hE, trivial⟩
    · exact ⟨.stopArrived _ _, trivial⟩
    · obtain ⟨⟨⟨rfl, hA⟩,hB⟩,hC⟩ := h
      exact ⟨.fromArrived hA hB hC, trivial⟩
  · rintro ⟨h, hs⟩
    cases h with
    | empty => exact False.elim hs
    | start v => rfl
    | stopInitial v => exact False.elim hs
    | stopArrived v i => rfl
    | fromInitial h => simp [denseCandidate, directGroups, he, h]
    | fromArrived h₁ h₂ h₃ => simp [denseCandidate, directGroups, he, h₁, h₂, h₃]

end ConvexLean.EmptyDenseSolve
