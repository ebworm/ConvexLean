import ConvexLean.SparseAssemblySteps
import ConvexLean.CliqueChoices

/-! Decompose an assembled path at its next observed terrain vertex.
    A transition has one forward choice-list interval, one auxiliary
    cut path, and one arc to the next labeled copy. -/
namespace ConvexLean.CutSchedule.SparseCutRuns

open PathRepresentation

structure Assembly (H : ℕ) where
  vertices : ℕ
  short : Bool
  cuts : List (Result H)
  ports : Lists H
  entry : ℕ → Port H → Option ℕ

def Assembly.Arc {H : ℕ} (C : Assembly H) : Node H → Node H → Prop :=
  Step C.vertices C.short C.cuts C.ports C.entry

def Assembly.CutArc {H : ℕ} (C : Assembly H) (a b : Port H) : Prop :=
  (a,b) ∈ (allArcs C.cuts).out

theorem Assembly.from_auxiliary {H : ℕ} (C : Assembly H) {a b : Node H} {xs : List (Node H)}
    (h : Walk C.Arc a b xs) (hb : b = .sink) {p : Port H} (ha : a = .auxiliary p) :
    ∃ (v : ℕ) (q : AtVertex H) (between : List (Port H)) (rest : List (Node H)),
      v < C.vertices ∧ q ∈ C.ports.inputs v ∧ Walk C.CutArc p q.port between ∧
      xs = between.map Node.auxiliary ++ .arrived v q.port :: rest ∧
      Walk C.Arc (.arrived v q.port) .sink rest := by
  induction h generalizing p with
  | nil => simp_all
  | @cons u w z tail hs hTail ih =>
    subst u
    cases hs with
    | internal hArc =>
      obtain ⟨v,q,between,rest,hv,hq,hWalk,hEq,hRest⟩ := ih hb rfl
      exact ⟨v,q,_ :: between,rest,hv,hq,.cons hArc hWalk,by simp [hEq],hRest⟩
    | @emit v q hv hq =>
      exact ⟨v,q,[],tail,hv,hq,.nil _,rfl,hb ▸ hTail⟩

theorem Assembly.from_choice {H : ℕ} (C : Assembly H) {a b : Node H} {xs : List (Node H)}
    (h : Walk C.Arc a b xs) (hb : b = .sink) {v j : ℕ} (ha : a = .choice v j) :
    ∃ (k : ℕ) (p : AtVertex H) (rest : List (Node H)), j ≤ k ∧ (C.ports.outputs v)[k]? = some p ∧
      xs = (List.range' (j+1) (k-j)).map (Node.choice v) ++ .auxiliary p.port :: rest ∧
      Walk C.Arc (.auxiliary p.port) .sink rest := by
  induction h generalizing v j with
  | nil => simp_all
  | @cons u w z tail hs hTail ih =>
    subst u
    cases hs with
    | nextChoice hv hJ =>
      obtain ⟨k,p,rest,hK,hP,hEq,hRest⟩ := ih hb rfl
      refine ⟨k,p,rest,by omega,hP,?_,hRest⟩
      rw [hEq,show k-j = (k-(j+1))+1 by omega,List.range'_succ,List.map_cons,List.cons_append]
    | @exitChoice v j p hv hp =>
      exact ⟨j,p,tail,le_rfl,hp,by simp,hb ▸ hTail⟩

theorem Assembly.choice_exit {H : ℕ} (C : Assembly H) {v j k : ℕ} {p : AtVertex H}
    (hv : v < C.vertices) (hj : j ≤ k) (hp : (C.ports.outputs v)[k]? = some p) :
    Walk C.Arc (.choice v j) (.auxiliary p.port)
      ((List.range' (j+1) (k-j)).map (Node.choice v) ++ [.auxiliary p.port]) := by
  obtain ⟨hk,_⟩ := List.getElem?_eq_some_iff.mp hp
  let N := (C.ports.outputs v).length
  have hR : CliquePrefix.SuffixList.Route N j k (List.range' (j+1) (k-j)) :=
    CliquePrefix.SuffixList.route_iff.mpr ⟨hj,hk,rfl⟩
  obtain ⟨hChoices,_⟩ := hR
  have hWalk {i l : ℕ} {xs : List ℕ} (h : Walk (CliquePrefix.SuffixList.step N) i l xs) :
      Walk C.Arc (.choice v i) (.choice v l) (xs.map (Node.choice v)) := by
    induction h with
    | nil => exact .nil _
    | cons hStep _ ih =>
      obtain ⟨rfl,hLt⟩ := hStep
      exact .cons (.nextChoice hv hLt) ih
  exact (hWalk hChoices).append (.cons (.exitChoice hv hp) (.nil _))

theorem Assembly.lift_cut {H : ℕ} (C : Assembly H) {p q : Port H} {xs : List (Port H)}
    (h : Walk C.CutArc p q xs) :
    Walk C.Arc (.auxiliary p) (.auxiliary q) (xs.map Node.auxiliary) := by
  induction h with
  | nil => exact .nil _
  | cons hArc _ ih => exact .cons (.internal hArc) ih

structure Block {H : ℕ} (C : Assembly H) (v start : ℕ) (xs : List (Node H)) :
    Prop where
  split :
    ∃ (k w : ℕ) (p q : AtVertex H) (between : List (Port H)) (rest : List (Node H)),
      start ≤ k ∧ (C.ports.outputs v)[k]? = some p ∧ w < C.vertices ∧ q ∈ C.ports.inputs w ∧
      Walk C.CutArc p.port q.port between ∧
      xs = (List.range' (start+1) (k-start)).map (Node.choice v) ++
        (.auxiliary p.port :: (between.map Node.auxiliary ++ (.arrived w q.port :: rest))) ∧
      Walk C.Arc (.arrived w q.port) .sink rest

theorem Assembly.choice_block {H : ℕ} (C : Assembly H) {v start : ℕ} {xs : List (Node H)}
    (h : Walk C.Arc (.choice v start) .sink xs) : Block C v start xs := by
  obtain ⟨k,p,tail,hK,hP,hEq,hTail⟩ := C.from_choice h rfl rfl
  obtain ⟨w,q,between,rest,hw,hq,hWalk,hEq',hRest⟩ := C.from_auxiliary hTail rfl rfl
  exact ⟨⟨k,w,p,q,between,rest,hK,hP,hw,hq,hWalk,by rw [hEq,hEq'],hRest⟩⟩

theorem Assembly.arrived_block {H : ℕ} (C : Assembly H) {v : ℕ} {p : Port H} {xs : List (Node H)}
    (h : Walk C.Arc (.arrived v p) .sink xs) :
    xs = [.sink] ∨ ∃ start tail, xs = .choice v start :: tail ∧ C.entry v p = some start ∧ Block C v start tail := by
  cases h with
  | cons hArc hTail =>
    cases hArc with
    | stopArrived =>
      cases hTail with
      | nil => exact Or.inl rfl
      | cons hs _ => cases hs
    | @useEntry v q j hv hp he hj =>
      exact Or.inr ⟨j,_,rfl,he,C.choice_block hTail⟩

theorem Assembly.initial_block {H : ℕ} (C : Assembly H) {v : ℕ} {xs : List (Node H)}
    (h : Walk C.Arc (.initial v) .sink xs) :
    (C.short = true ∧ xs = [.sink]) ∨ ∃ tail, xs = .choice v 0 :: tail ∧ Block C v 0 tail := by
  cases h with
  | cons hArc hTail =>
    cases hArc with
    | stopInit hv hs =>
      cases hTail with
      | nil => exact Or.inl ⟨hs,rfl⟩
      | cons ht _ => cases ht
    | startChoice =>
      exact Or.inr ⟨_,rfl,C.choice_block hTail⟩

theorem Assembly.source_block {H : ℕ} (C : Assembly H) {xs : List (Node H)}
    (h : Walk C.Arc .source .sink xs) :
    (C.short = true ∧ xs = [.sink]) ∨
      ∃ v tail, v < C.vertices ∧ xs = .initial v :: tail ∧ Walk C.Arc (.initial v) .sink tail := by
  cases h with
  | cons hArc hTail =>
    cases hArc with
    | empty hs =>
      cases hTail with
      | nil => exact Or.inl ⟨hs,rfl⟩
      | cons ht _ => cases ht
    | init hv => exact Or.inr ⟨_,_,hv,rfl,hTail⟩

end ConvexLean.CutSchedule.SparseCutRuns
