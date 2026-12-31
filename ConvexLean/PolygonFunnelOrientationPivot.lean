import ConvexLean.PolygonFunnelSequencePivot

/-! An orientation pivot on a projected convex arm can be located by the
verified adjacent-edge search. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence

open BalancedStatus (Balanced)
open MeetingTree (Tree neighbors)

noncomputable section

variable {n : ℕ}

private def rayGap (target a b : Point) : ℝ := target.2 - height a b target.1

private theorem rayGap_monotone {target a b c : Point}
    (hAB : a.1 < b.1) (hAhead : b.1 ≤ target.1) (hTurn : slope b c ≤ slope a b) :
    rayGap target a b ≤ rayGap target b c := by
  have hBase := height_right (a := a) (b := b) hAB.ne'
  have hSide := mul_nonneg (sub_nonneg.mpr hTurn) (sub_nonneg.mpr hAhead)
  unfold rayGap height at *
  nlinarith only [hBase,hSide]

private theorem neighbors_share_vertex (vertices : List (Fin n)) :
    (neighbors vertices).IsChain fun a b => a.2 = b.1 := by
  induction vertices with
  | nil => simp [neighbors]
  | cons a rest ih =>
    cases rest with
    | nil => simp [neighbors]
    | cons b tail =>
      cases tail with
      | nil => simp [neighbors]
      | cons c tail =>
        change ((a,b) :: (b,c) :: neighbors (c :: tail)).IsChain (fun a b => a.2 = b.1)
        exact List.isChain_cons_cons.mpr ⟨rfl,ih⟩

/-- An arm in a chart in which it runs toward the query, with nonincreasing
successive slopes. -/
structure ProjectedArm (P : Input n) (target : Point) (vertices : List (Fin n)) : Prop where
  ordered : vertices.Pairwise fun a b => (P.pt a).1 < (P.pt b).1
  ahead : ∀ u ∈ vertices, (P.pt u).1 ≤ target.1
  turns : (neighbors vertices).IsChain fun a b => slope (P.pt b.1) (P.pt b.2) ≤ slope (P.pt a.1) (P.pt a.2)

/-- A negative orientation means the arm edge's supporting ray is above the query. -/
def orientationPivotTest (P : Input n) (target : Point) (edge : Fin n × Fin n) : Bool :=
  decide (orient (P.pt edge.1) (P.pt edge.2) target < 0)

theorem ProjectedArm.orientation_test_prefix {P : Input n} {target : Point} {vertices : List (Fin n)}
    (arm : ProjectedArm P target vertices) :
    (neighbors vertices).Pairwise fun a b =>
      orientationPivotTest P target b = true → orientationPivotTest P target a = true := by
  let gap (a : Fin n × Fin n) := rayGap target (P.pt a.1) (P.pt a.2)
  have hEdge {a : Fin n × Fin n} (ha : a ∈ neighbors vertices) : (P.pt a.1).1 < (P.pt a.2).1 := by
    obtain ⟨pre,post,hEq⟩ := MeetingTree.neighbors_mem.mp ha
    have hOrder := arm.ordered
    rw [hEq] at hOrder
    exact (List.pairwise_cons.mp (List.pairwise_append.mp hOrder).2.1).1 _ List.mem_cons_self
  have hGap : (neighbors vertices).IsChain fun a b => gap a ≤ gap b := by
    apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
    intro a b pre post he
    have hShared := (List.isChain_iff_forall_rel_of_append_cons_cons.mp (neighbors_share_vertex vertices)) he
    have hTurn := (List.isChain_iff_forall_rel_of_append_cons_cons.mp arm.turns) he
    have ha : a ∈ neighbors vertices := by rw [he]; simp
    obtain ⟨earlier,later,he'⟩ := MeetingTree.neighbors_mem.mp ha
    have hAhead := arm.ahead a.2 (by rw [he']; simp)
    rcases a with ⟨a₀,a₁⟩
    rcases b with ⟨b₀,b₁⟩
    change a₁ = b₀ at hShared
    subst b₀
    exact rayGap_monotone (hEdge ha) hAhead hTurn
  let rel : (Fin n × Fin n) → (Fin n × Fin n) → Prop := fun a b => gap a ≤ gap b
  letI : IsTrans (Fin n × Fin n) rel := ⟨fun _ _ _ h₁ h₂ => h₁.trans h₂⟩
  have hPair : (neighbors vertices).Pairwise rel := List.isChain_iff_pairwise.mp hGap
  have hTest (edge : Fin n × Fin n) (he : edge ∈ neighbors vertices) :
      orientationPivotTest P target edge = true ↔ gap edge < 0 := by
    have hOrd := hEdge he
    unfold orientationPivotTest
    rw [decide_eq_true_eq,orient_eq_height hOrd.ne']
    constructor
    · intro hNeg
      by_contra! hNonneg
      exact hNeg.not_ge (mul_nonneg (sub_pos.mpr hOrd).le hNonneg)
    · exact mul_neg_of_pos_of_neg (sub_pos.mpr hOrd)
  apply hPair.imp_of_mem
  intro a b ha hb hLe hPos
  exact (hTest a ha).mpr (lt_of_le_of_lt hLe ((hTest b hb).mp hPos))

theorem ProjectedArm.pivot_rank {P : Input n} {target : Point} {chain : Tree n}
    (hTree : Balanced P chain) (arm : ProjectedArm P target chain.lines) (charge : ℕ) :
    (pivotRank (orientationPivotTest P target) charge chain).out =
      (neighbors chain.lines).countP (orientationPivotTest P target) :=
  pivotRank_correct hTree _ _ arm.orientation_test_prefix

end

end ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence
