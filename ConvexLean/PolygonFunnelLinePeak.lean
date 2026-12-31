import ConvexLean.PolygonFunnelRightBinary

/-! Find the extremum of a line-side function on a projected convex arm
with the persistent adjacent-pair search. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence

open BalancedStatus (Balanced size)
open MeetingTree (Tree neighbors)

noncomputable section

variable {n : ℕ}

private theorem line_side_difference {a b x y : Point} (hXY : x.1 < y.1) :
    orient a b y-orient a b x =
      ((b.1-a.1)*slope x y-(b.2-a.2))*(y.1-x.1) := by
  have hSlope := slope_mul_dx (a := x) (b := y) hXY.ne'
  unfold orient
  linear_combination -(b.1-a.1)*hSlope

/-- The test examines whether the next point lies at least as far on the
selected side of the line. -/
def lineSideRise (Q : Input n) (a b : Point) (e : Fin n × Fin n) : Bool :=
  decide (orient a b (Q.pt e.1) ≤ orient a b (Q.pt e.2))

private theorem line_side_test_before {Q : Input n} {a b : Point} (hLine : a.1 ≤ b.1)
    {u v w : Fin n} (hUV : (Q.pt u).1 < (Q.pt v).1) (hVW : (Q.pt v).1 < (Q.pt w).1)
    (hSlope : slope (Q.pt v) (Q.pt w) ≤ slope (Q.pt u) (Q.pt v))
    (hAfter : lineSideRise Q a b (v,w) = true) : lineSideRise Q a b (u,v) = true := by
  simp only [lineSideRise,decide_eq_true_eq] at hAfter ⊢
  let m := b.1-a.1
  let c := b.2-a.2
  have hNext := line_side_difference (a := a) (b := b) hVW
  have hPrev := line_side_difference (a := a) (b := b) hUV
  have hNonneg : 0 ≤ (m*slope (Q.pt v) (Q.pt w)-c)*((Q.pt w).1-(Q.pt v).1) :=
    hNext ▸ sub_nonneg.mpr hAfter
  have hC : 0 ≤ m*slope (Q.pt v) (Q.pt w)-c := by
    by_contra! hNeg
    exact (not_lt_of_ge hNonneg) (mul_neg_of_neg_of_pos hNeg (sub_pos.mpr hVW))
  have hU : 0 ≤ m*slope (Q.pt u) (Q.pt v)-c :=
    hC.trans (sub_le_sub_right (mul_le_mul_of_nonneg_left hSlope (sub_nonneg.mpr hLine)) _)
  exact sub_nonneg.mp (hPrev.symm ▸ mul_nonneg hU (sub_nonneg.mpr hUV.le))

/-- Projection monotonicity and nonincreasing edge slopes make the
line-side rises prefix-closed. -/
theorem line_side_rises_prefix (Q : Input n) (a b : Point) (hLine : a.1 ≤ b.1)
    {vertices : List (Fin n)}
    (hOrder : vertices.Pairwise fun x y => (Q.pt x).1 < (Q.pt y).1)
    (hTurns : (neighbors vertices).IsChain fun x y =>
      slope (Q.pt y.1) (Q.pt y.2) ≤ slope (Q.pt x.1) (Q.pt x.2)) :
    (neighbors vertices).Pairwise fun x y => lineSideRise Q a b y = true → lineSideRise Q a b x = true := by
  let rel : (Fin n × Fin n) → (Fin n × Fin n) → Prop :=
    fun x y => lineSideRise Q a b y = true → lineSideRise Q a b x = true
  letI : IsTrans (Fin n × Fin n) rel := ⟨fun _ _ _ h₁ h₂ hy => h₁ (h₂ hy)⟩
  apply List.isChain_iff_pairwise.mp
  change (neighbors vertices).IsChain rel
  induction vertices with
  | nil => simp [neighbors]
  | cons u tail ih =>
    cases tail with
    | nil => simp [neighbors]
    | cons v tail =>
      cases tail with
      | nil => simp [neighbors]
      | cons w rest =>
        have hV := (List.pairwise_cons.mp hOrder).2
        have hUV := (List.pairwise_cons.mp hOrder).1 v List.mem_cons_self
        have hVW := (List.pairwise_cons.mp hV).1 w List.mem_cons_self
        change ((u,v) :: (v,w) :: neighbors (w :: rest)).IsChain _ at hTurns ⊢
        obtain ⟨hFirst,hTail⟩ := List.isChain_cons_cons.mp hTurns
        exact List.isChain_cons_cons.mpr
          ⟨line_side_test_before hLine hUV hVW hFirst,ih hV hTail⟩

private theorem value_head_max_of_no_rise (value : Fin n → ℝ) {u : Fin n} {xs : List (Fin n)}
    (hNoRise : ∀ e ∈ neighbors (u :: xs), ¬ value e.1 ≤ value e.2) :
    ∀ v ∈ u :: xs, value v ≤ value u := by
  induction xs generalizing u with
  | nil => intro v hv; rcases List.mem_singleton.mp hv; exact le_rfl
  | cons w xs ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact le_rfl
    · have hHead : value w ≤ value u := le_of_not_ge (hNoRise (u,w) (by simp [neighbors]))
      exact (ih (fun e he => hNoRise e (by simp [neighbors,he])) v hv).trans hHead

/-- The rank after the passing adjacent comparisons is a maximum of the
unimodal value list. Ties select the last point on a flat maximum. -/
theorem peak_at_passing_rank (value : Fin n → ℝ) {vertices : List (Fin n)} (hSome : vertices ≠ [])
    (hPrefix : (neighbors vertices).Pairwise fun a b => value b.1 ≤ value b.2 → value a.1 ≤ value a.2) :
    ∃ v, (vertices.drop ((neighbors vertices).countP fun e => decide (value e.1 ≤ value e.2))).head? = some v ∧
      ∀ x ∈ vertices, value x ≤ value v := by
  induction vertices with
  | nil => exact (hSome rfl).elim
  | cons u rest ih =>
    cases rest with
    | nil => exact ⟨u,rfl,fun x hx => by rcases List.mem_singleton.mp hx; exact le_rfl⟩
    | cons w tail =>
      change ((u,w) :: neighbors (w :: tail)).Pairwise _ at hPrefix
      let test : Fin n × Fin n → Bool := fun e => decide (value e.1 ≤ value e.2)
      obtain ⟨hFirst,hTail⟩ := List.pairwise_cons.mp hPrefix
      by_cases hStep : value u ≤ value w
      · obtain ⟨v,hDrop,hMax⟩ := ih (by simp) hTail
        refine ⟨v,?_,fun x hx => ?_⟩
        · change ((u :: w :: tail).drop (((u,w) :: neighbors (w :: tail)).countP test)).head? = some v
          have hCount : (((u,w) :: neighbors (w :: tail)).countP test) =
              ((neighbors (w :: tail)).countP test)+1 := by simp [List.countP_cons,test,hStep]
          rw [hCount,List.drop_succ_cons]
          exact hDrop
        · rcases List.mem_cons.mp hx with rfl | h
          · exact hStep.trans (hMax w List.mem_cons_self)
          · exact hMax x h
      · have hNo : ∀ e ∈ neighbors (w :: tail), test e = false := by
          intro e he
          simp only [test,decide_eq_false_iff_not]
          exact fun h => hStep (hFirst e he h)
        have hNoAll : ∀ e ∈ neighbors (u :: w :: tail), ¬ value e.1 ≤ value e.2 := by
          intro e he
          change e ∈ (u,w) :: neighbors (w :: tail) at he
          rcases List.mem_cons.mp he with rfl | he
          · exact hStep
          · exact decide_eq_false_iff_not.mp (hNo e he)
        have hCount : (((u,w) :: neighbors (w :: tail)).countP test) = 0 := by
          apply List.countP_eq_zero.mpr
          intro e he hPass
          exact hNoAll e he (decide_eq_true_eq.mp hPass)
        refine ⟨u,?_,value_head_max_of_no_rise value hNoAll⟩
        change ((u :: w :: tail).drop (((u,w) :: neighbors (w :: tail)).countP test)).head? = some u
        rw [hCount]
        rfl

/-- Measure the line-side pivot and certify that its vertex attains the
maximum among all vertices of the arm. -/
theorem line_side_peak_verified (Q : Input n) {cache : Input n} {chain : Tree n}
    (hChain : Balanced cache chain) (hSome : chain.lines ≠ []) (a b : Point) (hLine : a.1 ≤ b.1)
    (hOrder : chain.lines.Pairwise fun x y => (Q.pt x).1 < (Q.pt y).1)
    (hTurns : (neighbors chain.lines).IsChain fun x y =>
      slope (Q.pt y.1) (Q.pt y.2) ≤ slope (Q.pt x.1) (Q.pt x.2)) (charge : ℕ) :
    let result := pivotRank (lineSideRise Q a b) charge chain
    (∃ v, (chain.lines.drop result.out).head? = some v ∧
      ∀ x ∈ chain.lines, orient a b (Q.pt x) ≤ orient a b (Q.pt v)) ∧
      result.steps ≤ (charge+48)*(2*(size chain).log2+1)+8 := by
  let test := lineSideRise Q a b
  have hPrefix := line_side_rises_prefix Q a b hLine hOrder hTurns
  have hRank := pivotRank_correct hChain test charge hPrefix
  have hPeak := peak_at_passing_rank (fun v => orient a b (Q.pt v)) hSome
    (by simpa only [lineSideRise,decide_eq_true_eq] using hPrefix)
  exact ⟨by rw [hRank]; exact hPeak,pivotRank_steps_log hChain test charge⟩

end

end ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence
