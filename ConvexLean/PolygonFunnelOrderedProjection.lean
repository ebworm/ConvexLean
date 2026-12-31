import ConvexLean.PolygonFunnelSlopeShape

/-! An arm with global supporting lines has no internal maximum in an
ordered projection of the terminal triangle. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence

open scoped List Topology

noncomputable section

variable {n : ℕ}

/-- Choose a generic projection which places three noncollinear vertices
in the prescribed order. -/
theorem exists_generic_projection_order (P : Input n)
    (hX : Function.Injective fun u => (P.pt u).1) {a b c : Fin n}
    (hTurn : orient (P.pt a) (P.pt b) (P.pt c) ≠ 0) :
    ∃ dir : Point, dir ≠ (0,0) ∧ Function.Injective (fun u => (directionChart dir (P.pt u)).1) ∧
      (directionChart dir (P.pt a)).1 < (directionChart dir (P.pt b)).1 ∧
      (directionChart dir (P.pt b)).1 < (directionChart dir (P.pt c)).1 := by
  let A := P.pt a
  let B := P.pt b
  let C := P.pt c
  let Δ := orient A B C
  have hΔ : Δ ≠ 0 := hTurn
  let d : Point := (((C.2-A.2)-2*(B.2-A.2))/Δ,(2*(B.1-A.1)-(C.1-A.1))/Δ)
  have hB : (directionChart d B).1-(directionChart d A).1 = 1 := by
    unfold directionChart d
    dsimp
    field_simp [hΔ]
    unfold Δ orient
    ring
  have hC : (directionChart d C).1-(directionChart d A).1 = 2 := by
    unfold directionChart d
    dsimp
    field_simp [hΔ]
    unfold Δ orient
    ring
  let perturbed (k : ℝ) : Point := (d.1+k,d.2)
  let atX (i : Fin n) (k : ℝ) := (directionChart (perturbed k) (P.pt i)).1
  have hContinuous (i : Fin n) : Continuous (atX i) := by unfold atX directionChart perturbed; fun_prop
  let U := {k | atX a k < atX b k} ∩ {k | atX b k < atX c k}
  have hOpen : IsOpen U := (isOpen_lt (hContinuous a) (hContinuous b)).inter
    (isOpen_lt (hContinuous b) (hContinuous c))
  have hZero : (0 : ℝ) ∈ U := by
    have hOne : (directionChart d A).1 < (directionChart d B).1 := by linarith
    have hTwo : (directionChart d B).1 < (directionChart d C).1 := by linarith
    exact ⟨by simpa [atX,perturbed,A,B] using hOne,by simpa [atX,perturbed,B,C] using hTwo⟩
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hZero)
  let forbidden := Finset.univ.image fun e : Fin n × Fin n =>
    ((directionChart d (P.pt e.2)).1-(directionChart d (P.pt e.1)).1)/((P.pt e.1).1-(P.pt e.2).1)
  obtain ⟨k,hk,hGood⟩ := (Set.Ioo_infinite (show -ε < ε by linarith)).exists_notMem_finset forbidden
  have hkBall : k ∈ Metric.ball (0 : ℝ) ε := by simpa [Metric.mem_ball,Real.dist_eq,abs_lt] using hk
  have hSorted := hBall hkBall
  have hFirst : atX a k < atX b k := hSorted.1
  have hSecond : atX b k < atX c k := hSorted.2
  have hDir : perturbed k ≠ (0,0) := by
    intro h
    simp [atX,h,directionChart] at hFirst
  refine ⟨perturbed k,hDir,?_,hFirst,hSecond⟩
  intro i j hEq
  by_contra hNe
  have hDx : (P.pt i).1 ≠ (P.pt j).1 := fun h => hNe (hX h)
  have hBad : k = ((directionChart d (P.pt j)).1-(directionChart d (P.pt i)).1)/((P.pt i).1-(P.pt j).1) := by
    apply (eq_div_iff (sub_ne_zero.mpr hDx)).mpr
    change (d.1+k)*(P.pt i).1+d.2*(P.pt i).2 = (d.1+k)*(P.pt j).1+d.2*(P.pt j).2 at hEq
    unfold directionChart
    dsimp
    linear_combination hEq
  exact hGood (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,hBad.symm⟩)

/-- A right-turn corner that changes from increasing to decreasing
abscissa maximizes abscissa over its two supporting half-planes. -/
theorem abscissa_le_of_supported_right_peak {a b c w : Point}
    (hIn : a.1 < b.1) (hOut : c.1 < b.1) (hTurn : orient a b c < 0)
    (hAB : orient a b w ≤ 0) (hBC : orient b c w ≤ 0) : w.1 ≤ b.1 := by
  have hIdentity : (b.1-c.1)*orient a b w+(b.1-a.1)*orient b c w =
      -orient a b c*(w.1-b.1) := by unfold orient; ring
  have hNonpos := add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hOut.le) hAB)
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hIn.le) hBC)
  rw [hIdentity] at hNonpos
  by_contra! hBad
  exact (not_lt_of_ge hNonpos) (mul_pos (neg_pos.mpr hTurn) (sub_pos.mpr hBad))

private theorem isChain_of_forward_turn {α : Type*} (rel : α → α → Prop) {a b : α}
    (tail : List α) (hFirst : rel a b)
    (hNext : ∀ u v w, [u,v,w] <:+: a :: b :: tail → rel u v → rel v w) :
    (a :: b :: tail).IsChain rel := by
  induction tail generalizing a b with
  | nil => simpa using hFirst
  | cons c tail ih =>
    have hTrip : [a,b,c] <:+: a :: b :: c :: tail := List.infix_append_left
    have hTail : b :: c :: tail <:+: a :: b :: c :: tail := by
      have h : b :: c :: tail <:+: [a] ++ (b :: c :: tail) := List.infix_append_right
      exact h
    exact List.isChain_cons_cons.mpr ⟨hFirst,ih (hNext a b c hTrip hFirst)
      (fun u v w hOne => hNext u v w (hOne.trans hTail))⟩

/-- Starting at its projection minimum, a right-turn arm with supported
edges has increasing abscissae up to its projection maximum. -/
theorem strictly_ordered_of_supporting_right_turns (Q : Input n)
    (hX : Function.Injective fun u => (Q.pt u).1) {a b terminal : Fin n} {tail : List (Fin n)}
    (hFirst : (Q.pt a).1 < (Q.pt b).1)
    (hTurn : ∀ u v w, [u,v,w] <:+: a :: b :: tail → orient (Q.pt u) (Q.pt v) (Q.pt w) < 0)
    (hSupports : ∀ u v, [u,v] <:+: a :: b :: tail → orient (Q.pt u) (Q.pt v) (Q.pt terminal) ≤ 0)
    (hBelow : ∀ u v w, [u,v,w] <:+: a :: b :: tail → (Q.pt v).1 < (Q.pt terminal).1) :
    (a :: b :: tail).Pairwise fun u v => (Q.pt u).1 < (Q.pt v).1 := by
  let rel : Fin n → Fin n → Prop := fun u v => (Q.pt u).1 < (Q.pt v).1
  letI : IsTrans (Fin n) rel := ⟨fun _ _ _ h₁ h₂ => h₁.trans h₂⟩
  apply List.isChain_iff_pairwise.mp
  apply isChain_of_forward_turn rel tail hFirst
  intro u v w hTrip hIn
  have hVW : v ≠ w := by
    intro hEq
    subst w
    have hZero : orient (Q.pt u) (Q.pt v) (Q.pt v) = 0 := by simp [orient,mul_comm]
    exact (hTurn u v v hTrip).ne hZero
  have hUV : [u,v] <:+: a :: b :: tail := List.infix_append_left.trans hTrip
  have hVW' : [v,w] <:+: [u] ++ [v,w] := List.infix_append_right
  change (Q.pt v).1 < (Q.pt w).1
  by_contra! hBad
  have hOut := lt_of_le_of_ne hBad (fun h => hVW (hX h.symm))
  have hBound := abscissa_le_of_supported_right_peak hIn hOut (hTurn u v w hTrip)
    (hSupports u v hUV) (hSupports v w (hVW'.trans hTrip))
  exact (not_lt_of_ge hBound) (hBelow u v w hTrip)

end

end ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence
