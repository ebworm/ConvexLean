import ConvexLean.ChainFamilies

/-! Counting charge triples by endpoint and internal-vertex fibers. -/

namespace ConvexLean.CrossingBound

variable {n m D : ℕ}

noncomputable def tangentSlope (P : Input n) (B : Finset (Fin n)) (p : Fin n) : ℝ := by
  classical
  let S := (B.filter fun v => (P.pt p).1 < (P.pt v).1).image fun v => slope (P.pt p) (P.pt v)
  exact if h : S.Nonempty then S.min' h else 0

theorem tangentSlope_eq {P : Input n} {A B : Finset (Fin n)} {e f : Edge n} {p q : Fin n}
    (hGP : Projection.GeneralPosition P) (h : Charge P A B e f p q) :
    tangentSlope P B p = slope (P.pt p) (P.pt q) := by
  classical
  obtain ⟨x, hp, hq, _⟩ := h.meet
  let S := (B.filter fun v => (P.pt p).1 < (P.pt v).1).image fun v => slope (P.pt p) (P.pt v)
  have hm : slope (P.pt p) (P.pt q) ∈ S := Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨h.q_right, hp.trans hq⟩, rfl⟩
  have hne : S.Nonempty := ⟨_, hm⟩
  have he : tangentSlope P B p = S.min' hne := by simp [tangentSlope, S, hne]
  rw [he]
  apply le_antisymm (S.min'_le _ hm)
  apply Finset.le_min'
  intro r hr
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨hvB, hvX⟩ := Finset.mem_filter.mp hv
  exact (lower_support_min_slope hGP (hp.trans hq) h.support v (Finset.mem_union_right _ hvB) hvX).1

theorem crossing_slopes_ne {P : Input n} (hGP : Projection.GeneralPosition P) {e f : Edge n}
    (hne : e ≠ f) (hCross : Crosses P e f) : Directions.edgeSlope P e ≠ Directions.edgeSlope P f := by
  intro hs
  obtain ⟨x, hae, hbe, haf, hbf, hMeet⟩ := hCross
  have hDisj := crossing_distinctEnds hGP (hae.trans hbe) (haf.trans hbf) hne ⟨x, hae, hbe, haf, hbf, hMeet⟩
  have hNe1 : e.1 ≠ f.1 := by
    intro h
    exact Finset.disjoint_left.mp hDisj (show e.1 ∈ ({e.1, e.2} : Finset _) by simp) (by simp [h])
  have hNe2 : e.2 ≠ f.1 := by
    intro h
    exact Finset.disjoint_left.mp hDisj (show e.2 ∈ ({e.1, e.2} : Finset _) by simp) (by simp [h])
  have hNe3 : e.1 ≠ e.2 := fun h => (hae.trans hbe).ne (congrArg (fun z => (P.pt z).1) h)
  apply hGP e.1 e.2 f.1 hNe3 hNe1 hNe2
  change slope (P.pt e.1) (P.pt e.2) = slope (P.pt f.1) (P.pt f.2) at hs
  have hEq (y : ℝ) : height (P.pt e.1) (P.pt e.2) y = height (P.pt f.1) (P.pt f.2) y := by
    unfold height at hMeet ⊢
    rw [hs] at hMeet ⊢
    linarith only [hMeet]
  rw [orient_eq_height (hae.trans hbe).ne', hEq, height_left, sub_self, mul_zero]

private noncomputable def fiberCode (s : Finset (Fin m)) (hs : s.card ≤ D) : ↥s → Fin D :=
  fun x => Fin.castLE hs (Fintype.equivFinOfCardEq (Fintype.card_coe s) x)

private theorem fiberCode_injective (s : Finset (Fin m)) (hs : s.card ≤ D) :
    Function.Injective (fiberCode s hs) := by
  intro a b h
  apply (Fintype.equivFinOfCardEq (Fintype.card_coe s)).injective
  have he := congrArg (fun i : Fin D => i.val) h
  exact Fin.ext he

theorem card_charges {J : Type*} [DecidableEq J] (T : Finset J) (a b : J → Fin m) (p : J → Fin n)
    (start stop : Fin m → Fin n) (fiber : Fin m → Fin n → Finset (Fin m))
    (hFiber : ∀ j v, (fiber j v).card ≤ D)
    (hClass : ∀ x ∈ T, p x = start (a x) ∨ p x = stop (a x) ∨ a x ∈ fiber (b x) (p x))
    (hInj : ∀ x ∈ T, ∀ y ∈ T, a x = a y → b x = b y → p x = p y → x = y) :
    T.card ≤ m * (n * D + 2 * m) := by
  classical
  let ends := T.filter fun x => p x = start (a x) ∨ p x = stop (a x)
  let inside := T \ ends
  have hEnds : ends ⊆ T := Finset.filter_subset _ _
  let endCode (x : ↥ends) : Fin m × Fin m × Bool :=
    (b x.val, a x.val, if p x.val = start (a x.val) then true else false)
  have hEndCode (x : ↥ends) : p x.val = if (endCode x).2.2 then start (a x.val) else stop (a x.val) := by
    have hm := (Finset.mem_filter.mp x.property).2
    by_cases h : p x.val = start (a x.val)
    · simp [endCode, h]
    · simpa [endCode, h] using hm.resolve_left h
  have hEndInj : Function.Injective endCode := by
    intro x y h
    apply Subtype.ext
    have hb : b x.val = b y.val := congrArg Prod.fst h
    have ha : a x.val = a y.val := congrArg (fun z => z.2.1) h
    have hc := congrArg (fun z => z.2.2) h
    apply hInj x.val (hEnds x.property) y.val (hEnds y.property) ha hb
    rw [hEndCode x, hEndCode y, hc, ha]
  have hEndSize : ends.card ≤ m * (m * 2) := by
    simpa using Fintype.card_le_of_injective endCode hEndInj
  have occ (x : ↥inside) : a x.val ∈ fiber (b x.val) (p x.val) := by
    obtain ⟨hT, hNot⟩ := Finset.mem_sdiff.mp x.property
    rcases hClass x.val hT with hl | hr | hi
    · exact (hNot (Finset.mem_filter.mpr ⟨hT, Or.inl hl⟩)).elim
    · exact (hNot (Finset.mem_filter.mpr ⟨hT, Or.inr hr⟩)).elim
    · exact hi
  let inCode (x : ↥inside) : Fin m × Fin n × Fin D :=
    (b x.val, p x.val, fiberCode (fiber (b x.val) (p x.val)) (hFiber _ _) ⟨a x.val, occ x⟩)
  have code_inj {b₁ b₂ : Fin m} {p₁ p₂ : Fin n} {a₁ a₂ : Fin m}
      (ha₁ : a₁ ∈ fiber b₁ p₁) (ha₂ : a₂ ∈ fiber b₂ p₂) (hb : b₁ = b₂) (hp : p₁ = p₂)
      (hc : fiberCode (fiber b₁ p₁) (hFiber b₁ p₁) ⟨a₁, ha₁⟩ =
        fiberCode (fiber b₂ p₂) (hFiber b₂ p₂) ⟨a₂, ha₂⟩) : a₁ = a₂ := by
    subst b₂ p₂
    exact congrArg Subtype.val (fiberCode_injective _ _ hc)
  have hInCode : Function.Injective inCode := by
    intro x y h
    apply Subtype.ext
    have hb : b x.val = b y.val := congrArg Prod.fst h
    have hp : p x.val = p y.val := congrArg (fun z => z.2.1) h
    have hc := congrArg (fun z => z.2.2) h
    apply hInj x.val (Finset.mem_sdiff.mp x.property).1 y.val (Finset.mem_sdiff.mp y.property).1 ?_ hb hp
    exact code_inj (occ x) (occ y) hb hp hc
  have hInSize : inside.card ≤ m * (n * D) := by
    simpa using Fintype.card_le_of_injective inCode hInCode
  rw [← Finset.card_sdiff_add_card_eq_card hEnds]
  calc
    _ ≤ m * (n * D) + m * (m * 2) := Nat.add_le_add hInSize hEndSize
    _ = _ := by rw [Nat.mul_add, Nat.mul_comm 2 m]

end ConvexLean.CrossingBound
