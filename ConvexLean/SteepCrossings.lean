import ConvexLean.ChargeCounting

/-! Orient each crossing by slope and expand its two multiplicities. -/

namespace ConvexLean.CrossingBound

open Directions (edgeSlope)
open scoped BigOperators

variable {n m D : ℕ} {P : Input n}

open Classical in
noncomputable def steepPairs (P : Input n) (E : Finset (Edge n)) : Finset (Edge n × Edge n) :=
  (E ×ˢ E).filter fun ef => edgeSlope P ef.2 < edgeSlope P ef.1 ∧ Crosses P ef.1 ef.2

theorem mem_steepPairs {E : Finset (Edge n)} {e f : Edge n} :
    (e, f) ∈ steepPairs P E ↔ e ∈ E ∧ f ∈ E ∧ edgeSlope P f < edgeSlope P e ∧ Crosses P e f := by
  classical
  simp [steepPairs, and_assoc]

open Classical in
noncomputable def orientedCrossing (P : Input n) (ef : Edge n × Edge n) : Edge n × Edge n :=
  if edgeSlope P ef.2 < edgeSlope P ef.1 then ef else ef.swap

private theorem not_reverse_precedes {e f : Edge n} (h : Precedes e f) : ¬ Precedes f e := by
  intro h'
  rcases h with h | ⟨he, h⟩ <;> rcases h' with h' | ⟨hf, h'⟩
  · exact lt_asymm h h'
  · exact h.ne hf.symm
  · exact h'.ne he.symm
  · exact lt_asymm h h'

private theorem preceding_ne {e f : Edge n} (h : Precedes e f) : e ≠ f := by
  intro he
  subst f
  exact not_reverse_precedes h h

theorem orientedCrossing_image (hGP : Projection.GeneralPosition P) (E : Finset (Edge n)) :
    (crossingPairs P E).image (orientedCrossing P) = steepPairs P E := by
  classical
  ext ef
  obtain ⟨e, f⟩ := ef
  constructor
  · intro h
    obtain ⟨⟨u, v⟩, h', hEq⟩ := Finset.mem_image.mp h
    obtain ⟨hu, hv, hPr, hC⟩ := mem_crossingPairs.mp h'
    have hNe := crossing_slopes_ne hGP (preceding_ne hPr) hC
    by_cases hLt : edgeSlope P v < edgeSlope P u
    · simp [orientedCrossing, hLt] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      exact mem_steepPairs.mpr ⟨hu, hv, hLt, hC⟩
    · have hGt := lt_of_le_of_ne (le_of_not_gt hLt) hNe
      simp [orientedCrossing, hLt] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      exact mem_steepPairs.mpr ⟨hv, hu, hGt, hC.symm⟩
  · intro h
    obtain ⟨he, hf, hs, hc⟩ := mem_steepPairs.mp h
    have hn : e ≠ f := fun heq => (lt_irrefl (edgeSlope P e)) (heq ▸ hs)
    rcases precedes_or_reverse hn with h' | h'
    · exact Finset.mem_image.mpr ⟨(e, f), mem_crossingPairs.mpr ⟨he, hf, h', hc⟩, by simp [orientedCrossing, hs]⟩
    · exact Finset.mem_image.mpr ⟨(f, e), mem_crossingPairs.mpr ⟨hf, he, h', hc.symm⟩,
        by simp [orientedCrossing, hs.not_gt]⟩

theorem orientedCrossing_injOn (E : Finset (Edge n)) :
    Set.InjOn (orientedCrossing P) (crossingPairs P E : Set (Edge n × Edge n)) := by
  classical
  intro e he f hf hEq
  obtain ⟨u, v⟩ := e
  obtain ⟨a, b⟩ := f
  have ⟨_, _, hE, _⟩ := mem_crossingPairs.mp he
  have ⟨_, _, hF, _⟩ := mem_crossingPairs.mp hf
  by_cases h₁ : edgeSlope P v < edgeSlope P u <;> by_cases h₂ : edgeSlope P b < edgeSlope P a
  · simpa [orientedCrossing, h₁, h₂] using hEq
  · simp [orientedCrossing, h₁, h₂] at hEq
    obtain ⟨rfl, rfl⟩ := hEq
    exact (not_reverse_precedes hE hF).elim
  · simp [orientedCrossing, h₁, h₂] at hEq
    obtain ⟨rfl, rfl⟩ := hEq
    exact (not_reverse_precedes hE hF).elim
  · simp [orientedCrossing, h₁, h₂] at hEq ⊢
    exact ⟨hEq.2, hEq.1⟩

theorem crossing_weights_reorient (hGP : Projection.GeneralPosition P) (E : Finset (Edge n)) (w : Edge n → ℝ) :
    (∑ ef ∈ crossingPairs P E, w ef.1 * w ef.2) = ∑ ef ∈ steepPairs P E, w ef.1 * w ef.2 := by
  classical
  rw [← orientedCrossing_image hGP E, Finset.sum_image (orientedCrossing_injOn E)]
  apply Finset.sum_congr rfl
  intro ef _
  unfold orientedCrossing
  split <;> simp [mul_comm]

noncomputable def steepTerms (P : Input n) (E : Finset (Edge n)) (uses : Edge n → Finset (Fin m)) :
    Finset (Sigma fun _ : Edge n × Edge n => Fin m × Fin m) :=
  (steepPairs P E).sigma fun ef => uses ef.1 ×ˢ uses ef.2

theorem steepTerms_card (P : Input n) (E : Finset (Edge n)) (uses : Edge n → Finset (Fin m)) :
    (steepTerms P E uses).card = ∑ ef ∈ steepPairs P E, (uses ef.1).card * (uses ef.2).card := by
  simp [steepTerms, Finset.card_sigma]

theorem steepTerms_card_bound (F : ChainFamily P m) (E : Finset (Edge n)) (uses : Edge n → Finset (Fin m))
    (hUses : ∀ e i, i ∈ uses e → e ∈ F.edges i) (hx : Function.Injective fun i => (P.pt i).1)
    (hGP : Projection.GeneralPosition P) (hDepth : F.DepthAtMost D) :
    (steepTerms P E uses).card ≤ m * (n * D + 2 * m) := by
  classical
  let T := steepTerms P E uses
  let a (x : ↥T) : Fin m := x.val.2.1
  let b (x : ↥T) : Fin m := x.val.2.2
  let A (i : Fin m) := chainVertices (F.first i) (F.edges i)
  have hEdges (x : ↥T) : x.val.1.1 ∈ F.edges (a x) ∧ x.val.1.2 ∈ F.edges (b x) := by
    have H := Finset.mem_product.mp (Finset.mem_sigma.mp x.property).2
    exact ⟨hUses _ _ H.1, hUses _ _ H.2⟩
  have hWitness (x : ↥T) : ∃ p q, Charge P (A (a x)) (A (b x)) x.val.1.1 x.val.1.2 p q := by
    have ⟨_, _, hAngle, hCross⟩ := mem_steepPairs.mp (Finset.mem_sigma.mp x.property).1
    exact exists_charge (F.increasing _) (F.increasing _) (hEdges x).1 (hEdges x).2 hCross hAngle
  choose p q H using hWitness
  let fiber (j : Fin m) (v : Fin n) := F.cover v (tangentSlope P (A j) v)
  have hClass (x : ↥T) : p x = F.first (a x) ∨ p x = F.last (a x) ∨ a x ∈ fiber (b x) (p x) := by
    rcases chain_incident_or_endpoint (F.increasing (a x)) (H x).p_left with h | h | ⟨u, v, hu, hv⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · have hU := (chain_edge_vertices (F.increasing _) hu).1
      have hV := (chain_edge_vertices (F.increasing _) hv).2
      have hXU := (F.increasing (a x)).rightward _ hu
      have hXV := (F.increasing (a x)).rightward _ hv
      have hHit := charge_hits_incident hGP (H x) hU hV hXU hXV
      refine Or.inr (Or.inr (F.mem_cover.mpr ⟨u, v, ⟨hu, hv⟩, ?_⟩))
      simpa only [tangentSlope_eq hGP (H x)] using hHit
  have hInj (x y : ↥T) (ha : a x = a y) (hb : b x = b y) (hp : p x = p y) : x = y := by
    have hy := H y
    rw [← ha, ← hb, ← hp] at hy
    have hyE := hEdges y
    rw [← ha, ← hb] at hyE
    obtain ⟨he, hf⟩ := charge_injective hx hGP (F.increasing (a x)) (F.increasing (b x))
      (hEdges x).1 (hEdges x).2 hyE.1 hyE.2 (H x) hy
    exact Subtype.ext (Sigma.ext (Prod.ext he hf) (heq_of_eq (Prod.ext ha hb)))
  have hBound := card_charges (Finset.univ : Finset ↥T) a b p F.first F.last fiber
    (fun j v => hDepth v (tangentSlope P (A j) v)) (fun x _ => hClass x)
    (fun x _ y _ => hInj x y)
  simpa [T] using hBound

end ConvexLean.CrossingBound
