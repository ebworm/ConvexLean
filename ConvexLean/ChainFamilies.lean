import ConvexLean.SlopeDepth

/-! Chain occurrences, incident-slope depth and the effect of quadratic
perturbation on a finite family. -/

namespace ConvexLean.CrossingBound

open ChainReplacement (Increasing key_lt_key)
open Directions (edgeSlope)

variable {n m : ℕ} {P : Input n}

structure ChainFamily (P : Input n) (m : ℕ) where
  first : Fin m → Fin n
  last : Fin m → Fin n
  edges : Fin m → List (Edge n)
  increasing : ∀ i, Increasing P (first i) (last i) (edges i)

def Incident (es : List (Edge n)) (u p v : Fin n) : Prop :=
  (u, p) ∈ es ∧ (p, v) ∈ es

private theorem trail_incident_or_endpoint {p s : Fin n} {vs : List (Fin n)} (hp : p ∈ s :: vs) :
    p = s ∨ p = lastFrom s vs ∨ ∃ u v, Incident (trail s vs) u p v := by
  induction vs generalizing s with
  | nil => exact Or.inl (List.mem_singleton.mp hp)
  | cons a as ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Or.inl rfl
    rcases ih hp with rfl | hEnd | ⟨u, v, hu, hv⟩
    · cases as with
      | nil => exact Or.inr (Or.inl rfl)
      | cons b bs => exact Or.inr (Or.inr ⟨s, b, by simp [trail], by simp [trail]⟩)
    · exact Or.inr (Or.inl hEnd)
    · exact Or.inr (Or.inr ⟨u, v, List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hv⟩)

theorem chain_incident_or_endpoint {s t p : Fin n} {es : List (Edge n)} (h : Increasing P s t es)
    (hp : p ∈ chainVertices s es) : p = s ∨ p = t ∨ ∃ u v, Incident es u p v := by
  obtain ⟨he, ht⟩ := path_trail h.path
  rw [← he, ← ht]
  exact trail_incident_or_endpoint (List.mem_toFinset.mp hp)

def ChainFamily.Hit (F : ChainFamily P m) (i : Fin m) (p : Fin n) (t : ℝ) : Prop :=
  ∃ u v, Incident (F.edges i) u p v ∧ edgeSlope P (u, p) < t ∧ t < edgeSlope P (p, v)

noncomputable def ChainFamily.cover (F : ChainFamily P m) (p : Fin n) (t : ℝ) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i => F.Hit i p t

theorem ChainFamily.mem_cover (F : ChainFamily P m) {i : Fin m} {p : Fin n} {t : ℝ} :
    i ∈ F.cover p t ↔ F.Hit i p t := by
  classical
  simp [ChainFamily.cover]

noncomputable def pairSlopes (P : Input n) : Finset ℝ := by
  classical
  exact ((Finset.univ : Finset (Edge n)).filter fun e => e.1 ≠ e.2).image (edgeSlope P)

theorem edgeSlope_mem_pairSlopes {e : Edge n} (he : e.1 ≠ e.2) : edgeSlope P e ∈ pairSlopes P := by
  classical
  exact Finset.mem_image.mpr ⟨e, by simp [he], rfl⟩

def ChainFamily.DepthAtMost (F : ChainFamily P m) (D : ℕ) : Prop :=
  ∀ p t, (F.cover p t).card ≤ D

def ChainFamily.GapDepthAtMost (F : ChainFamily P m) (D : ℕ) : Prop :=
  ∀ p t, GapMidpoint (pairSlopes P) t → (F.cover p t).card ≤ D

theorem ChainFamily.perturbed (F : ChainFamily P m) (hx : Function.Injective fun i => (P.pt i).1) {ε : ℝ}
    (hStrict : ∀ e f : Edge n, e.1 ≠ e.2 → f.1 ≠ f.2 →
      edgeSlope P e < edgeSlope P f → edgeSlope (perturb P hx ε) e < edgeSlope (perturb P hx ε) f) :
    ∃ F' : ChainFamily (perturb P hx ε) m, F'.first = F.first ∧ F'.last = F.last ∧ F'.edges = F.edges := by
  refine ⟨⟨F.first, F.last, F.edges, ?_⟩, rfl, rfl, rfl⟩
  intro i
  have hi := F.increasing i
  refine ⟨hi.path, hi.rightward, ?_⟩
  apply List.pairwise_iff_getElem.mpr
  intro a b ha hb hab
  have hOrd := List.pairwise_iff_getElem.mp hi.ordered a b ha hb hab
  have hAR := hi.rightward (F.edges i)[a] (List.getElem_mem ha)
  have hBR := hi.rightward (F.edges i)[b] (List.getElem_mem hb)
  apply key_lt_key.mpr
  exact hStrict _ _ (fun h => hAR.ne (congrArg (fun z => (P.pt z).1) h))
    (fun h => hBR.ne (congrArg (fun z => (P.pt z).1) h)) (key_lt_key.mp hOrd)

theorem ChainFamily.depth_perturbed {F : ChainFamily P m} {D : ℕ} (hBound : F.GapDepthAtMost D)
    (hx : Function.Injective fun i => (P.pt i).1) {ε : ℝ} (hε : 0 < ε)
    (hStrict : ∀ e f : Edge n, e.1 ≠ e.2 → f.1 ≠ f.2 →
      edgeSlope P e < edgeSlope P f → edgeSlope (perturb P hx ε) e < edgeSlope (perturb P hx ε) f)
    (F' : ChainFamily (perturb P hx ε) m) (hEdge : F'.edges = F.edges) : F'.DepthAtMost D := by
  classical
  intro p t
  let s := F'.cover p t
  by_cases hNonempty : s.Nonempty
  · have hI (i : ↥s) : ∃ u v, Incident (F.edges i.val) u p v ∧
        edgeSlope (perturb P hx ε) (u, p) < t ∧ t < edgeSlope (perturb P hx ε) (p, v) := by
      simpa only [ChainFamily.Hit, hEdge] using (F'.mem_cover.mp i.property)
    choose u v hInc hLo hHi using hI
    let k : Finset ↥s := Finset.univ
    have hk : k.Nonempty := by
      obtain ⟨i, hi⟩ := hNonempty
      exact ⟨⟨i, hi⟩, Finset.mem_univ _⟩
    have hiX (i : ↥s) : (P.pt (u i)).1 < (P.pt p).1 ∧ (P.pt p).1 < (P.pt (v i)).1 :=
      ⟨(F.increasing i.val).rightward _ (hInc i).1, (F.increasing i.val).rightward _ (hInc i).2⟩
    obtain ⟨t', ht'⟩ := original_incident_depth hk u v hx hε hStrict (fun i _ => hiX i)
      (fun i _ => ⟨hLo i, hHi i⟩)
    have hEndpoints (i : ↥s) : edgeSlope P (u i, p) ∈ pairSlopes P ∧ edgeSlope P (p, v i) ∈ pairSlopes P :=
      ⟨edgeSlope_mem_pairSlopes (fun h => (hiX i).1.ne (congrArg (fun z => (P.pt z).1) h)),
       edgeSlope_mem_pairSlopes (fun h => (hiX i).2.ne (congrArg (fun z => (P.pt z).1) h))⟩
    obtain ⟨cut, hCut, hCovers⟩ := common_gap_midpoint hk (pairSlopes P)
      (fun i => edgeSlope P (u i, p)) (fun i => edgeSlope P (p, v i)) (fun i _ => hEndpoints i)
      (fun i hi j hj => (ht' i hi).1.trans (ht' j hj).2)
    have hs : s ⊆ F.cover p cut := by
      intro i hi
      let j : ↥s := ⟨i, hi⟩
      exact F.mem_cover.mpr ⟨u j, v j, hInc j, hCovers j (Finset.mem_univ j)⟩
    exact (Finset.card_le_card hs).trans (hBound p cut hCut)
  · have hEmpty := Finset.not_nonempty_iff_eq_empty.mp hNonempty
    change s.card ≤ D
    simp [hEmpty]

end ConvexLean.CrossingBound
