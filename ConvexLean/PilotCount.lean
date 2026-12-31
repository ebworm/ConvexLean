import ConvexLean.Pilot
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The unweighted edge-count pilot for Lemma 7.2. Each rightward edge
    either has maximum outgoing slope at its source or forms a gap with
    its immediate successor. Only the latter edges are charged to gaps. -/
noncomputable section
namespace ConvexLean.Pilot

open scoped BigOperators

variable {n : ℕ}

private abbrev Edge (n : ℕ) := Fin n × Fin n

private def edgeSlope (P : Input n) (p a : Fin n) : ℝ := slope (P.pt p) (P.pt a)

private def HasSuccessor (P : Input n) (E : Finset (Edge n)) (e : Edge n) : Prop :=
  ∃ b, (e.1, b) ∈ E ∧ edgeSlope P e.1 e.2 < edgeSlope P e.1 b

private theorem least_successor {P : Input n} {E : Finset (Edge n)} {e : Edge n}
    (h : HasSuccessor P E e) : ∃ b, (e.1, b) ∈ E ∧
      edgeSlope P e.1 e.2 < edgeSlope P e.1 b ∧
      ∀ c, (e.1, c) ∈ E → edgeSlope P e.1 e.2 < edgeSlope P e.1 c →
        edgeSlope P e.1 b ≤ edgeSlope P e.1 c := by
  classical
  let candidates := (Finset.univ : Finset (Fin n)).filter fun b =>
    (e.1, b) ∈ E ∧ edgeSlope P e.1 e.2 < edgeSlope P e.1 b
  have hMem (b : Fin n) : b ∈ candidates ↔
      (e.1, b) ∈ E ∧ edgeSlope P e.1 e.2 < edgeSlope P e.1 b := by simp [candidates]
  obtain ⟨c, hc⟩ := h
  obtain ⟨b, hb, hmin⟩ := candidates.exists_min_image (edgeSlope P e.1) ⟨c, (hMem c).mpr hc⟩
  exact ⟨b, (hMem b).mp hb |>.1, (hMem b).mp hb |>.2, fun a ha hs => hmin a ((hMem a).mpr ⟨ha, hs⟩)⟩

private theorem outgoing_slopes_ne {P : Input n} {E : Finset (Edge n)}
    (hE : NoCrossing P E) {p a b : Fin n} (ha : (p, a) ∈ E) (hb : (p, b) ∈ E)
    (hla : (P.pt p).1 < (P.pt a).1) (hlb : (P.pt p).1 < (P.pt b).1) (hne : a ≠ b) :
    edgeSlope P p a ≠ edgeSlope P p b := by
  intro heq
  let limit := min (P.pt a).1 (P.pt b).1
  let x := ((P.pt p).1 + limit) / 2
  have hh : (P.pt p).1 < limit := lt_min hla hlb
  have hl : (P.pt p).1 < x := by dsimp [x]; linarith
  have hr : x < limit := by dsimp [x]; linarith
  have hpa : x < (P.pt a).1 := hr.trans_le (min_le_left ..)
  have hpb : x < (P.pt b).1 := hr.trans_le (min_le_right ..)
  have he : (p, a) ≠ (p, b) := fun ht => hne (congrArg Prod.snd ht)
  apply hE (p, a) ha (p, b) hb he x hl hpa hl hpb
  change slope (P.pt p) (P.pt a) = slope (P.pt p) (P.pt b) at heq
  simp [height, heq]

/-- An oriented straight-line graph with distinct horizontal coordinates and
    disjoint relative edge interiors has at most `3 * n` edges. Every edge
    is stored in its rightward orientation. Equal outgoing slopes are
    excluded by the no-crossing condition even without general position. -/
theorem edge_card_le_three_mul (P : Input n) (E : Finset (Fin n × Fin n))
    (hx : Function.Injective fun i => (P.pt i).1)
    (hRight : ∀ e ∈ E, (P.pt e.1).1 < (P.pt e.2).1)
    (hE : NoCrossing P E) : E.card ≤ 3 * n := by
  classical
  let C := E.filter (HasSuccessor P E)
  let M := E.filter fun e => ¬ HasSuccessor P E e
  have hC (e : Edge n) (he : e ∈ C) : e ∈ E ∧ HasSuccessor P E e := Finset.mem_filter.mp he
  have hM (e : Edge n) (he : e ∈ M) : e ∈ E ∧ ¬ HasSuccessor P E e := Finset.mem_filter.mp he
  have hAngle {e f : Edge n} (he : e ∈ E) (hf : f ∈ E) (hs : e.1 = f.1) (hne : e ≠ f) :
      edgeSlope P e.1 e.2 ≠ edgeSlope P f.1 f.2 := by
    have hf' : (e.1, f.2) ∈ E := by simpa only [hs] using hf
    have hrf : (P.pt e.1).1 < (P.pt f.2).1 := by simpa only [hs] using hRight f hf
    have hne' : e.2 ≠ f.2 := fun hh => hne (Prod.ext hs hh)
    have he' : (e.1, e.2) ∈ E := he
    have hh := outgoing_slopes_ne hE he' hf' (hRight e he) hrf hne'
    simpa only [hs] using hh
  have hMcard : M.card ≤ n := by
    have hinj : Set.InjOn (Prod.fst : Edge n → Fin n) (M : Set (Edge n)) := by
      intro e he f hf hs
      by_contra hne
      obtain ⟨he, hme⟩ := hM e he
      obtain ⟨hf, hmf⟩ := hM f hf
      rcases lt_or_gt_of_ne (hAngle he hf hs hne) with hlt | hgt
      · apply hme
        exact ⟨f.2, by simpa only [hs] using hf, by simpa only [hs] using hlt⟩
      · apply hmf
        exact ⟨e.2, by simpa only [← hs] using he, by simpa only [← hs] using hgt⟩
    simpa using (Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin n)))
      Prod.fst (fun _ _ => Finset.mem_univ _) hinj)
  let next (e : Edge n) : Fin n :=
    if h : HasSuccessor P E e then Classical.choose (least_successor h) else e.2
  have hNext (e : Edge n) (he : e ∈ C) :
      (e.1, next e) ∈ E ∧ edgeSlope P e.1 e.2 < edgeSlope P e.1 (next e) ∧
      ∀ c, (e.1, c) ∈ E → edgeSlope P e.1 e.2 < edgeSlope P e.1 c →
        edgeSlope P e.1 (next e) ≤ edgeSlope P e.1 c := by
    have h := (hC e he).2
    simpa only [next, dif_pos h] using Classical.choose_spec (least_successor h)
  let gap (e : Edge n) : Gap n := ⟨e.1, e.2, next e⟩
  have hFirstExists (e : Edge n) (he : e ∈ C) : ∃ q, FirstCandidate P (gap e) q :=
    firstCandidate_exists (hRight e (hC e he).1) (hRight _ (hNext e he).1) (hNext e he).2.1
  let charge (e : Edge n) : Fin n :=
    if he : e ∈ C then Classical.choose (hFirstExists e he) else e.1
  have hFirst (e : Edge n) (he : e ∈ C) : FirstCandidate P (gap e) (charge e) := by
    simpa only [charge, dif_pos he] using Classical.choose_spec (hFirstExists e he)
  have hSame {q : Fin n} {e f : Edge n} (he : e ∈ C) (hf : f ∈ C)
      (hs : e.1 = f.1) (hSlope : edgeSlope P e.1 e.2 < edgeSlope P f.1 f.2)
      (hq : (P.pt e.1).1 < (P.pt q).1) : highAt P (gap e) (P.pt q).1 ≤ lowAt P (gap f) (P.pt q).1 := by
    have hmem : (e.1, f.2) ∈ E := by simpa only [hs] using (hC f hf).1
    have hs' : edgeSlope P e.1 e.2 < edgeSlope P e.1 f.2 := by simpa only [hs] using hSlope
    have hn := (hNext e he).2.2 f.2 hmem hs'
    have hv := add_le_add_left (mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr hq.le)) (P.pt e.1).2
    simpa [highAt, lowAt, gap, height, edgeSlope, hs] using hv
  have hFiber (q : Fin n) : (C.filter fun e => charge e = q).card ≤ 2 := by
    apply intervals_card_le_two _ (fun e => lowAt P (gap e) (P.pt q).1)
      (fun e => highAt P (gap e) (P.pt q).1) (P.pt q).2
    · intro e he
      obtain ⟨he, hq⟩ := Finset.mem_filter.mp he
      have hh := hFirst e he
      rw [hq] at hh
      exact lowAt_lt_highAt (hNext e he).2.1 hh.1.1
    · intro e he
      obtain ⟨he, hq⟩ := Finset.mem_filter.mp he
      have hh := hFirst e he
      rw [hq] at hh
      exact ⟨hh.1.2.2.2.1, hh.1.2.2.2.2⟩
    · intro e he f hf hne
      obtain ⟨he, hqe⟩ := Finset.mem_filter.mp he
      obtain ⟨hf, hqf⟩ := Finset.mem_filter.mp hf
      have hfe := hFirst e he
      have hff := hFirst f hf
      rw [hqe] at hfe
      rw [hqf] at hff
      rcases lt_trichotomy (P.pt e.1).1 (P.pt f.1).1 with hlt | heq | hgt
      · exact interval_separated_of_source_lt hE (hC e he).1 (hNext e he).1
          (hC f hf).1 (hNext f hf).1 hfe hff.1 hlt
      · have hs := hx heq
        rcases lt_or_gt_of_ne (hAngle (hC e he).1 (hC f hf).1 hs hne) with hlo | hhi
        · exact Or.inl (hSame he hf hs hlo hfe.1.1)
        · exact Or.inr (hSame hf he hs.symm hhi hff.1.1)
      · exact (interval_separated_of_source_lt hE (hC f hf).1 (hNext f hf).1
          (hC e he).1 (hNext e he).1 hff hfe.1 hgt).symm
  have hCcard : C.card ≤ 2 * n := by
    have hsum : C.card = ∑ q : Fin n, (C.filter fun e => charge e = q).card :=
      Finset.card_eq_sum_card_fiberwise (f := charge) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    rw [hsum]
    calc
      _ ≤ ∑ _ : Fin n, 2 := Finset.sum_le_sum fun q _ => hFiber q
      _ = _ := by simp [Nat.mul_comm]
  have hPart : C.card + M.card = E.card := Finset.card_filter_add_card_filter_not _
  omega

end ConvexLean.Pilot
