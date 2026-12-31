import ConvexLean.Geometry
import Mathlib.Data.Fintype.Card

/-! The vertical-interval argument used in the straight-line edge bound
    pilot for Lemma 7.2. -/
noncomputable section

namespace ConvexLean.Pilot

/-- At most two positive-width, pairwise interior-disjoint closed intervals
    can contain one fixed height. -/
theorem intervals_card_le_two {ι : Type} (s : Finset ι) (lo hi : ι → ℝ) (y : ℝ)
    (hWidth : ∀ i ∈ s, lo i < hi i)
    (hAt : ∀ i ∈ s, lo i ≤ y ∧ y ≤ hi i)
    (hSep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i) :
    s.card ≤ 2 := by
  classical
  let side : ι → Bool := fun i => decide (lo i < y)
  have hInj : Set.InjOn side (s : Set ι) := by
    intro i hiMem j hjMem hEq
    by_contra! hNe
    have hSide : lo i < y ↔ lo j < y := by
      change decide (lo i < y) = decide (lo j < y) at hEq
      refine ⟨fun h => of_decide_eq_true ?_, fun h => of_decide_eq_true ?_⟩
      · rw [← hEq]
        exact decide_eq_true h
      · rw [hEq]
        exact decide_eq_true h
    obtain ⟨hil, hih⟩ := hAt i hiMem
    obtain ⟨hjl, hjh⟩ := hAt j hjMem
    by_cases hL : lo i < y
    · obtain hij | hji := hSep i hiMem j hjMem hNe
      · exact (hSide.mp hL).not_ge (hih.trans hij)
      · exact hL.not_ge (hjh.trans hji)
    · have hiEq := hil.antisymm (le_of_not_gt hL)
      have hjEq := hjl.antisymm (le_of_not_gt (mt hSide.mpr hL))
      obtain hij | hji := hSep i hiMem j hjMem hNe
      · exact (hWidth i hiMem).not_ge (hij.trans (hjEq.trans hiEq.symm).le)
      · exact (hWidth j hjMem).not_ge (hji.trans (hiEq.trans hjEq.symm).le)
  have hCard := Finset.card_le_card_of_injOn (t := (Finset.univ : Finset Bool))
    side (fun _ _ => Finset.mem_univ _) hInj
  simpa [Fintype.univ_bool] using hCard

/-- Two affine height functions that exchange order have an intersection
    strictly between the two comparison coordinates. -/
theorem height_crossing (a b c d : Point) {l r : ℝ} (hlr : l < r)
    (hl : height a b l < height c d l) (hr : height c d r < height a b r) :
    ∃ x, l < x ∧ x < r ∧ height a b x = height c d x := by
  let dl := height a b l - height c d l
  let dr := height a b r - height c d r
  have hn : dl < 0 := sub_neg.mpr hl
  have hp : 0 < dr := sub_pos.mpr hr
  have hd : 0 < dr - dl := sub_pos.mpr (hn.trans hp)
  let t := -dl / (dr - dl)
  have ht0 : 0 < t := div_pos (neg_pos.mpr hn) hd
  have ht1 : t < 1 := (div_lt_iff₀ hd).mpr (by linarith)
  have ht : t * (dr - dl) = -dl := div_mul_cancel₀ _ hd.ne'
  let x := (1 - t) * l + t * r
  have hxL : 0 < x - l := by
    have hh := mul_pos ht0 (sub_pos.mpr hlr)
    change 0 < (1 - t) * l + t * r - l
    convert hh using 1 <;> ring
  have hxR : 0 < r - x := by
    have hh := mul_pos (sub_pos.mpr ht1) (sub_pos.mpr hlr)
    change 0 < r - ((1 - t) * l + t * r)
    convert hh using 1 <;> ring
  refine ⟨x, sub_pos.mp hxL, sub_pos.mp hxR, ?_⟩
  dsimp only [x]
  have hsum : (1 - t) + t = 1 := by ring
  rw [height_affine a b l r _ _ hsum, height_affine c d l r _ _ hsum]
  dsimp only [dl, dr] at ht
  linear_combination ht

variable {n : ℕ}

structure Gap (n : ℕ) where
  source : Fin n
  lower : Fin n
  upper : Fin n
  deriving DecidableEq

def lowAt (P : Input n) (g : Gap n) (x : ℝ) := height (P.pt g.source) (P.pt g.lower) x
def highAt (P : Input n) (g : Gap n) (x : ℝ) := height (P.pt g.source) (P.pt g.upper) x

def Candidate (P : Input n) (g : Gap n) (q : Fin n) : Prop :=
  (P.pt g.source).1 < (P.pt q).1 ∧ (P.pt q).1 ≤ (P.pt g.lower).1 ∧
    (P.pt q).1 ≤ (P.pt g.upper).1 ∧ lowAt P g (P.pt q).1 ≤ (P.pt q).2 ∧
      (P.pt q).2 ≤ highAt P g (P.pt q).1

def FirstCandidate (P : Input n) (g : Gap n) (q : Fin n) : Prop :=
  Candidate P g q ∧ ∀ r, Candidate P g r → (P.pt q).1 ≤ (P.pt r).1

theorem lowAt_lt_highAt {P : Input n} {g : Gap n} {x : ℝ}
    (hSlope : slope (P.pt g.source) (P.pt g.lower) <
      slope (P.pt g.source) (P.pt g.upper)) (hx : (P.pt g.source).1 < x) :
    lowAt P g x < highAt P g x :=
  add_lt_add_right (mul_lt_mul_of_pos_right hSlope (sub_pos.mpr hx)) _

/-- The nearer of the two endpoints qualifies, so the first matching vertex
    is defined for every gap. -/
theorem firstCandidate_exists {P : Input n} {g : Gap n}
    (hl : (P.pt g.source).1 < (P.pt g.lower).1)
    (hu : (P.pt g.source).1 < (P.pt g.upper).1)
    (hSlope : slope (P.pt g.source) (P.pt g.lower) <
      slope (P.pt g.source) (P.pt g.upper)) : ∃ q, FirstCandidate P g q := by
  classical
  let candidates : Finset (Fin n) := Finset.univ.filter (Candidate P g)
  have hMem (i : Fin n) : i ∈ candidates ↔ Candidate P g i := by simp [candidates]
  have hExists : candidates.Nonempty := by
    rcases le_total (P.pt g.lower).1 (P.pt g.upper).1 with h | h
    · refine ⟨g.lower, (hMem _).mpr ⟨hl, le_rfl, h, ?_, ?_⟩⟩
      · unfold lowAt
        rw [height_right hl.ne']
      · have hlh := (lowAt_lt_highAt hSlope hl).le
        rwa [lowAt, height_right hl.ne'] at hlh
    · refine ⟨g.upper, (hMem _).mpr ⟨hu, h, le_rfl, ?_, ?_⟩⟩
      · have hlh := (lowAt_lt_highAt hSlope hu).le
        rwa [highAt, height_right hu.ne'] at hlh
      · unfold highAt
        rw [height_right hu.ne']
  obtain ⟨q, hq, hMin⟩ := candidates.exists_min_image (fun i => (P.pt i).1) hExists
  exact ⟨q, (hMem q).mp hq, fun r hr => hMin r ((hMem r).mpr hr)⟩

/-- The rightward edges of a straight-line graph have no common point
    with horizontal coordinate strictly internal to both edges. -/
def NoCrossing (P : Input n) (E : Finset (Fin n × Fin n)) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, e ≠ f → ∀ x,
    (P.pt e.1).1 < x → x < (P.pt e.2).1 → (P.pt f.1).1 < x → x < (P.pt f.2).1 →
      height (P.pt e.1) (P.pt e.2) x ≠ height (P.pt f.1) (P.pt f.2) x

/-- Gaps with different source positions that choose the same first vertex
    have disjoint vertical interval interiors there. -/
theorem interval_separated_of_source_lt {P : Input n} {E : Finset (Fin n × Fin n)}
    (hE : NoCrossing P E) {g g' : Gap n} {q : Fin n}
    (h₁ : (g.source, g.lower) ∈ E) (h₂ : (g.source, g.upper) ∈ E)
    (h₃ : (g'.source, g'.lower) ∈ E) (h₄ : (g'.source, g'.upper) ∈ E)
    (hFirst : FirstCandidate P g q) (hNext : Candidate P g' q)
    (hSources : (P.pt g.source).1 < (P.pt g'.source).1) :
    highAt P g (P.pt q).1 ≤ lowAt P g' (P.pt q).1 ∨
      highAt P g' (P.pt q).1 ≤ lowAt P g (P.pt q).1 := by
  obtain ⟨_, hql, hqu, _, _⟩ := hFirst.1
  obtain ⟨hSrc, hql', hqu', _, _⟩ := hNext
  have hNot : ¬ Candidate P g g'.source := fun hc => hSrc.not_ge (hFirst.2 _ hc)
  have hOutside : (P.pt g'.source).2 < lowAt P g (P.pt g'.source).1 ∨
      highAt P g (P.pt g'.source).1 < (P.pt g'.source).2 := by
    by_contra! h
    exact hNot ⟨hSources, hSrc.le.trans hql, hSrc.le.trans hqu, h.1, h.2⟩
  have hNe : g.source ≠ g'.source := fun h => hSources.ne (congrArg (fun i => (P.pt i).1) h)
  rcases hOutside with hBelow | hAbove
  · right
    by_contra! hEnd
    have hStart :
        highAt P g' (P.pt g'.source).1 < lowAt P g (P.pt g'.source).1 := by
      simpa only [highAt, height_left] using hBelow
    obtain ⟨x, hx₁, hx₂, hx⟩ := height_crossing _ _ _ _ hSrc hStart hEnd
    exact hE _ h₄ _ h₁ (fun he => hNe (congrArg Prod.fst he).symm) x
      hx₁ (hx₂.trans_le hqu') (hSources.trans hx₁) (hx₂.trans_le hql) hx
  · left
    by_contra! hEnd
    have hStart :
        highAt P g (P.pt g'.source).1 < lowAt P g' (P.pt g'.source).1 := by
      simpa only [lowAt, height_left] using hAbove
    obtain ⟨x, hx₁, hx₂, hx⟩ := height_crossing _ _ _ _ hSrc hStart hEnd
    exact hE _ h₂ _ h₃ (fun he => hNe (congrArg Prod.fst he)) x
      (hSources.trans hx₁) (hx₂.trans_le hqu) hx₁ (hx₂.trans_le hql') hx

end ConvexLean.Pilot
