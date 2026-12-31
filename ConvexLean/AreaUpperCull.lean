import ConvexLean.AreaStrictUpperVertices
import ConvexLean.AreaBridgeActiveSet

/-! Removing sites that are never strict optimizers preserves the
envelope and the strict witnesses of the sites that remain. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open AreaBuckets (StrictSupport)

def upperStrictSites (S : Set Lift) : Set Lift := {u ∈ S | ∃ q, StrictSupport S u q}

def UpperEnvelopeCovered (S T : Set Lift) : Prop :=
  ∀ q : Point, ∃ u ∈ T, ∀ w ∈ S, value q w ≤ value q u

theorem upperStrictSites_covers {S : Set Lift} (hFinite : S.Finite) (hNonempty : S.Nonempty)
    (hSlope : Set.InjOn Prod.fst S) : UpperEnvelopeCovered S (upperStrictSites S) := by
  classical
  let sites := hFinite.toFinset
  have hSites : (sites : Set Lift) = S := hFinite.coe_toFinset
  obtain ⟨w, hw⟩ := hNonempty
  have hSitesNe : sites.Nonempty := ⟨w, hFinite.mem_toFinset.mpr hw⟩
  have hCover := retained_cells_cover_closed_region (R := Set.univ) isClosed_univ (by simp) sites hSitesNe
    (hSites.symm ▸ hSlope)
  intro q
  have hq : q ∈ (Set.univ : Set Point) := trivial
  rw [hCover] at hq
  obtain ⟨u, hu, hU⟩ := Set.mem_iUnion₂.mp hq
  obtain ⟨hu, huInterior⟩ := Finset.mem_filter.mp hu
  have hu' : u ∈ S := hFinite.mem_toFinset.mp hu
  obtain ⟨strict, hStrict⟩ := huInterior
  rw [hSites] at hStrict hU
  refine ⟨u, ⟨hu', strict, ?_⟩, hU.2⟩
  intro v hv hNe
  exact value_strict_inside_cell (fun he => hNe (hSlope hu' hv he).symm) hv hStrict

theorem UpperEnvelopeCovered.optimum {S T : Set Lift} (hCover : UpperEnvelopeCovered S T)
    {u : Lift} {q : Point} (hOpt : ∀ w ∈ T, value q w ≤ value q u) : ∀ w ∈ S, value q w ≤ value q u := by
  intro w hw
  obtain ⟨v, hv, hAt⟩ := hCover q
  exact (hAt w hw).trans (hOpt v hv)

theorem finiteStrict_margin {T : Set Lift} (hFinite : T.Finite) (f : Lift → ℝ → ℝ)
    (hContinuous : ∀ w, Continuous (f w)) (owner : Lift) (base : ℝ)
    (hBase : ∀ w ∈ T, f w base < f owner base) :
    ∃ δ > 0, ∀ t, |t - base| < δ → ∀ w ∈ T, f w t < f owner t := by
  let good := ⋂ w ∈ T, {t : ℝ | f w t < f owner t}
  have hOpen : IsOpen good := hFinite.isOpen_biInter fun w _ => isOpen_lt (hContinuous w) (hContinuous owner)
  have hIn : base ∈ good := by simpa [good] using hBase
  obtain ⟨δ, hδ, hBall⟩ := Metric.isOpen_iff.mp hOpen base hIn
  refine ⟨δ, hδ, fun t ht w hw => ?_⟩
  have ht' : t ∈ Metric.ball base δ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
  have hGood := hBall ht'
  simp only [good, Set.mem_iInter, Set.mem_ofPred_eq] at hGood
  exact hGood w hw

theorem UpperEnvelopeCovered.strictSupport {S T : Set Lift} (hCover : UpperEnvelopeCovered S T)
    (hT : T.Finite) (hX : Set.InjOn (fun w : Lift => w.1.1) S) {u : Lift} (hu : u ∈ S)
    {q : Point} (hStrict : StrictSupport T u q) : StrictSupport S u q := by
  let f (w : Lift) (t : ℝ) := value (q.1 + t, q.2) w
  have hCont (w : Lift) : Continuous (f w) := by unfold f value; fun_prop
  have hBase (w : Lift) (hw : w ∈ T \ {u}) : f w 0 < f u 0 := by
    simpa [f] using hStrict w hw.1 hw.2
  obtain ⟨δ, hδ, hNear⟩ := finiteStrict_margin (hT.subset Set.sdiff_subset) f hCont u 0 hBase
  have hMax (t : ℝ) (ht : |t| < δ) : ∀ w ∈ S, f w t ≤ f u t := by
    apply hCover.optimum
    intro w hw
    rcases eq_or_ne w u with rfl | hne
    · exact le_rfl
    · have htd : |t - 0| < δ := by simpa using ht
      exact (hNear t htd w ⟨hw, hne⟩).le
  intro w hw hne
  have hAt : value q w ≤ value q u := by simpa [f] using hMax 0 (by simpa using hδ) w hw
  apply hAt.lt_of_ne
  intro he
  have hDiff : w.1.1 ≠ u.1.1 := fun h => hne (hX hw hu h)
  let t := δ / 2
  have ht : 0 < t := half_pos hδ
  have htδ : t < δ := half_lt_self hδ
  rcases lt_or_gt_of_ne hDiff with hLow | hHigh
  · have hBound := hMax (-t) (by rwa [abs_neg, abs_of_pos ht]) w hw
    have hPos := mul_pos ht (sub_pos.mpr hLow)
    simp only [f, value] at hBound he
    nlinarith only [hBound, he, hPos]
  · have hBound := hMax t (by rwa [abs_of_pos ht]) w hw
    have hPos := mul_pos ht (sub_pos.mpr hHigh)
    simp only [f, value] at hBound he
    nlinarith only [hBound, he, hPos]

theorem upperHullEdge_of_envelopeCovered {S T : Set Lift} (hCover : UpperEnvelopeCovered S T)
    (hT : T.Finite) (hSub : T ⊆ S) {u v : Lift} (hu : u ∈ T) (hv : v ∈ T)
    (hX : u.1.1 ≠ v.1.1) (hTurn : ∀ w ∈ S, w ≠ u → w ≠ v → orient u.1 v.1 w.1 ≠ 0) :
    UpperHullEdge S u v ↔ UpperHullEdge T u v := by
  constructor
  · rintro ⟨q, h⟩
    exact ⟨q, fun w hw => h w (hSub hw)⟩
  · rintro ⟨q, hQ⟩
    let line := bridgeLine u v
    let f (w : Lift) (y : ℝ) := value (line.eval y, y) w
    have hTie := (hQ v hv).2.mpr (Or.inr rfl)
    have hQEq : (line.eval q.2, q.2) = q := Prod.ext (bridgeLine_unique u v hX hTie.symm).symm rfl
    have hCont (w : Lift) : Continuous (f w) := by unfold f value AffineLine.eval; fun_prop
    have hBase (w : Lift) (hw : w ∈ T \ ({u, v} : Set Lift)) : f w q.2 < f u q.2 := by
      change value (line.eval q.2, q.2) w < value (line.eval q.2, q.2) u
      rw [hQEq]
      exact (hQ w hw.1).1.lt_of_ne (fun h => hw.2 ((hQ w hw.1).2.mp h))
    obtain ⟨δ, hδ, hNear⟩ := finiteStrict_margin (hT.subset Set.sdiff_subset) f hCont u q.2 hBase
    have hAt (y : ℝ) (hy : |y - q.2| < δ) : BridgeActive S u v y := by
      apply hCover.optimum
      intro w hw
      rcases eq_or_ne w u with rfl | hU
      · exact le_rfl
      rcases eq_or_ne w v with he | hV
      · rw [he]
        exact (bridgeLine_tie u v hX y).ge
      · exact (hNear y hy w ⟨hw, fun h => h.elim hU hV⟩).le
    let t := δ / 2
    have ht : 0 < t := half_pos hδ
    have htδ : t < δ := half_lt_self hδ
    have hBefore : |q.2 - t - q.2| < δ := by rw [show q.2 - t - q.2 = -t by ring, abs_neg, abs_of_pos ht]; exact htδ
    have hAfter : |q.2 + t - q.2| < δ := by rw [show q.2 + t - q.2 = t by ring, abs_of_pos ht]; exact htδ
    refine ⟨q, fun w hw => ?_⟩
    have h := bridgeActive_strict_at_interior hX (hAt _ hBefore) (hAt _ hAfter)
      (y := q.2) ⟨by linarith only [ht], by linarith only [ht]⟩ hTurn w hw
    change value (line.eval q.2, q.2) w ≤ value (line.eval q.2, q.2) u ∧
      (value (line.eval q.2, q.2) w = value (line.eval q.2, q.2) u ↔ w = u ∨ w = v) at h
    rwa [hQEq] at h

private theorem upperHullEdge_strictFirst {S : Set Lift} (hFinite : S.Finite) {u v : Lift}
    (hv : v ∈ S) (hX : u.1.1 ≠ v.1.1) (hEdge : UpperHullEdge S u v) : ∃ q, StrictSupport S u q := by
  obtain ⟨q, hQ⟩ := hEdge
  have hTie := (hQ v hv).2.mpr (Or.inr rfl)
  let f (w : Lift) (t : ℝ) := value (q.1 + t, q.2) w
  have hCont (w : Lift) : Continuous (f w) := by unfold f value; fun_prop
  let remaining := S \ ({u, v} : Set Lift)
  have hBase (w : Lift) (hw : w ∈ remaining) : f w 0 < f u 0 := by
    have hLt := (hQ w hw.1).1.lt_of_ne (fun h => hw.2 ((hQ w hw.1).2.mp h))
    simpa [f] using hLt
  obtain ⟨δ, hδ, hNear⟩ := finiteStrict_margin (hFinite.subset Set.sdiff_subset) f hCont u 0 hBase
  let step := δ / 2
  have hStep : 0 < step := half_pos hδ
  have hSmall : step < δ := half_lt_self hδ
  have hAfter (t : ℝ) (ht : |t| < δ) (hOther : f v t < f u t) : StrictSupport S u (q.1 + t, q.2) := by
    intro w hw hNe
    rcases eq_or_ne w v with he | he
    · rw [he]
      exact hOther
    · apply hNear t (by simpa using ht) w
      exact ⟨hw, fun h => h.elim hNe he⟩
  rcases lt_or_gt_of_ne hX with hLo | hHi
  · refine ⟨(q.1 - step, q.2), ?_⟩
    have hProd := mul_pos hStep (sub_pos.mpr hLo)
    have hOther : f v (-step) < f u (-step) := by
      simp only [f, value] at hTie ⊢
      nlinarith only [hTie, hProd]
    simpa [sub_eq_add_neg] using hAfter (-step) (by rwa [abs_neg, abs_of_pos hStep]) hOther
  · refine ⟨(q.1 + step, q.2), hAfter step (by rwa [abs_of_pos hStep]) ?_⟩
    have hProd := mul_pos hStep (sub_pos.mpr hHi)
    simp only [f, value] at hTie ⊢
    nlinarith only [hTie, hProd]

theorem upperHullEdge_retained {S : Set Lift} (hFinite : S.Finite) {u v : Lift}
    (hu : u ∈ S) (hv : v ∈ S) (hX : u.1.1 ≠ v.1.1) (hEdge : UpperHullEdge S u v) :
    u ∈ upperStrictSites S ∧ v ∈ upperStrictSites S := by
  refine ⟨⟨hu, upperHullEdge_strictFirst hFinite hv hX hEdge⟩, hv, ?_⟩
  apply upperHullEdge_strictFirst hFinite hu hX.symm
  obtain ⟨q, hQ⟩ := hEdge
  have hTie := (hQ v hv).2.mpr (Or.inr rfl)
  refine ⟨q, fun w hw => ?_⟩
  rw [hTie]
  exact ⟨(hQ w hw).1, (hQ w hw).2.trans (or_comm ..)⟩

end ConvexLean.AreaEnvelope
