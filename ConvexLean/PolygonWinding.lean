import ConvexLean.PolygonRadial

/-! Signed vertical crossings of a directed polygonal boundary. -/

namespace ConvexLean.PolygonVisibility.PolygonWinding

open scoped BigOperators Topology

noncomputable section

variable {n : ℕ} {P : Input n}

private def leftIndicator (a z : Point) : ℤ := if a.1 ≤ z.1 then 1 else 0

def edgeWeight (a b z : Point) : ℤ :=
  if z.2 < height a b z.1 then leftIndicator a z - leftIndicator b z else 0

private theorem height_continuous (a b : Point) : Continuous fun z : Point => height a b z.1 := by
  unfold height
  fun_prop

private theorem mem_segment_of_x_and_height {a b z : Point} (h : b.1 ≠ a.1)
    (hl : min a.1 b.1 ≤ z.1) (hr : z.1 ≤ max a.1 b.1) (hy : z.2 = height a b z.1) :
    z ∈ segment ℝ a b := by
  let α := (z.1-a.1)/(b.1-a.1)
  have hα : 0 ≤ α ∧ α ≤ 1 := by
    rcases lt_or_gt_of_ne h with hab | hab
    · have hD := sub_neg.mpr hab
      rw [min_eq_right hab.le] at hl
      rw [max_eq_left hab.le] at hr
      exact ⟨(div_nonneg_iff).mpr (Or.inr ⟨sub_nonpos.mpr hr,hD.le⟩),
        (div_le_iff_of_neg hD).mpr (by linarith)⟩
    · have hD := sub_pos.mpr hab
      rw [min_eq_left hab.le] at hl
      rw [max_eq_right hab.le] at hr
      exact ⟨div_nonneg (sub_nonneg.mpr hl) hD.le,(div_le_one hD).mpr (by linarith)⟩
  have hLin : α*(b.1-a.1) = z.1-a.1 := div_mul_cancel₀ _ (sub_ne_zero.mpr h)
  have hX : (1-α)*a.1+α*b.1 = z.1 := by linear_combination hLin
  refine ⟨1-α,α,sub_nonneg.mpr hα.2,hα.1,by ring,Prod.ext hX ?_⟩
  change (1-α)*a.2+α*b.2 = z.2
  rw [hy,← hX,height_affine _ _ _ _ _ _ (by ring : 1-α+α=1),height_left,height_right h]

private theorem indicator_near {a z : Point} (h : z.1 ≠ a.1) :
    leftIndicator a =ᶠ[𝓝 z] fun _ => leftIndicator a z := by
  rcases lt_or_gt_of_ne h with hz | hz
  · have hn : ∀ᶠ y in 𝓝 z, y.1 < a.1 :=
      (isOpen_lt continuous_fst continuous_const).mem_nhds hz
    exact hn.mono fun _ hy => by simp [leftIndicator,not_le.mpr hz,not_le.mpr hy]
  · have hn : ∀ᶠ y in 𝓝 z, a.1 < y.1 :=
      (isOpen_lt continuous_const continuous_fst).mem_nhds hz
    exact hn.mono fun _ hy => by simp [leftIndicator,hz.le,hy.le]

private theorem height_test_near {a b z : Point} (h : z.2 ≠ height a b z.1) :
    ∀ᶠ y in 𝓝 z, (y.2 < height a b y.1) = (z.2 < height a b z.1) := by
  rcases lt_or_gt_of_ne h with hz | hz
  · have hn : ∀ᶠ y in 𝓝 z, y.2 < height a b y.1 :=
      (isOpen_lt continuous_snd (height_continuous a b)).mem_nhds hz
    exact hn.mono fun _ hy => by simp [hz,hy]
  · have hn : ∀ᶠ y in 𝓝 z, height a b y.1 < y.2 :=
      (isOpen_lt (height_continuous a b) continuous_snd).mem_nhds hz
    exact hn.mono fun _ hy => by simp [hz.asymm,hy.asymm]

theorem edgeWeight_near_off_edge {a b z : Point} (hAB : b.1 ≠ a.1)
    (ha : z.1 ≠ a.1) (hb : z.1 ≠ b.1) (hOff : z ∉ segment ℝ a b) :
    edgeWeight a b =ᶠ[𝓝 z] fun _ => edgeWeight a b z := by
  by_cases hEqual : leftIndicator a z = leftIndicator b z
  · filter_upwards [indicator_near ha,indicator_near hb] with y hyA hyB
    simp only [edgeWeight,hyA,hyB,hEqual,sub_self,ite_self]
  · have hBounds : min a.1 b.1 ≤ z.1 ∧ z.1 ≤ max a.1 b.1 := by
      by_cases ha' : a.1 ≤ z.1 <;> by_cases hb' : b.1 ≤ z.1
      · exact (hEqual (by simp [leftIndicator,ha',hb'])).elim
      · exact ⟨(min_le_left _ _).trans ha',(lt_of_not_ge hb').le.trans (le_max_right _ _)⟩
      · exact ⟨(min_le_right _ _).trans hb',(lt_of_not_ge ha').le.trans (le_max_left _ _)⟩
      · exact (hEqual (by simp [leftIndicator,ha',hb'])).elim
    have hHeight : z.2 ≠ height a b z.1 := fun he =>
      hOff (mem_segment_of_x_and_height hAB hBounds.1 hBounds.2 he)
    filter_upwards [indicator_near ha,indicator_near hb,height_test_near hHeight] with y hyA hyB hyH
    simp only [edgeWeight,hyA,hyB,hyH]

private theorem paired_edgeWeight_near {a b c z : Point} (hAB : b.1 ≠ a.1)
    (hBC : c.1 ≠ b.1) (hX : z.1 = b.1) (hZ : z ≠ b) :
    (fun y => edgeWeight a b y + edgeWeight b c y) =ᶠ[𝓝 z]
      fun _ => edgeWeight a b z + edgeWeight b c z := by
  have hY : z.2 ≠ b.2 := fun h => hZ (Prod.ext hX h)
  have hABz : height a b z.1 = b.2 := by rw [hX,height_right hAB]
  have hBCz : height b c z.1 = b.2 := by rw [hX,height_left]
  have ha : z.1 ≠ a.1 := by rwa [hX]
  have hc : z.1 ≠ c.1 := by rw [hX]; exact Ne.symm hBC
  have hBefore := height_test_near (a := a) (b := b) (z := z) (by rwa [hABz])
  have hAfter := height_test_near (a := b) (b := c) (z := z) (by rwa [hBCz])
  filter_upwards [indicator_near ha,indicator_near hc,hBefore,hAfter] with y hyA hyC hyI hyO
  simp only [edgeWeight,hyI,hyO,hABz,hBCz,hyA,hyC]
  split <;> ring

/-- A directed polygonal trace has one incoming and one outgoing edge at each used vertex. -/
structure Trace (n : ℕ) where
  edges : Finset (Fin n × Fin n)
  distinct : ∀ e ∈ edges, e.1 ≠ e.2
  incident : ∀ p, (∃ e ∈ edges, e.1 = p ∨ e.2 = p) → ∃ a b,
    (a,p) ∈ edges ∧ (p,b) ∈ edges ∧
      ∀ e ∈ edges, e.1 = p ∨ e.2 = p → e = (a,p) ∨ e = (p,b)

def Trace.support (K : Trace n) (P : Input n) : Set Point :=
  {z | ∃ e ∈ K.edges, z ∈ segment ℝ (P.pt e.1) (P.pt e.2)}

theorem Trace.support_closed (K : Trace n) (P : Input n) : IsClosed (K.support P) := by
  let edges := {e : Fin n × Fin n // e ∈ K.edges}
  have he : K.support P = ⋃ e : edges, segment ℝ (P.pt e.val.1) (P.pt e.val.2) := by
    ext x
    constructor
    · rintro ⟨e,he,hx⟩
      exact Set.mem_iUnion.mpr ⟨⟨e,he⟩,hx⟩
    · intro hx
      obtain ⟨e,he⟩ := Set.mem_iUnion.mp hx
      exact ⟨e.val,e.property,he⟩
  rw [he]
  exact isClosed_iUnion_of_finite fun _ => closed_edge_segment _ _

def Trace.winding (K : Trace n) (P : Input n) (z : Point) : ℤ :=
  ∑ e ∈ K.edges, edgeWeight (P.pt e.1) (P.pt e.2) z

private theorem winding_sum_near (P : Input n) (edges : Finset (Fin n × Fin n)) (z : Point)
    (stable : ∀ e ∈ edges, edgeWeight (P.pt e.1) (P.pt e.2) =ᶠ[𝓝 z]
      fun _ => edgeWeight (P.pt e.1) (P.pt e.2) z) :
    (fun y => ∑ e ∈ edges, edgeWeight (P.pt e.1) (P.pt e.2) y) =ᶠ[𝓝 z]
      fun _ => ∑ e ∈ edges, edgeWeight (P.pt e.1) (P.pt e.2) z := by
  filter_upwards [(Filter.eventually_all_finset edges).mpr stable] with y hy
  exact Finset.sum_congr rfl hy

theorem Trace.winding_near_off_support (K : Trace n) (hX : Function.Injective fun p => (P.pt p).1)
    {z : Point} (hz : z ∉ K.support P) : K.winding P =ᶠ[𝓝 z] fun _ => K.winding P z := by
  have edgeStable (e : Fin n × Fin n) (he : e ∈ K.edges) (ha : z.1 ≠ (P.pt e.1).1)
      (hb : z.1 ≠ (P.pt e.2).1) : edgeWeight (P.pt e.1) (P.pt e.2) =ᶠ[𝓝 z]
        fun _ => edgeWeight (P.pt e.1) (P.pt e.2) z :=
    edgeWeight_near_off_edge (fun h => (K.distinct e he) (hX h.symm)) ha hb (fun h => hz ⟨e,he,h⟩)
  by_cases hAligned : ∃ p : Fin n, z.1 = (P.pt p).1
  · obtain ⟨p,hp⟩ := hAligned
    have hDifferent (u : Fin n) (hu : u ≠ p) : z.1 ≠ (P.pt u).1 :=
      fun he => hu (hX (he.symm.trans hp))
    by_cases hIncident : ∃ e ∈ K.edges, e.1 = p ∨ e.2 = p
    · obtain ⟨a,b,hA,hB,hOnly⟩ := K.incident p hIncident
      let first : Fin n × Fin n := (a,p)
      let last : Fin n × Fin n := (p,b)
      have hFresh : last ≠ first := fun he => K.distinct first hA (Prod.mk.inj he).1.symm
      let rest := (K.edges.erase first).erase last
      have hLast : last ∈ K.edges.erase first := Finset.mem_erase.mpr ⟨hFresh,hB⟩
      have hSum (x : Point) : K.winding P x = (∑ e ∈ rest, edgeWeight (P.pt e.1) (P.pt e.2) x) +
          (edgeWeight (P.pt a) (P.pt p) x + edgeWeight (P.pt p) (P.pt b) x) := by
        let weight (e : Fin n × Fin n) := edgeWeight (P.pt e.1) (P.pt e.2) x
        change (∑ e ∈ K.edges, weight e) = (∑ e ∈ rest, weight e) + (weight first + weight last)
        rw [← Finset.sum_erase_add _ weight hA, ← Finset.sum_erase_add _ weight hLast]
        change (∑ e ∈ rest, weight e) + weight last + weight first =
          (∑ e ∈ rest, weight e) + (weight first + weight last)
        ring
      have hRest := winding_sum_near P rest z (fun e he => by
        obtain ⟨hneB,hMem⟩ := Finset.mem_erase.mp he
        obtain ⟨hneA,hMem⟩ := Finset.mem_erase.mp hMem
        have hOff : ¬ (e.1 = p ∨ e.2 = p) := fun h =>
          (hOnly e hMem h).elim hneA hneB
        exact edgeStable e hMem (hDifferent e.1 fun h => hOff (Or.inl h))
          (hDifferent e.2 fun h => hOff (Or.inr h)))
      have hPair := paired_edgeWeight_near (a := P.pt a) (b := P.pt p) (c := P.pt b)
        (fun he => K.distinct first hA (hX he.symm))
        (fun he => K.distinct last hB (hX he.symm)) hp
        (fun he => hz ⟨first,hA,he ▸ right_mem_segment ℝ (P.pt a) (P.pt p)⟩)
      filter_upwards [hRest,hPair] with y hyRest hyPair
      rw [hSum,hSum,hyRest,hyPair]
    · exact winding_sum_near P K.edges z fun e he => edgeStable e he
        (hDifferent e.1 fun h => hIncident ⟨e,he,Or.inl h⟩)
        (hDifferent e.2 fun h => hIncident ⟨e,he,Or.inr h⟩)
  · exact winding_sum_near P K.edges z fun e he => edgeStable e he
      (fun h => hAligned ⟨e.1,h⟩) (fun h => hAligned ⟨e.2,h⟩)

theorem Trace.winding_constant_on (K : Trace n) (hX : Function.Injective fun p => (P.pt p).1)
    {U : Set Point} (hU : IsPreconnected U) (hOff : U ⊆ (K.support P)ᶜ)
    {x y : Point} (hx : x ∈ U) (hy : y ∈ U) : K.winding P x = K.winding P y := by
  let A := {z | ∀ᶠ v in 𝓝 z, K.winding P v = K.winding P x}
  let B := {z | ∀ᶠ v in 𝓝 z, K.winding P v ≠ K.winding P x}
  have hA : IsOpen A := isOpen_iff_mem_nhds.mpr fun z hz =>
    (show ∀ᶠ v in 𝓝 z, K.winding P v = K.winding P x from hz).eventually_nhds
  have hB : IsOpen B := isOpen_iff_mem_nhds.mpr fun z hz =>
    (show ∀ᶠ v in 𝓝 z, K.winding P v ≠ K.winding P x from hz).eventually_nhds
  have hDisj : Disjoint A B := Set.disjoint_left.mpr fun z hEq hNe =>
    (show ∀ᶠ v in 𝓝 z, K.winding P v ≠ K.winding P x from hNe).self_of_nhds
      ((show ∀ᶠ v in 𝓝 z, K.winding P v = K.winding P x from hEq).self_of_nhds)
  have hCover : U ⊆ A ∪ B := by
    intro z hz
    have hW := K.winding_near_off_support hX (hOff hz)
    by_cases he : K.winding P z = K.winding P x
    · exact Or.inl (hW.mono fun _ hv => hv.trans he)
    · exact Or.inr (hW.mono fun _ hv => fun hn => he (hv.symm.trans hn))
  rcases hU.subset_or_subset hA hB hDisj hCover with he | he
  · exact ((show ∀ᶠ v in 𝓝 y, K.winding P v = K.winding P x from he hy).self_of_nhds).symm
  · exact ((show ∀ᶠ v in 𝓝 x, K.winding P v ≠ K.winding P x from he hx).self_of_nhds rfl).elim

theorem Trace.winding_zero_far_left (K : Trace n) {z : Point} (hz : ∀ u, z.1 < (P.pt u).1) :
    K.winding P z = 0 := by
  unfold Trace.winding
  apply Finset.sum_eq_zero
  intro e _
  simp [edgeWeight,leftIndicator,not_le.mpr (hz e.1),not_le.mpr (hz e.2)]

theorem Trace.winding_zero_exterior {R : Set Point} (K : Trace n)
    (hX : Function.Injective fun p => (P.pt p).1) (hIn : K.support P ⊆ R)
    (hExterior : IsPreconnected Rᶜ) (hFar : ∃ z ∉ R, ∀ u, z.1 < (P.pt u).1)
    {x : Point} (hx : x ∉ R) : K.winding P x = 0 := by
  obtain ⟨z,hz,hLeft⟩ := hFar
  have hOff : Rᶜ ⊆ (K.support P)ᶜ := fun _ hy hSupport => hy (hIn hSupport)
  exact (K.winding_constant_on hX hExterior hOff hx hz).trans (K.winding_zero_far_left hLeft)

/-- Passing vertically across a single directed side changes the winding count. -/
theorem Trace.winding_jump (K : Trace n) (hX : Function.Injective fun p => (P.pt p).1)
    {e : Fin n × Fin n} (he : e ∈ K.edges) {z : Point}
    (hlo : min (P.pt e.1).1 (P.pt e.2).1 < z.1) (hhi : z.1 < max (P.pt e.1).1 (P.pt e.2).1)
    (hOn : z.2 = height (P.pt e.1) (P.pt e.2) z.1) (hVertex : ∀ u, z.1 ≠ (P.pt u).1)
    (hOnly : ∀ f ∈ K.edges, f ≠ e → z ∉ segment ℝ (P.pt f.1) (P.pt f.2)) :
    ∃ ε > 0, ∀ p ∈ Metric.ball z ε, ∀ q ∈ Metric.ball z ε, p.1 = z.1 → q.1 = z.1 → p.2 < z.2 → z.2 < q.2 →
      K.winding P p ≠ K.winding P q := by
  let rest := K.edges.erase e
  have hRest := winding_sum_near P rest z (fun f hf => by
    obtain ⟨hne,hMem⟩ := Finset.mem_erase.mp hf
    exact edgeWeight_near_off_edge (fun h => K.distinct f hMem (hX h.symm))
      (hVertex f.1) (hVertex f.2) (hOnly f hMem hne))
  obtain ⟨ε,hε,hNear⟩ := Metric.mem_nhds_iff.mp hRest
  refine ⟨ε,hε,?_⟩
  intro p hp q hq hpX hqX hpY hqY
  have hRestP : (∑ f ∈ rest, edgeWeight (P.pt f.1) (P.pt f.2) p) =
      ∑ f ∈ rest, edgeWeight (P.pt f.1) (P.pt f.2) z := hNear hp
  have hRestQ : (∑ f ∈ rest, edgeWeight (P.pt f.1) (P.pt f.2) q) =
      ∑ f ∈ rest, edgeWeight (P.pt f.1) (P.pt f.2) z := hNear hq
  let a := P.pt e.1
  let b := P.pt e.2
  have hBelow : p.2 < height a b p.1 := by rwa [hpX,← hOn]
  have hAbove : ¬ q.2 < height a b q.1 := by rw [hqX,← hOn]; exact hqY.asymm
  have hNonzero : leftIndicator a p - leftIndicator b p ≠ 0 := by
    rcases lt_or_gt_of_ne (show a.1 ≠ b.1 from fun h => K.distinct e he (hX h)) with h | h
    · have hL : a.1 ≤ p.1 := by rw [hpX]; exact (min_eq_left h.le ▸ hlo).le
      have hR : ¬ b.1 ≤ p.1 := by rw [hpX]; exact not_le.mpr (max_eq_right h.le ▸ hhi)
      simp [leftIndicator,hL,hR]
    · have hL : b.1 ≤ p.1 := by rw [hpX]; exact (min_eq_right h.le ▸ hlo).le
      have hR : ¬ a.1 ≤ p.1 := by rw [hpX]; exact not_le.mpr (max_eq_left h.le ▸ hhi)
      simp [leftIndicator,hL,hR]
  have splitSum (y : Point) : K.winding P y =
      (∑ f ∈ rest, edgeWeight (P.pt f.1) (P.pt f.2) y) + edgeWeight a b y :=
    (Finset.sum_erase_add _ _ he).symm
  rw [splitSum,splitSum,hRestP,hRestQ]
  intro heq
  simp only [edgeWeight,ite_eq_left hBelow,ite_eq_right hAbove,add_zero] at heq
  exact hNonzero (by omega)

end
end ConvexLean.PolygonVisibility.PolygonWinding
