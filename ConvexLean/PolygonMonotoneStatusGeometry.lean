import ConvexLean.PolygonMonotoneEvents
import ConvexLean.AreaSeamGap

/-! Active lower polygon edges have a strict order that persists across a sweep slab. -/

namespace ConvexLean.PolygonVisibility

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {S : PolygonSides P R}

def lowerHeight (P : Input n) (next : Fin n → Fin n) (e : Fin n) (x : ℝ) : ℝ :=
  height (P.pt e) (P.pt (next e)) x

private theorem lowerHeight_continuous (P : Input n) (next : Fin n → Fin n) (e : Fin n) :
    Continuous (lowerHeight P next e) := by
  unfold lowerHeight height
  fun_prop

private theorem lowerHeight_ne (B : S.CyclicBoundary) (hGP : Projection.GeneralPosition P)
    {e f : Fin n} (hNe : e ≠ f) {x : ℝ}
    (he : (P.pt e).1 ≤ x ∧ x ≤ (P.pt (B.next e)).1)
    (hf : (P.pt f).1 ≤ x ∧ x ≤ (P.pt (B.next f)).1)
    (hNonemptyE : (P.pt e).1 < (P.pt (B.next e)).1)
    (hNonemptyF : (P.pt f).1 < (P.pt (B.next f)).1)
    (hSide : ((P.pt e).1 < x ∧ (P.pt f).1 < x) ∨ (x < (P.pt (B.next e)).1 ∧ x < (P.pt (B.next f)).1)) :
    lowerHeight P B.next e x ≠ lowerHeight P B.next f x := by
  intro hEq
  let z := (x, lowerHeight P B.next e x)
  have hE : z ∈ segment ℝ (P.pt e) (P.pt (B.next e)) :=
    vertical_section_mem (convex_segment _ _) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      hNonemptyE he.1 he.2
  have hF : z ∈ segment ℝ (P.pt f) (P.pt (B.next f)) := by
    change (x, lowerHeight P B.next e x) ∈ _
    rw [hEq]
    exact vertical_section_mem (convex_segment _ _) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      hNonemptyF hf.1 hf.2
  have hNonvertex (w : Fin n) (hz : z = P.pt w) : False := by
    have hWE := vertex_or_endpoint hGP (S.distinctEndpoints _ (B.outgoing e)) (segment_collinear (hz ▸ hE))
    have hWF := vertex_or_endpoint hGP (S.distinctEndpoints _ (B.outgoing f)) (segment_collinear (hz ▸ hF))
    have hX : x = (P.pt w).1 := congrArg Prod.fst hz
    rcases hSide with ⟨hELeft,hFLeft⟩ | ⟨hERight,hFRight⟩
    · have hA : w = B.next e := hWE.resolve_left fun h => hELeft.ne ((congrArg (fun i => (P.pt i).1) h).symm.trans hX.symm)
      have hB : w = B.next f := hWF.resolve_left fun h => hFLeft.ne ((congrArg (fun i => (P.pt i).1) h).symm.trans hX.symm)
      exact hNe (B.next.injective (hA.symm.trans hB))
    · have hA : w = e := hWE.resolve_right fun h => hERight.ne (hX.trans (congrArg (fun i => (P.pt i).1) h))
      have hB : w = f := hWF.resolve_right fun h => hFRight.ne (hX.trans (congrArg (fun i => (P.pt i).1) h))
      exact hNe (hA.symm.trans hB)
  exact hNe (congrArg Prod.fst (S.uniqueSide _ (B.outgoing e) _ (B.outgoing f) z hNonvertex hE hF))

theorem lowerHeight_ne_before (B : S.CyclicBoundary) (hGP : Projection.GeneralPosition P)
    {e f : Fin n} (hNe : e ≠ f) {x : ℝ} (he : lowerActiveBefore P B.next x e) (hf : lowerActiveBefore P B.next x f) :
    lowerHeight P B.next e x ≠ lowerHeight P B.next f x :=
  lowerHeight_ne B hGP hNe ⟨he.1.le, he.2⟩ ⟨hf.1.le, hf.2⟩ (he.1.trans_le he.2) (hf.1.trans_le hf.2) (Or.inl ⟨he.1, hf.1⟩)

theorem lowerHeight_ne_after (B : S.CyclicBoundary) (hGP : Projection.GeneralPosition P)
    {e f : Fin n} (hNe : e ≠ f) {x : ℝ} (he : lowerActiveAfter P B.next x e) (hf : lowerActiveAfter P B.next x f) :
    lowerHeight P B.next e x ≠ lowerHeight P B.next f x :=
  lowerHeight_ne B hGP hNe ⟨he.1, he.2.le⟩ ⟨hf.1, hf.2.le⟩ (he.1.trans_lt he.2) (hf.1.trans_lt hf.2) (Or.inr ⟨he.2, hf.2⟩)

theorem lowerHeight_order_through_slab (B : S.CyclicBoundary) (hGP : Projection.GeneralPosition P)
    {e f : Fin n} (hNe : e ≠ f) {a b : ℝ} (hAB : a < b)
    (heA : lowerActiveAfter P B.next a e) (hfA : lowerActiveAfter P B.next a f)
    (heB : lowerActiveBefore P B.next b e) (hfB : lowerActiveBefore P B.next b f)
    (hOrder : lowerHeight P B.next e a < lowerHeight P B.next f a) :
    lowerHeight P B.next e b < lowerHeight P B.next f b := by
  by_contra! hReverse
  let d (x : ℝ) := lowerHeight P B.next e x - lowerHeight P B.next f x
  have hCont : Continuous d := (lowerHeight_continuous P B.next e).sub (lowerHeight_continuous P B.next f)
  have hZeros : 0 ∈ Set.Icc (d a) (d b) := ⟨sub_nonpos.mpr hOrder.le, sub_nonneg.mpr hReverse⟩
  obtain ⟨x, hx, hZero⟩ := intermediate_value_Icc hAB.le hCont.continuousOn hZeros
  have hEqual : lowerHeight P B.next e x = lowerHeight P B.next f x := sub_eq_zero.mp hZero
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · exact hOrder.ne hEqual
  · have he : lowerActiveBefore P B.next x e := ⟨heA.1.trans_lt hax, hx.2.trans heB.2⟩
    have hf : lowerActiveBefore P B.next x f := ⟨hfA.1.trans_lt hax, hx.2.trans hfB.2⟩
    exact lowerHeight_ne_before B hGP hNe he hf hEqual

end
end ConvexLean.PolygonVisibility
