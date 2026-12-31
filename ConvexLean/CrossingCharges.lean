import ConvexLean.ChainSupport

/-! A fixed ordered pair of chain occurrences and a fixed support contact
can be charged at most once. -/

namespace ConvexLean.CrossingBound

open ChainReplacement (Increasing)
open Directions (edgeSlope)

variable {n : ℕ} {P : Input n}

structure Charge (P : Input n) (A B : Finset (Fin n)) (e f : Edge n) (p q : Fin n) : Prop where
  p_left : p ∈ A
  p_not_right : p ∉ B
  q_right : q ∈ B
  q_not_left : q ∉ A
  support : SupportsBelow P (A ∪ B) p q
  angle_lo : edgeSlope P f < slope (P.pt p) (P.pt q)
  angle_hi : slope (P.pt p) (P.pt q) < edgeSlope P e
  meet : ∃ x : ℝ, (P.pt p).1 < x ∧ x < (P.pt q).1 ∧
    (P.pt e.1).1 < x ∧ x < (P.pt e.2).1 ∧ (P.pt f.1).1 < x ∧ x < (P.pt f.2).1 ∧
    height (P.pt e.1) (P.pt e.2) x = height (P.pt f.1) (P.pt f.2) x

theorem exists_charge {pA qA pB qB : Fin n} {as bs : List (Edge n)}
    (hA : Increasing P pA qA as) (hB : Increasing P pB qB bs) {e f : Edge n}
    (he : e ∈ as) (hf : f ∈ bs) (hCross : Crosses P e f) (hAngle : edgeSlope P f < edgeSlope P e) :
    ∃ p q, Charge P (chainVertices pA as) (chainVertices pB bs) e f p q := by
  obtain ⟨x, p, q, hpx, hxq, hae, hbe, haf, hbf, hMeet, hpA, hNoB, hqB, hNoA, hSup, hLo, hHi⟩ :=
    common_support_of_crossing hA hB he hf hCross hAngle
  exact ⟨p, q, hpA, hNoB, hqB, hNoA, hSup, hLo, hHi, x, hpx, hxq, hae, hbe, haf, hbf, hMeet⟩

private theorem edge_extension_le {s t : Fin n} {es : List (Edge n)} (h : Increasing P s t es)
    {e f : Edge n} (he : e ∈ es) (hf : f ∈ es) {x : ℝ}
    (hax : (P.pt f.1).1 < x) (hxb : x < (P.pt f.2).1) :
    height (P.pt e.1) (P.pt e.2) x ≤ height (P.pt f.1) (P.pt f.2) x := by
  have hSup := chain_edge_supports h he
  have hEnds := chain_edge_vertices h hf
  have hLeft := (hSup f.1 hEnds.1).trans_eq (height_left (P.pt f.1) (P.pt f.2)).symm
  have hRight := (hSup f.2 hEnds.2).trans_eq (height_right (hax.trans hxb).ne').symm
  exact height_le_between _ _ _ _ (hax.trans hxb) hax.le hxb.le hLeft hRight

private theorem edge_left_le {s t : Fin n} {es : List (Edge n)} (h : Increasing P s t es)
    {e f : Edge n} (he : e ∈ es) (hf : f ∈ es) {x : ℝ}
    (hax : (P.pt e.1).1 < x) (hxb : x < (P.pt e.2).1) (ha : (P.pt f.1).1 < x) :
    (P.pt f.1).1 ≤ (P.pt e.1).1 := by
  by_contra! hn
  exact chain_edge_no_vertex_inside h he hn (ha.trans hxb) f.1 (chain_edge_vertices h hf).1 rfl

private theorem edge_right_le {s t : Fin n} {es : List (Edge n)} (h : Increasing P s t es)
    {e f : Edge n} (he : e ∈ es) (hf : f ∈ es) {x : ℝ}
    (hax : (P.pt e.1).1 < x) (hxb : x < (P.pt e.2).1) (hb : x < (P.pt f.2).1) :
    (P.pt e.2).1 ≤ (P.pt f.2).1 := by
  by_contra! hn
  exact chain_edge_no_vertex_inside h he (hax.trans hb) hn f.2 (chain_edge_vertices h hf).2 rfl

theorem edge_unique_at {s t : Fin n} {es : List (Edge n)} (h : Increasing P s t es)
    (hx : Function.Injective fun i => (P.pt i).1) {e f : Edge n} (he : e ∈ es) (hf : f ∈ es) {x : ℝ}
    (heL : (P.pt e.1).1 < x) (heR : x < (P.pt e.2).1) (hfL : (P.pt f.1).1 < x) (hfR : x < (P.pt f.2).1) :
    e = f := by
  exact Prod.ext (hx (le_antisymm (edge_left_le h hf he hfL hfR heL) (edge_left_le h he hf heL heR hfL)))
    (hx (le_antisymm (edge_right_le h he hf heL heR hfR) (edge_right_le h hf he hfL hfR heR)))

theorem Charge.right_unique (hGP : Projection.GeneralPosition P) {A B : Finset (Fin n)}
    {e f e' f' : Edge n} {p q q' : Fin n} (h : Charge P A B e f p q) (h' : Charge P A B e' f' p q') : q = q' := by
  obtain ⟨x, hpx, hxq, _⟩ := h.meet
  obtain ⟨x', hpx', hxq', _⟩ := h'.meet
  have hSlope := lower_support_min_slope hGP (hpx.trans hxq) h.support q' (Finset.mem_union_right _ h'.q_right)
    (hpx'.trans hxq')
  have hSlope' := lower_support_min_slope hGP (hpx'.trans hxq') h'.support q (Finset.mem_union_right _ h.q_right)
    (hpx.trans hxq)
  exact ((hSlope.2).mp (le_antisymm hSlope.1 hSlope'.1)).symm

private theorem crossings_not_ordered {pA qA pB qB : Fin n} {as bs : List (Edge n)}
    (hA : Increasing P pA qA as) (hB : Increasing P pB qB bs)
    {e f e' f' : Edge n} (he : e ∈ as) (hf : f ∈ bs) (he' : e' ∈ as) (hf' : f' ∈ bs) {x y t : ℝ}
    (hfL : (P.pt f.1).1 < x) (hfR : x < (P.pt f.2).1)
    (heL' : (P.pt e'.1).1 < y) (heR' : y < (P.pt e'.2).1)
    (hMeet : height (P.pt e.1) (P.pt e.2) x = height (P.pt f.1) (P.pt f.2) x)
    (hMeet' : height (P.pt e'.1) (P.pt e'.2) y = height (P.pt f'.1) (P.pt f'.2) y)
    (hHi : t < edgeSlope P e) (hLo' : edgeSlope P f' < t) : ¬ x < y := by
  intro hxy
  have ha := edge_extension_le hA he he' heL' heR'
  have hb := edge_extension_le hB hf' hf hfL hfR
  change t < slope (P.pt e.1) (P.pt e.2) at hHi
  change slope (P.pt f'.1) (P.pt f'.2) < t at hLo'
  have hmA := mul_pos (sub_pos.mpr hHi) (sub_pos.mpr hxy)
  have hmB := mul_pos (sub_pos.mpr hLo') (sub_pos.mpr hxy)
  unfold height at hMeet hMeet' ha hb
  nlinarith only [hMeet, hMeet', ha, hb, hmA, hmB]

/-- For fixed ordered chains and left contact, the crossed pair is unique. -/
theorem charge_injective {pA qA pB qB : Fin n} {as bs : List (Edge n)}
    (hx : Function.Injective fun i => (P.pt i).1) (hGP : Projection.GeneralPosition P)
    (hA : Increasing P pA qA as) (hB : Increasing P pB qB bs)
    {e f e' f' : Edge n} (he : e ∈ as) (hf : f ∈ bs) (he' : e' ∈ as) (hf' : f' ∈ bs)
    {p q q' : Fin n} (h : Charge P (chainVertices pA as) (chainVertices pB bs) e f p q)
    (h' : Charge P (chainVertices pA as) (chainVertices pB bs) e' f' p q') : e = e' ∧ f = f' := by
  have hq := h.right_unique hGP h'
  subst q'
  obtain ⟨x, _, _, heL, heR, hfL, hfR, hMeet⟩ := h.meet
  obtain ⟨y, _, _, heL', heR', hfL', hfR', hMeet'⟩ := h'.meet
  have hxy := crossings_not_ordered hA hB he hf he' hf' hfL hfR heL' heR' hMeet hMeet' h.angle_hi h'.angle_lo
  have hyx := crossings_not_ordered hA hB he' hf' he hf hfL' hfR' heL heR hMeet' hMeet h'.angle_hi h.angle_lo
  have H : x = y := le_antisymm (le_of_not_gt hyx) (le_of_not_gt hxy)
  subst y
  exact ⟨edge_unique_at hA hx he he' heL heR heL' heR', edge_unique_at hB hx hf hf' hfL hfR hfL' hfR'⟩

end ConvexLean.CrossingBound
