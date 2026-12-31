import ConvexLean.Chains
import ConvexLean.Coordinates

/-! A finite mark which hits a lower chain exposes its marked vertex in
    the frame associated to that mark. -/
noncomputable section

namespace ConvexLean

open scoped List

variable {n : ℕ} {P : Input n}

/-- Every other point of the marked lower chain has a larger transformed
    horizontal coordinate. -/
theorem marked_chain_frame_lt {u p v : Fin n} {pre post : List (Fin n)} {t : ℝ}
    (hx : XSorted P (pre ++ u :: p :: v :: post))
    (hccw : CCW P (pre ++ u :: p :: v :: post))
    (hIn : slope (P.pt u) (P.pt p) < t) (hOut : t < slope (P.pt p) (P.pt v)) :
    ∀ z ∈ pre ++ u :: p :: v :: post, z ≠ p →
      (frame t (P.pt p)).1 < (frame t (P.pt z)).1 := by
  have huv : [u, p, v] <+ pre ++ u :: p :: v :: post :=
    (((List.nil_sublist post).cons_cons v).cons_cons p |>.cons_cons u).trans (List.sublist_append_right pre _)
  have hOrder := hx.lt_of_triple huv
  intro z hz hzp
  rcases List.mem_append.mp hz with hpre | htail
  · have hs : [z, u, p] <+ pre ++ u :: p :: v :: post :=
      (List.singleton_sublist.mpr hpre).append
        (((List.nil_sublist (v :: post)).cons_cons p).cons_cons u)
    have ho := hx.lt_of_triple hs
    have hslope := (orient_pos_iff_slope_lt ho.1 ho.2).mp (hccw z u p hs)
    have hzSlope := (slope_between ho.1 ho.2 hslope).2
    exact frame_left_of_incoming (ho.1.trans ho.2) (hzSlope.trans hIn)
  · rcases List.mem_cons.mp htail with rfl | htail
    · exact frame_left_of_incoming hOrder.1 hIn
    rcases List.mem_cons.mp htail with rfl | htail
    · exact (hzp rfl).elim
    rcases List.mem_cons.mp htail with rfl | htail
    · exact frame_left_of_outgoing hOrder.2 hOut
    · have hs : [p, v, z] <+ pre ++ u :: p :: v :: post :=
        (((List.singleton_sublist.mpr htail).cons_cons v).cons_cons p |>.cons u).trans (List.sublist_append_right pre _)
      have ho := hx.lt_of_triple hs
      have hslope := (orient_pos_iff_slope_lt ho.1 ho.2).mp (hccw p v z hs)
      have hzSlope := (slope_between ho.1 ho.2 hslope).1
      exact frame_left_of_outgoing (ho.1.trans ho.2) (hOut.trans hzSlope)

private theorem frame_lt_above_chord {a b c p : Point} {t : ℝ}
    (hab : a.1 < b.1) (hac : a.1 ≤ c.1) (hcb : c.1 ≤ b.1)
    (hAbove : height a b c.1 ≤ c.2)
    (ha : (frame t p).1 < (frame t a).1) (hb : (frame t p).1 < (frame t b).1) :
    (frame t p).1 < (frame t c).1 := by
  let r := (c.1 - a.1) / (b.1 - a.1)
  have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr hac) (sub_nonneg.mpr hab.le)
  have hr1 : r ≤ 1 := (div_le_iff₀ (sub_pos.mpr hab)).mpr (by linarith)
  have hr : r * (b.1 - a.1) = c.1 - a.1 := div_mul_cancel₀ _ (sub_pos.mpr hab).ne'
  have hc : (1 - r) * a.1 + r * b.1 = c.1 := by linarith
  have hsum : (1 - r) + r = 1 := by ring
  let m := min (frame t a).1 (frame t b).1
  have hMin : (frame t p).1 < m := lt_min ha hb
  have hLower : m ≤ (1 - r) * (frame t a).1 + r * (frame t b).1 := by
    have hWeighted := add_le_add (mul_le_mul_of_nonneg_left (min_le_left (frame t a).1
      (frame t b).1) (sub_nonneg.mpr hr1))
      (mul_le_mul_of_nonneg_left (min_le_right (frame t a).1 (frame t b).1) hr0)
    change (1 - r) * m + r * m ≤ _ at hWeighted
    rwa [← add_mul, hsum, one_mul] at hWeighted
  have hAffine :
      (frame t (c.1, height a b c.1)).1 = (1 - r) * (frame t a).1 + r * (frame t b).1 := by
    change height a b c.1 - t * c.1 = (1 - r) * (a.2 - t * a.1) + r * (b.2 - t * b.1)
    rw [← hc, height_affine a b a.1 b.1 (1 - r) r hsum, height_left, height_right hab.ne']
    ring
  have hC : (frame t (c.1, height a b c.1)).1 ≤ (frame t c).1 :=
    sub_le_sub_right hAbove _
  exact hMin.trans_le (hLower.trans (hAffine.ge.trans hC))

/-- A finite mark hitting an internal lower-chain vertex makes that vertex
    uniquely leftmost among the vertices on both chains. -/
theorem marked_lower_unique_leftmost {a b u p v : Fin n}
    {lower upper pre post : List (Fin n)} {t : ℝ}
    (hChains : StrictChains P a b lower upper)
    (hm : p ∈ lower) (hMarked : a :: lower ++ [b] = pre ++ u :: p :: v :: post)
    (hIn : slope (P.pt u) (P.pt p) < t) (hOut : t < slope (P.pt p) (P.pt v)) :
    ∀ z, (z ∈ a :: lower ++ [b] ∨ z ∈ a :: upper ++ [b]) → z ≠ p →
      ((framed P t).pt p).1 < ((framed P t).pt z).1 := by
  have hLower : ∀ z ∈ a :: lower ++ [b], z ≠ p →
      (frame t (P.pt p)).1 < (frame t (P.pt z)).1 := by
    rw [hMarked]
    exact marked_chain_frame_lt (hMarked ▸ hChains.lowerSorted)
      (hMarked ▸ hChains.lowerTurns) hIn hOut
  have ⟨ha, hb⟩ := hChains.lowerSorted.interior hm
  have haNe : a ≠ p := fun he => ha.ne (congrArg (fun i => (P.pt i).1) he)
  have hbNe : b ≠ p := fun he => hb.ne' (congrArg (fun i => (P.pt i).1) he)
  have hFrameA := hLower a (by simp) haNe
  have hFrameB := hLower b (by simp) hbNe
  intro z hz hn
  rcases hz with hz | hz
  · exact hLower z hz hn
  · have ⟨haz, hzb⟩ := hChains.upperSorted.bounds hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hFrameA
    rcases List.mem_append.mp hz with hz | hz
    · exact frame_lt_above_chord (ha.trans hb) haz hzb (hChains.upper_above hz).le hFrameA hFrameB
    · obtain rfl := List.mem_singleton.mp hz
      exact hFrameB

end ConvexLean

