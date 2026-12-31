import ConvexLean.PolygonFunnelOrderedProjection

/-! The two-by-two terminal chart gives an executable choice of ordered
projection, with no generic perturbation search. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence

open scoped List
open PolygonWinding

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {root : Fin n}

/-- The direction that projects the second and third points one and two
units beyond the first. -/
def terminalDirection (a b c : Point) : Point :=
  (((c.2-a.2)-2*(b.2-a.2))/orient a b c,(2*(b.1-a.1)-(c.1-a.1))/orient a b c)

theorem terminalDirection_values {a b c : Point} (h : orient a b c ≠ 0) :
    let d := terminalDirection a b c
    (directionChart d b).1-(directionChart d a).1 = 1 ∧
      (directionChart d c).1-(directionChart d a).1 = 2 := by
  constructor <;> unfold directionChart terminalDirection <;> dsimp <;> field_simp [h] <;> unfold orient <;> ring

theorem chart_triangle_strict_bounds {a b c w d : Point} (h : 0 < orient a b c)
    (hMiddle : (directionChart d a).1 < (directionChart d c).1)
    (hLast : (directionChart d c).1 < (directionChart d b).1)
    (hw : w ∈ Projection.triangle a b c) :
    (w ≠ a → (directionChart d a).1 < (directionChart d w).1) ∧
      (w ≠ b → (directionChart d w).1 < (directionChart d b).1) := by
  let s := orient b c w/orient a b c
  let t := orient c a w/orient a b c
  let u := orient a b w/orient a b c
  obtain ⟨hw₁,hw₂,hw₃⟩ := (Projection.mem_triangle_iff h).mp hw
  have hs : 0 ≤ s := div_nonneg hw₂ h.le
  have ht : 0 ≤ t := div_nonneg hw₃ h.le
  have hu : 0 ≤ u := div_nonneg hw₁ h.le
  obtain ⟨hSum,hPoint⟩ := Projection.triangle_coordinates (z := w) h
  change s+t+u=1 at hSum
  change s • a+t • b+u • c = w at hPoint
  have hCoord : (directionChart d w).1 =
      s*(directionChart d a).1+t*(directionChart d b).1+u*(directionChart d c).1 := by
    rw [← hPoint]
    unfold directionChart
    change d.1*(s*a.1+t*b.1+u*c.1)+d.2*(s*a.2+t*b.2+u*c.2) = _
    ring
  constructor
  · intro hNe
    by_contra! hBad
    have hTB := mul_nonneg ht (sub_nonneg.mpr (hMiddle.trans hLast).le)
    have hUC := mul_nonneg hu (sub_nonneg.mpr hMiddle.le)
    have hZeroT : t*((directionChart d b).1-(directionChart d a).1) = 0 := by
      nlinarith only [hBad,hCoord,hTB,hUC,show s*(directionChart d a).1+t*(directionChart d a).1+
        u*(directionChart d a).1=(directionChart d a).1 by linear_combination (directionChart d a).1*hSum]
    have hZeroU : u*((directionChart d c).1-(directionChart d a).1) = 0 := by
      nlinarith only [hBad,hCoord,hTB,hUC,show s*(directionChart d a).1+t*(directionChart d a).1+
        u*(directionChart d a).1=(directionChart d a).1 by linear_combination (directionChart d a).1*hSum]
    have ht0 := (mul_eq_zero.mp hZeroT).resolve_right (sub_ne_zero.mpr (hMiddle.trans hLast).ne')
    have hu0 := (mul_eq_zero.mp hZeroU).resolve_right (sub_ne_zero.mpr hMiddle.ne')
    have hs1 : s = 1 := by linarith only [hSum,ht0,hu0]
    exact hNe (by simpa [hs1,ht0,hu0] using hPoint.symm)
  · intro hNe
    by_contra! hBad
    have hSA := mul_nonneg hs (sub_nonneg.mpr (hMiddle.trans hLast).le)
    have hUC := mul_nonneg hu (sub_nonneg.mpr hLast.le)
    have hZeroS : s*((directionChart d b).1-(directionChart d a).1) = 0 := by
      nlinarith only [hBad,hCoord,hSA,hUC,show s*(directionChart d b).1+t*(directionChart d b).1+
        u*(directionChart d b).1=(directionChart d b).1 by linear_combination (directionChart d b).1*hSum]
    have hZeroU : u*((directionChart d b).1-(directionChart d c).1) = 0 := by
      nlinarith only [hBad,hCoord,hSA,hUC,show s*(directionChart d b).1+t*(directionChart d b).1+
        u*(directionChart d b).1=(directionChart d b).1 by linear_combination (directionChart d b).1*hSum]
    have hs0 := (mul_eq_zero.mp hZeroS).resolve_right (sub_ne_zero.mpr (hMiddle.trans hLast).ne')
    have hu0 := (mul_eq_zero.mp hZeroU).resolve_right (sub_ne_zero.mpr hLast.ne')
    have ht1 : t = 1 := by linarith only [hSum,hs0,hu0]
    exact hNe (by simpa [hs0,ht1,hu0] using hPoint.symm)

/-- A vertical edge with endpoints distinct cannot support points on
opposite horizontal sides. -/
theorem supported_edge_nonvertical {a b low high : Point} (hNe : a ≠ b)
    (hLow : low.1 < a.1) (hHigh : a.1 < high.1)
    (hA : orient a b low ≤ 0) (hB : orient a b high ≤ 0) : a.1 ≠ b.1 := by
  intro hx
  have hy : a.2 ≠ b.2 := fun h => hNe (Prod.ext hx h)
  rw [orient,← hx,sub_self,zero_mul,zero_sub] at hA hB
  rcases lt_or_gt_of_ne hy with h | h
  · exact (not_lt_of_ge hA) (neg_pos.mpr (mul_neg_of_pos_of_neg (sub_pos.mpr h) (sub_neg.mpr hLow)))
  · exact (not_lt_of_ge hB) (neg_pos.mpr (mul_neg_of_neg_of_pos (sub_neg.mpr h) (sub_pos.mpr hHigh)))

private theorem isChain_of_forward_step {α : Type*} (rel : α → α → Prop) {a b : α} (tail : List α)
    (hFirst : rel a b) (hAdvance : ∀ u v w, [u,v,w] <:+: a :: b :: tail → rel u v → rel v w) :
    (a :: b :: tail).IsChain rel := by
  induction tail generalizing a b with
  | nil => simpa using hFirst
  | cons c rest ih =>
    have hTail : b :: c :: rest <:+: a :: b :: c :: rest :=
      (show b :: c :: rest <:+: [a] ++ (b :: c :: rest) from List.infix_append_right)
    have hStep := hAdvance a b c List.infix_append_left hFirst
    exact List.isChain_cons_cons.mpr ⟨hFirst,ih hStep (fun u v w trip => hAdvance u v w (trip.trans hTail))⟩

/-- Opposite endpoint support rules out vertical edges at intermediate
vertices and prevents the forward arm from turning back in the chart. -/
theorem strictly_ordered_of_strict_endpoint_support (Q : Input n)
    {a b terminal : Fin n} {tail : List (Fin n)} (hFirst : (Q.pt a).1 < (Q.pt b).1)
    (hTurn : ∀ u v w, [u,v,w] <:+: a :: b :: tail → orient (Q.pt u) (Q.pt v) (Q.pt w) < 0)
    (hSupportStart : ∀ u v, [u,v] <:+: a :: b :: tail → orient (Q.pt u) (Q.pt v) (Q.pt a) ≤ 0)
    (hSupportEnd : ∀ u v, [u,v] <:+: a :: b :: tail → orient (Q.pt u) (Q.pt v) (Q.pt terminal) ≤ 0)
    (hBetween : ∀ u v w, [u,v,w] <:+: a :: b :: tail →
      (Q.pt a).1 < (Q.pt v).1 ∧ (Q.pt v).1 < (Q.pt terminal).1) :
    (a :: b :: tail).Pairwise fun u v => (Q.pt u).1 < (Q.pt v).1 := by
  let rel : Fin n → Fin n → Prop := fun u v => (Q.pt u).1 < (Q.pt v).1
  letI : IsTrans (Fin n) rel := ⟨fun _ _ _ h₁ h₂ => h₁.trans h₂⟩
  apply List.isChain_iff_pairwise.mp
  apply isChain_of_forward_step rel tail hFirst
  intro u v w hTrip hIn
  have hUV : [u,v] <:+: a :: b :: tail := List.infix_append_left.trans hTrip
  have hVW : [v,w] <:+: a :: b :: tail :=
    (show [v,w] <:+: [u] ++ [v,w] from List.infix_append_right).trans hTrip
  have hReflex := hTurn u v w hTrip
  have hApart : Q.pt v ≠ Q.pt w := by
    intro hEq
    have hZero : orient (Q.pt u) (Q.pt v) (Q.pt w) = 0 := by rw [← hEq]; simp [orient,mul_comm]
    exact hReflex.ne hZero
  obtain ⟨hLo,hHi⟩ := hBetween u v w hTrip
  have hNoVertical := supported_edge_nonvertical hApart hLo hHi (hSupportStart v w hVW) (hSupportEnd v w hVW)
  change (Q.pt v).1 < (Q.pt w).1
  by_contra! hBad
  have hOut := lt_of_le_of_ne hBad hNoVertical.symm
  exact (not_lt_of_ge (abscissa_le_of_supported_right_peak hIn hOut hReflex
    (hSupportEnd u v hUV) (hSupportEnd v w hVW))) hHi

end

end ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence
