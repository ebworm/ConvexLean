import ConvexLean.AreaBoundaryLabelMass
import ConvexLean.AreaBoundaryStrictSlice

/-! On an active row each directional label occurs in one interval.
A missing label is forced by the absence of sites on that side. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open AreaBuckets (StrictSupport)

theorem BoundarySlice.west_none_no_smaller {V : Type*} (lift : V → Lift) (S : Set Lift) (owner : V)
    (p : BoundaryPiece V) (y x : ℝ) (s : BoundarySlice lift S owner p y) (hInside : p.allows y x) (hNone : p.west = none)
    (w : Lift) (hw : w ∈ S) : ¬ w.1.1 < (lift owner).1.1 := by
  intro hSlope
  let cap := (bridgeLine (lift owner) w).eval y
  let z := min x cap - 1
  have hz : z < min x cap := by dsimp [z]; linarith
  have hX : z < x := hz.trans_le (min_le_left _ _)
  have hCap : z < cap := hz.trans_le (min_le_right _ _)
  have hAllows : p.allows y z := by
    refine ⟨hInside.1, by simp [BoundaryPiece.westAllows, hNone], ?_⟩
    cases he : p.east with
    | none => simp [BoundaryPiece.eastAllows, he]
    | some e =>
      have hE : x ≤ e.line.eval y := by simpa [BoundaryPiece.eastAllows, he] using hInside.2.2
      simpa [BoundaryPiece.eastAllows, he] using hX.le.trans hE
  have hBest := (s.exactAt z).mp hAllows w hw
  have hTie := bridgeLine_tie (lift owner) w hSlope.ne' y
  change value (cap, y) (lift owner) = value (cap, y) w at hTie
  unfold value at hBest hTie
  simp only at hBest hTie
  have hProd := mul_pos (sub_pos.mpr hCap) (sub_pos.mpr hSlope)
  nlinarith only [hBest, hTie, hProd]

theorem BoundarySlice.east_none_no_larger {V : Type*} (lift : V → Lift) (S : Set Lift) (owner : V)
    (p : BoundaryPiece V) (y x : ℝ) (s : BoundarySlice lift S owner p y) (hInside : p.allows y x) (hNone : p.east = none)
    (w : Lift) (hw : w ∈ S) : ¬ (lift owner).1.1 < w.1.1 := by
  intro hSlope
  let cap := (bridgeLine (lift owner) w).eval y
  let z := max x cap + 1
  have hz : max x cap < z := by dsimp [z]; linarith
  have hX : x < z := (le_max_left _ _).trans_lt hz
  have hCap : cap < z := (le_max_right _ _).trans_lt hz
  have hAllows : p.allows y z := by
    refine ⟨hInside.1, ?_, by simp [BoundaryPiece.eastAllows, hNone]⟩
    cases he : p.west with
    | none => simp [BoundaryPiece.westAllows, he]
    | some e =>
      have hW : e.line.eval y ≤ x := by simpa [BoundaryPiece.westAllows, he] using hInside.2.1
      simpa [BoundaryPiece.westAllows, he] using hW.trans hX.le
  have hBest := (s.exactAt z).mp hAllows w hw
  have hTie := bridgeLine_tie (lift owner) w hSlope.ne y
  change value (cap, y) (lift owner) = value (cap, y) w at hTie
  unfold value at hBest hTie
  simp only at hBest hTie
  have hProd := mul_pos (sub_pos.mpr hCap) (sub_pos.mpr hSlope)
  nlinarith only [hBest, hTie, hProd]

private theorem BoundarySlice.allows_of_strict {V : Type*} {lift : V → Lift} {S : Set Lift} {owner : V}
    {p : BoundaryPiece V} {y x : ℝ} (h : BoundarySlice lift S owner p y) (hs : StrictSupport S (lift owner) (x, y)) :
    p.allows y x := by
  apply (h.exactAt x).mpr
  intro w hw
  rcases eq_or_ne w (lift owner) with rfl | hNe
  · exact le_rfl
  · exact (hs w hw hNe).le

theorem westLabel_between_samples {V : Type*} (lift : V → Lift) (hX : Function.Injective fun v => (lift v).1.1)
    (S : Set Lift) (owner : V) (a b c : BoundaryPiece V) (lo mid hi xA xB xC : ℝ) (hMid : mid ∈ Set.Ioo lo hi)
    (hA : BoundarySlice lift S owner a lo) (hB : BoundarySlice lift S owner b mid) (hC : BoundarySlice lift S owner c hi)
    (hStrictA : StrictSupport S (lift owner) (xA, lo)) (hStrictB : StrictSupport S (lift owner) (xB, mid))
    (hStrictC : StrictSupport S (lift owner) (xC, hi))
    (hTurn : ∀ v, v ≠ owner → lift v ∈ S → ∀ w ∈ S, w ≠ lift owner → w ≠ lift v → orient (lift owner).1 (lift v).1 w.1 ≠ 0)
    (hSame : a.west.map BoundaryLimit.neighbor = c.west.map BoundaryLimit.neighbor) :
    a.west.map BoundaryLimit.neighbor = b.west.map BoundaryLimit.neighbor := by
  have hLift : Function.Injective lift := fun _ _ he => hX (congrArg (fun w : Lift => w.1.1) he)
  have hRoomA := hA.strictAllows_of_support lift hLift hStrictA
  have hRoomB := hB.strictAllows_of_support lift hLift hStrictB
  cases ha : a.west with
  | none =>
    cases hb : b.west with
    | none => rfl
    | some bound =>
      have hSlope := hB.westSlope_lt lift hX S owner b mid xB (hB.allows_of_strict hStrictB) bound hb (hRoomB.2.1 bound hb)
      exact (hA.west_none_no_smaller lift S owner a lo xA (hA.allows_of_strict hStrictA) ha _ (hB.westLabel bound hb).2.1 hSlope).elim
  | some bound =>
    cases hc : c.west with
    | none => simp [ha, hc] at hSame
    | some last =>
      have hNeigh : bound.neighbor = last.neighbor := Option.some.inj (by simpa only [ha, hc, Option.map_some] using hSame)
      have hSlope := hA.westSlope_lt lift hX S owner a lo xA (hA.allows_of_strict hStrictA) bound ha (hRoomA.2.1 bound ha)
      have hActiveA := hA.label_active_at lift hX S owner a bound (Or.inl ha) lo xA (hA.allows_of_strict hStrictA)
      have hActiveC := hC.label_active_at lift hX S owner c last (Or.inl hc) hi xC (hC.allows_of_strict hStrictC)
      rw [← hNeigh] at hActiveC
      have hRead := westBoundary_keeps_label lift hX S owner bound.neighbor b hSlope (hA.westLabel bound ha).2.1 hMid
        hActiveA hActiveC (hTurn bound.neighbor (fun he => hSlope.ne (congrArg (fun v => (lift v).1.1) he))
          (hA.westLabel bound ha).2.1) hB (hB.allows_of_strict hStrictB) hRoomB.2.2
      simpa only [ha, Option.map_some, Option.mem_toList, eq_comm] using hRead

theorem eastLabel_between_samples {V : Type*} (lift : V → Lift) (hX : Function.Injective fun v => (lift v).1.1)
    (S : Set Lift) (owner : V) (a b c : BoundaryPiece V) (lo mid hi xA xB xC : ℝ) (hMid : mid ∈ Set.Ioo lo hi)
    (hA : BoundarySlice lift S owner a lo) (hB : BoundarySlice lift S owner b mid) (hC : BoundarySlice lift S owner c hi)
    (hStrictA : StrictSupport S (lift owner) (xA, lo)) (hStrictB : StrictSupport S (lift owner) (xB, mid))
    (hStrictC : StrictSupport S (lift owner) (xC, hi))
    (hTurn : ∀ v, v ≠ owner → lift v ∈ S → ∀ w ∈ S, w ≠ lift owner → w ≠ lift v → orient (lift owner).1 (lift v).1 w.1 ≠ 0)
    (hSame : a.east.map BoundaryLimit.neighbor = c.east.map BoundaryLimit.neighbor) :
    a.east.map BoundaryLimit.neighbor = b.east.map BoundaryLimit.neighbor := by
  have hLift : Function.Injective lift := fun _ _ he => hX (congrArg (fun w : Lift => w.1.1) he)
  have hRoomA := hA.strictAllows_of_support lift hLift hStrictA
  have hRoomB := hB.strictAllows_of_support lift hLift hStrictB
  cases ha : a.east with
  | none =>
    cases hb : b.east with
    | none => rfl
    | some bound =>
      have hSlope := hB.eastSlope_gt lift hX S owner b mid xB (hB.allows_of_strict hStrictB) bound hb (hRoomB.2.2 bound hb)
      exact (hA.east_none_no_larger lift S owner a lo xA (hA.allows_of_strict hStrictA) ha _ (hB.eastLabel bound hb).2.1 hSlope).elim
  | some bound =>
    cases hc : c.east with
    | none => simp [ha, hc] at hSame
    | some last =>
      have hNeigh : bound.neighbor = last.neighbor := Option.some.inj (by simpa only [ha, hc, Option.map_some] using hSame)
      have hSlope := hA.eastSlope_gt lift hX S owner a lo xA (hA.allows_of_strict hStrictA) bound ha (hRoomA.2.2 bound ha)
      have hActiveA := hA.label_active_at lift hX S owner a bound (Or.inr ha) lo xA (hA.allows_of_strict hStrictA)
      have hActiveC := hC.label_active_at lift hX S owner c last (Or.inr hc) hi xC (hC.allows_of_strict hStrictC)
      rw [← hNeigh] at hActiveC
      have hRead := eastBoundary_keeps_label lift hX S owner bound.neighbor b hSlope (hA.eastLabel bound ha).2.1 hMid
        hActiveA hActiveC (hTurn bound.neighbor (fun he => hSlope.ne (congrArg (fun v => (lift v).1.1) he).symm)
          (hA.eastLabel bound ha).2.1) hB (hB.allows_of_strict hStrictB) hRoomB.2.1
      simpa only [ha, Option.map_some, Option.mem_toList, eq_comm] using hRead

end ConvexLean.AreaEnvelope

