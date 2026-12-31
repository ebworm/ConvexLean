import ConvexLean.AreaBoundaryEmptyTail
import ConvexLean.AreaBoundaryStrictSlice
import ConvexLean.AreaUpperCull

/-! A finite start or end of an active site's vertical domain is a
meeting of its two horizontal bounds. The extreme piece can therefore
extend through the empty tail without a fictitious boundary label. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open AreaBuckets (StrictSupport)

theorem boundarySlice_no_strict_meets {V : Type*} (lift : V → Lift) (S : Set Lift) (owner : V)
    (hOwner : lift owner ∈ S) (hX : Set.InjOn (fun z : Lift => z.1.1) S)
    (piece : BoundaryPiece V) (y x : ℝ) (slice : BoundarySlice lift S owner piece y)
    (hWeak : piece.allows y x) (hNone : ∀ x, ¬ StrictSupport S (lift owner) (x, y)) :
    ∃ west east, piece.west = some west ∧ piece.east = some east ∧ west.line.eval y = east.line.eval y := by
  have hNo (x : ℝ) (h : piece.strictAllows y x) : False := hNone x (slice.strictSupport_of_allows lift hX hOwner h)
  cases hw : piece.west with
  | none =>
    cases he : piece.east with
    | none => exact (hNo 0 ⟨hWeak.1, by simp [hw], by simp [he]⟩).elim
    | some east =>
      apply False.elim
      apply hNo (east.line.eval y - 1)
      refine ⟨hWeak.1, by simp [hw], fun b hb => ?_⟩
      rw [he] at hb
      cases Option.some.inj hb
      linarith
  | some west =>
    cases he : piece.east with
    | none =>
      apply False.elim
      apply hNo (west.line.eval y + 1)
      refine ⟨hWeak.1, fun b hb => ?_, by simp [he]⟩
      rw [hw] at hb
      cases Option.some.inj hb
      linarith
    | some east =>
      have hLo : west.line.eval y ≤ x := by simpa [BoundaryPiece.westAllows, hw] using hWeak.2.1
      have hHi : x ≤ east.line.eval y := by simpa [BoundaryPiece.eastAllows, he] using hWeak.2.2
      refine ⟨west, east, rfl, rfl, ?_⟩
      exact (hLo.trans hHi).eq_or_lt.resolve_right (fun h => hNo ((west.line.eval y + east.line.eval y) / 2) (by
        refine ⟨hWeak.1, fun b hb => ?_, fun b hb => ?_⟩
        · rw [hw] at hb
          cases Option.some.inj hb
          linarith only [h]
        · rw [he] at hb
          cases Option.some.inj hb
          linarith only [h]))

private theorem strictSupport_vertical_near {S : Set Lift} (hFinite : S.Finite) (u : Lift) (x y : ℝ)
    (h : StrictSupport S u (x, y)) : ∃ δ > 0, ∀ t, |t - y| < δ → StrictSupport S u (x, t) := by
  let f (w : Lift) (t : ℝ) := value (x, t) w
  have hCont (w : Lift) : Continuous (f w) := by unfold f value; fun_prop
  have hBase (w : Lift) (hw : w ∈ S \ {u}) : f w y < f u y := h w hw.1 hw.2
  obtain ⟨δ, hδ, hNear⟩ := finiteStrict_margin (hFinite.subset Set.sdiff_subset) f hCont u y
    hBase
  exact ⟨δ, hδ, fun t ht w hw hNe => hNear t ht w ⟨hw, hNe⟩⟩

theorem boundarySlice_domain_start_meets {V : Type*} (lift : V → Lift) (S : Set Lift) (hFinite : S.Finite) (owner : V)
    (hOwner : lift owner ∈ S) (hX : Set.InjOn (fun z : Lift => z.1.1) S)
    (piece : BoundaryPiece V) (y x : ℝ) (slice : BoundarySlice lift S owner piece y)
    (hWeak : piece.allows y x) (hStart : ∀ t < y, ∀ a, ¬ StrictSupport S (lift owner) (a, t)) :
    ∃ west east, piece.west = some west ∧ piece.east = some east ∧ west.line.eval y = east.line.eval y := by
  apply boundarySlice_no_strict_meets lift S owner hOwner hX piece y x slice hWeak
  intro a hStrict
  obtain ⟨δ, hδ, hNear⟩ := strictSupport_vertical_near hFinite (lift owner) a y hStrict
  have hd := half_pos hδ
  have hAb : |y - δ / 2 - y| < δ := by
    rw [show y - δ / 2 - y = -(δ / 2) by ring, abs_neg, abs_of_pos hd]
    exact half_lt_self hδ
  exact hStart _ (by linarith only [hd]) a (hNear _ hAb)

theorem boundarySlice_domain_end_meets {V : Type*} (lift : V → Lift) (S : Set Lift) (hFinite : S.Finite) (owner : V)
    (hOwner : lift owner ∈ S) (hX : Set.InjOn (fun z : Lift => z.1.1) S)
    (piece : BoundaryPiece V) (y x : ℝ) (slice : BoundarySlice lift S owner piece y)
    (hWeak : piece.allows y x) (hEnd : ∀ t > y, ∀ a, ¬ StrictSupport S (lift owner) (a, t)) :
    ∃ west east, piece.west = some west ∧ piece.east = some east ∧ west.line.eval y = east.line.eval y := by
  apply boundarySlice_no_strict_meets lift S owner hOwner hX piece y x slice hWeak
  intro a hStrict
  obtain ⟨δ, hδ, hNear⟩ := strictSupport_vertical_near hFinite (lift owner) a y hStrict
  have hd := half_pos hδ
  have hAb : |y + δ / 2 - y| < δ := by
    rw [show y + δ / 2 - y = δ / 2 by ring, abs_of_pos hd]
    exact half_lt_self hδ
  exact hEnd _ (by linarith only [hd]) a (hNear _ hAb)

end ConvexLean.AreaEnvelope
