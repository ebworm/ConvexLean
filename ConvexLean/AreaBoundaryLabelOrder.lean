import ConvexLean.AreaBoundaryLabelSpan
import ConvexLean.AreaBoundaryPredecessor

/-! A west label has smaller horizontal slope than its owner, and an
east label has larger slope. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

theorem BoundarySlice.westSlope_lt {V : Type*} (lift : V → Lift) (hX : Function.Injective fun i => (lift i).1.1)
    (S : Set Lift) (u : V) (p : BoundaryPiece V) (y x : ℝ) (s : BoundarySlice lift S u p y)
    (hInside : p.allows y x) (bound : BoundaryLimit V) (hBound : p.west = some bound) (hRoom : bound.line.eval y < x) :
    (lift bound.neighbor).1.1 < (lift u).1.1 := by
  obtain ⟨hNe, hMember, hTie⟩ := s.westLabel bound hBound
  have hCap := (s.exactAt x).mp hInside _ hMember
  have hDifferent : (lift bound.neighbor).1.1 ≠ (lift u).1.1 := fun he => hNe (hX he)
  rcases lt_or_gt_of_ne hDifferent with h | h
  · exact h
  · have hProd := mul_pos (sub_pos.mpr hRoom) (sub_pos.mpr h)
    simp only [value] at hCap hTie
    nlinarith only [hCap, hTie, hProd]

theorem BoundarySlice.eastSlope_gt {V : Type*} (lift : V → Lift) (hX : Function.Injective fun i => (lift i).1.1)
    (S : Set Lift) (u : V) (p : BoundaryPiece V) (y x : ℝ) (s : BoundarySlice lift S u p y)
    (hInside : p.allows y x) (bound : BoundaryLimit V) (hBound : p.east = some bound) (hRoom : x < bound.line.eval y) :
    (lift u).1.1 < (lift bound.neighbor).1.1 := by
  obtain ⟨hNe, hMember, hTie⟩ := s.eastLabel bound hBound
  have hCap := (s.exactAt x).mp hInside _ hMember
  have hDifferent : (lift bound.neighbor).1.1 ≠ (lift u).1.1 := fun he => hNe (hX he)
  rcases lt_or_gt_of_ne hDifferent with h | h
  · have hProd := mul_pos (sub_pos.mpr hRoom) (sub_pos.mpr h)
    simp only [value] at hCap hTie
    nlinarith only [hCap, hTie, hProd]
  · exact h

theorem westBoundary_keeps_label {V : Type*} (lift : V → Lift) (hX : Function.Injective fun i => (lift i).1.1)
    (S : Set Lift) (u v : V) (p : BoundaryPiece V) (slope : (lift v).1.1 < (lift u).1.1)
    (hv : lift v ∈ S) {lo hi y x : ℝ} (hy : y ∈ Set.Ioo lo hi)
    (hLow : BridgeActive S (lift u) (lift v) lo) (hHigh : BridgeActive S (lift u) (lift v) hi)
    (hTurn : ∀ w ∈ S, w ≠ lift u → w ≠ lift v → orient (lift u).1 (lift v).1 w.1 ≠ 0)
    (slice : BoundarySlice lift S u p y) (hInside : p.allows y x)
    (hRoom : ∀ bound, p.east = some bound → x < bound.line.eval y) :
    v ∈ (p.west.map BoundaryLimit.neighbor).toList := by
  have hLift : Function.Injective lift := fun _ _ he => hX (congrArg (fun w : Lift => w.1.1) he)
  have hNe := slope.ne'
  have hStrict := bridgeActive_strict_at_interior hNe hLow hHigh hy hTurn
  have hContact := sliceContacts_strictTie lift hLift S u v p ((bridgeLine (lift u) (lift v)).eval y) y slice hv hNe hStrict
  have hLabel := sliceContacts_mem_pieceLabels p _ y v hContact
  rcases List.mem_append.mp hLabel with h | h
  · exact h
  · cases he : p.east with
    | none => simp [he] at h
    | some bound =>
      have hEq : v = bound.neighbor := by simpa [he] using h
      have hGt := slice.eastSlope_gt lift hX S u p y x hInside bound he (hRoom bound he)
      rw [← hEq] at hGt
      exact (slope.asymm hGt).elim

theorem eastBoundary_keeps_label {V : Type*} (lift : V → Lift) (hX : Function.Injective fun i => (lift i).1.1)
    (S : Set Lift) (u v : V) (p : BoundaryPiece V) (slope : (lift u).1.1 < (lift v).1.1)
    (hv : lift v ∈ S) {lo hi y x : ℝ} (hy : y ∈ Set.Ioo lo hi)
    (hLow : BridgeActive S (lift u) (lift v) lo) (hHigh : BridgeActive S (lift u) (lift v) hi)
    (hTurn : ∀ w ∈ S, w ≠ lift u → w ≠ lift v → orient (lift u).1 (lift v).1 w.1 ≠ 0)
    (slice : BoundarySlice lift S u p y) (hInside : p.allows y x)
    (hRoom : ∀ bound, p.west = some bound → bound.line.eval y < x) :
    v ∈ (p.east.map BoundaryLimit.neighbor).toList := by
  have hLift : Function.Injective lift := fun _ _ he => hX (congrArg (fun w : Lift => w.1.1) he)
  have hStrict := bridgeActive_strict_at_interior slope.ne hLow hHigh hy hTurn
  have hContact := sliceContacts_strictTie lift hLift S u v p ((bridgeLine (lift u) (lift v)).eval y) y slice hv slope.ne hStrict
  have hLabel := sliceContacts_mem_pieceLabels p _ y v hContact
  rcases List.mem_append.mp hLabel with h | h
  · cases he : p.west with
    | none => simp [he] at h
    | some bound =>
      have hEq : v = bound.neighbor := by simpa [he] using h
      have hLt := slice.westSlope_lt lift hX S u p y x hInside bound he (hRoom bound he)
      rw [← hEq] at hLt
      exact (slope.asymm hLt).elim
  · exact h

end ConvexLean.AreaEnvelope
