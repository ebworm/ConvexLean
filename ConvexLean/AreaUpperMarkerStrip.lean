import ConvexLean.AreaUpperMarkerPair
import ConvexLean.AreaUpperOwnerWindow
import ConvexLean.AreaUpperQuietObservation

/-! Package the actual bridge geometry needed by a single owner window.
The pair is read from the physical tape and every probe is an ordinary
point of the completed bridge chain. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped Classical

structure UpperMarkerStrip {n : Nat} (lift : Fin n → Lift) (L R : Finset (Fin n))
    (bridge : ℝ → SpatialBridge (Fin n)) (owner left right : Fin n) (lo upper : ℝ) : Prop where
  left_mem : left ∈ L
  right_mem : right ∈ R
  valid : ∀ y, (bridge y).left ∈ L ∧ (bridge y).right ∈ R ∧
    value ((bridge y).abscissa, y) (lift (bridge y).left) = value ((bridge y).abscissa, y) (lift (bridge y).right) ∧
    ∀ w ∈ L ∪ R, value ((bridge y).abscissa, y) (lift w) ≤ value ((bridge y).abscissa, y) (lift (bridge y).left)
  line_at : ∀ y, (bridge y).abscissa = (bridgeLine (lift (bridge y).left) (lift (bridge y).right)).eval y
  role_at : ∀ y ∈ Set.Ioo lo upper, seamRole (bridge y).left (bridge y).right owner = seamRole left right owner
  near_pair : ∃ radius > 0, ∀ y ∈ Set.Ioo lo (lo + radius), ((bridge y).left, (bridge y).right) = (left, right)
  near_probe : ∀ δ > 0, ∃ y ∈ Set.Ioo lo (lo + δ), y ∈ Set.Ioo lo upper ∧
    ((bridge y).left, (bridge y).right) = (left, right) ∧ OrdinaryUpperBridge lift (L ∪ R) (bridge y) y

theorem fullUpperBridge_markerStrip {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (sites : List (Fin n)) (L R : Finset (Fin n)) (hSet : sites.toFinset = L ∪ R) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r)
    (run : FullUpperSweep n) (hChain : BridgeChain run.sweep.segments run.seed.ordinate) (last : BridgeSegment n)
    (hLast : run.sweep.segments.getLast? = some last) (hTop : last.top = none)
    (hValid : ∀ t, SpatialBridge.Valid lift t sites L R (some (fullUpperBridgeAt lift run t)))
    (hTurn : ∀ a b w, a ∈ L → b ∈ R → w ∈ L ∪ R → w ≠ a → w ≠ b → orient (lift a).1 (lift b).1 (lift w).1 ≠ 0)
    (owner left right : Fin n) (lo upper : ℝ) (hSpan : lo < upper)
    (hGap : ∀ m ∈ (seamSwitchMarkers run.seed.left run.seed.right run.sweep.segments).out,
      m.ordinate ∈ Set.Ioo lo upper → ¬m.job.mentions owner)
    (hPair : ∃ radius > 0, ∀ t ∈ Set.Ioo lo (lo + radius),
      ((fullUpperBridgeAt lift run t).left, (fullUpperBridgeAt lift run t).right) = (left, right)) :
    UpperMarkerStrip lift L R (fullUpperBridgeAt lift run) owner left right lo upper := by
  obtain ⟨r, hr, hFixed⟩ := hPair
  obtain ⟨s, hs, hOrdinary⟩ := fullUpperBridgeAt_ordinary_near lift hX sites L R hSet hSep run hChain last hLast hTop hValid hTurn lo
  have hProbe (δ : ℝ) (hδ : 0 < δ) : ∃ y ∈ Set.Ioo lo (lo + δ), y ∈ Set.Ioo lo upper ∧
      ((fullUpperBridgeAt lift run y).left, (fullUpperBridgeAt lift run y).right) = (left, right) ∧
      OrdinaryUpperBridge lift (L ∪ R) (fullUpperBridgeAt lift run y) y := by
    let minRadius := min δ (min (upper - lo) (min r s))
    let y := lo + minRadius / 2
    have hMin : 0 < minRadius := lt_min hδ (lt_min (sub_pos.mpr hSpan) (lt_min hr hs))
    have hy : lo < y := by dsimp [y]; linarith only [hMin]
    have hY : ∀ c : ℝ, minRadius ≤ c → y < lo + c := fun c hc => by dsimp [y]; linarith only [hMin, hc]
    have hD : minRadius ≤ δ := min_le_left _ _
    have hU : minRadius ≤ upper - lo := (min_le_right _ _).trans (min_le_left _ _)
    have hR : minRadius ≤ r := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hS : minRadius ≤ s := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    exact ⟨y, ⟨hy, hY δ hD⟩, ⟨hy, by linarith only [hY (upper - lo) hU]⟩, hFixed y ⟨hy, hY r hR⟩,
      hOrdinary y ⟨hy, hY s hS⟩⟩
  obtain ⟨sample, _, hInside, hBound, _⟩ := hProbe 1 zero_lt_one
  have hLeft : (fullUpperBridgeAt lift run sample).left = left := congrArg Prod.fst hBound
  have hRight : (fullUpperBridgeAt lift run sample).right = right := congrArg Prod.snd hBound
  refine ⟨hLeft ▸ (hValid sample).1, hRight ▸ (hValid sample).2.1, ?_, fullUpperBridgeAt_line lift run, ?_,
    ⟨r, hr, hFixed⟩, hProbe⟩
  · intro y
    obtain ⟨hl, hr', hTie, hMax⟩ := hValid y
    exact ⟨hl, hr', hTie, fun w hw => hMax w (List.mem_toFinset.mp (hSet.symm ▸ hw))⟩
  · intro y hy
    have hRole := fullUpperRole_on_owner_window lift run hChain last hLast hTop owner lo upper y sample hy hInside hGap
    simpa only [hLeft, hRight] using hRole

theorem UpperMarkerStrip.contact_left {n : Nat} {lift : Fin n → Lift} {L R : Finset (Fin n)}
    {bridge : ℝ → SpatialBridge (Fin n)} {left right : Fin n} {lo upper : ℝ}
    (h : UpperMarkerStrip lift L R bridge left left right lo upper)
    (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r) (y : ℝ) (hy : y ∈ Set.Ioo lo upper) :
    ((bridge y).left, (bridge y).right) = (left, right) := by
  have hRole := h.role_at y hy
  have hOther : left ≠ (bridge y).right := (hSep left h.left_mem _ (h.valid y).2.1).ne
  by_cases he : left = (bridge y).left
  · simp [seamRole, he] at hRole
    exact Prod.ext he.symm hRole
  · simp [seamRole, he, hOther] at hRole

theorem UpperMarkerStrip.contact_right {n : Nat} {lift : Fin n → Lift} {L R : Finset (Fin n)}
    {bridge : ℝ → SpatialBridge (Fin n)} {left right : Fin n} {lo upper : ℝ}
    (h : UpperMarkerStrip lift L R bridge right left right lo upper)
    (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r) (y : ℝ) (hy : y ∈ Set.Ioo lo upper) :
    ((bridge y).left, (bridge y).right) = (left, right) := by
  have hRole := h.role_at y hy
  have hOther : right ≠ (bridge y).left := (hSep _ (h.valid y).1 right h.right_mem).ne'
  have hDifferent : right ≠ left := (hSep left h.left_mem right h.right_mem).ne'
  by_cases he : right = (bridge y).right
  · simp only [seamRole, ite_eq_right hOther, ite_eq_right hDifferent, ite_eq_left he, ite_true, Option.some.injEq,
      Prod.mk.injEq, true_and] at hRole
    exact Prod.ext hRole he.symm
  · simp [seamRole, he, hOther, hDifferent] at hRole

theorem UpperMarkerStrip.quiet_left {n : Nat} {lift : Fin n → Lift} {L R : Finset (Fin n)}
    {bridge : ℝ → SpatialBridge (Fin n)} {owner left right : Fin n} {lo upper : ℝ}
    (h : UpperMarkerStrip lift L R bridge owner left right lo upper)
    (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r) (hOwner : owner ∈ L) (hGap : owner ≠ left)
    (y : ℝ) (hy : y ∈ Set.Ioo lo upper) : (bridge y).left ≠ owner := by
  intro he
  have hRole := h.role_at y hy
  have hOther : owner ≠ right := (hSep owner hOwner right h.right_mem).ne
  simp [seamRole, he, hGap, hOther] at hRole

theorem UpperMarkerStrip.quiet_right {n : Nat} {lift : Fin n → Lift} {L R : Finset (Fin n)}
    {bridge : ℝ → SpatialBridge (Fin n)} {owner left right : Fin n} {lo upper : ℝ}
    (h : UpperMarkerStrip lift L R bridge owner left right lo upper)
    (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r) (hOwner : owner ∈ R) (hGap : owner ≠ right)
    (y : ℝ) (hy : y ∈ Set.Ioo lo upper) : (bridge y).right ≠ owner := by
  intro he
  have hRole := h.role_at y hy
  have hOther : owner ≠ left := (hSep left h.left_mem owner hOwner).ne'
  have hSource : owner ≠ (bridge y).left := (hSep _ (h.valid y).1 owner hOwner).ne'
  simp [seamRole, he, hGap, hOther, hSource] at hRole

end ConvexLean.AreaEnvelope
