import ConvexLean.AreaDirectoryBridgeEvent

/-! The derivative bridge of the complete tied faces gives actual union
support throughout a right neighborhood of the event ordinate. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped Classical

theorem outgoingBridge_support_interval {n : Nat} (lift : Fin n → Lift)
    (hX : StrictMono fun v => (lift v).1.1) (y : ℝ) (sites : List (Fin n)) (L R : Finset (Fin n))
    (hSet : sites.toFinset = L ∪ R) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r)
    (old out : SpatialBridge (Fin n)) (hOld : SpatialBridge.Valid lift y sites L R (some old))
    (face : List (Fin n))
    (hFace : face.toFinset = L.filter (fun i => value (old.abscissa, y) (lift i) = value (old.abscissa, y) (lift old.left)) ∪
      R.filter (fun i => value (old.abscissa, y) (lift i) = value (old.abscissa, y) (lift old.right)))
    (hDerivative : SpatialBridge.Valid (bridgeDerivativeLift ∘ lift) 1 face
      (L.filter (fun i => value (old.abscissa, y) (lift i) = value (old.abscissa, y) (lift old.left)))
      (R.filter (fun i => value (old.abscissa, y) (lift i) = value (old.abscissa, y) (lift old.right))) (some out)) :
    ∃ δ > 0, ∀ ordinate ∈ Set.Ico y (y + δ), SpatialBridge.Valid lift ordinate sites L R
      (some ⟨out.left, out.right, (bridgeLine (lift out.left) (lift out.right)).eval ordinate⟩) := by
  let q : Point := (old.abscissa, y)
  let A := L.filter (fun i => value q (lift i) = value q (lift old.left))
  let B := R.filter (fun i => value q (lift i) = value q (lift old.right))
  let line := bridgeLine (lift out.left) (lift out.right)
  obtain ⟨_, _, hOldTie, hMax⟩ := hOld
  have hA : out.left ∈ A := hDerivative.1
  have hB : out.right ∈ B := hDerivative.2.1
  obtain ⟨ha, hValueA⟩ := Finset.mem_filter.mp hA
  obtain ⟨hb, hValueB⟩ := Finset.mem_filter.mp hB
  have hNe : (lift out.left).1.1 ≠ (lift out.right).1.1 := (hX (hSep _ ha _ hb)).ne
  have hSame : value q (lift out.left) = value q (lift out.right) := hValueA.trans (hOldTie.trans hValueB.symm)
  have hHighest (i : Fin n) (hi : i ∈ sites) : value q (lift i) ≤ value q (lift out.left) := by
    exact (hMax i hi).trans_eq hValueA.symm
  have hMembership (i : Fin n) (hi : i ∈ sites) : i ∈ face ↔ value q (lift i) = value q (lift out.left) := by
    have hBlock : i ∈ L ∪ R := hSet ▸ List.mem_toFinset.mpr hi
    rw [← List.mem_toFinset, hFace, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    change (i ∈ L ∧ value q (lift i) = value q (lift old.left) ∨
      i ∈ R ∧ value q (lift i) = value q (lift old.right)) ↔ _
    rw [← hOldTie, ← hValueA]
    exact ⟨fun h => h.elim (fun a => a.2) (fun b => b.2),
      fun h => (Finset.mem_union.mp hBlock).elim (fun ha => Or.inl ⟨ha, h⟩) (fun hb => Or.inr ⟨hb, h⟩)⟩
  have hInput (i : Fin n) (hi : i ∈ face) : i ∈ sites := by
    have h := List.mem_toFinset.mpr hi
    rw [hFace] at h
    rcases Finset.mem_union.mp h with h | h
    · exact List.mem_toFinset.mp (hSet.symm ▸ Finset.mem_union_left _ (Finset.mem_filter.mp h).1)
    · exact List.mem_toFinset.mp (hSet.symm ▸ Finset.mem_union_right _ (Finset.mem_filter.mp h).1)
  obtain ⟨δ, hδ, hRay⟩ := outgoingBridge_eventually_supports lift q sites face A B out hFace hDerivative hMembership hInput hHighest
  refine ⟨δ, hδ, fun ordinate hOrdinate => ⟨ha, hb, bridgeLine_tie _ _ hNe ordinate, ?_⟩⟩
  intro i hi
  rcases hOrdinate.1.lt_or_eq with hLater | hNow
  · let t := ordinate - y
    have ht : t ∈ Set.Ioo (0 : ℝ) δ := ⟨sub_pos.mpr hLater, by dsimp [t]; linarith [hOrdinate.2]⟩
    obtain ⟨hTieRay, hMaxRay⟩ := hRay t ht
    have hY : (bridgeRay q out.abscissa t).2 = ordinate := by simp [bridgeRay, q, t]
    have hXRay := bridgeLine_unique (lift out.left) (lift out.right) hNe hTieRay
    change (bridgeRay q out.abscissa t).1 = line.eval (bridgeRay q out.abscissa t).2 at hXRay
    rw [hY] at hXRay
    have hQuery : bridgeRay q out.abscissa t = (line.eval ordinate, ordinate) :=
      Prod.ext hXRay hY
    have h := hMaxRay i hi
    rw [hQuery] at h
    exact h
  · subst ordinate
    have hXNow := bridgeLine_unique (lift out.left) (lift out.right) hNe hSame
    change old.abscissa = line.eval y at hXNow
    change value (line.eval y, y) (lift i) ≤ _
    rw [← hXNow]
    exact hHighest i hi

end ConvexLean.AreaEnvelope
