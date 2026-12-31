import ConvexLean.PackingPhi
import ConvexLean.HittingPasses

/-! The geometric packing theorem supplies the density premise of the
decreasing-threshold finite-mark selection. -/

namespace ConvexLean.CrossingBound

variable {n m h B : ℕ} {P : Input n}

noncomputable def ChainFamily.occurrenceEquiv (S : Finset (Fin m)) : Fin S.card ≃ ↥S :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm

noncomputable def ChainFamily.restrict (F : ChainFamily P m) (S : Finset (Fin m)) : ChainFamily P S.card where
  first i := F.first (occurrenceEquiv S i).val
  last i := F.last (occurrenceEquiv S i).val
  edges i := F.edges (occurrenceEquiv S i).val
  increasing i := F.increasing (occurrenceEquiv S i).val

theorem ChainFamily.restrict_cover_card (F : ChainFamily P m) (S : Finset (Fin m)) (p : Fin n) (t : ℝ) :
    ((F.restrict S).cover p t).card = (S ∩ F.cover p t).card := by
  classical
  let I : Fin S.card ↪ Fin m :=
    ⟨fun i => (occurrenceEquiv S i).val, fun _ _ he => (occurrenceEquiv S).injective (Subtype.ext he)⟩
  have hImage : ((F.restrict S).cover p t).map I = S ∩ F.cover p t := by
    ext i
    rw [Finset.mem_map, Finset.mem_inter]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨(occurrenceEquiv S j).property, F.mem_cover.mpr ((F.restrict S).mem_cover.mp hj)⟩
    · rintro ⟨hi, hHit⟩
      let j := (occurrenceEquiv S).symm ⟨i, hi⟩
      have he : occurrenceEquiv S j = ⟨i, hi⟩ := (occurrenceEquiv S).apply_symm_apply _
      have he' : I j = i := congrArg Subtype.val he
      refine ⟨j, (F.restrict S).mem_cover.mpr ?_, he'⟩
      change F.Hit (occurrenceEquiv S j).val p t
      rw [he]
      exact F.mem_cover.mp hHit
  rw [← hImage, Finset.card_map]

noncomputable def finiteMarks (P : Input n) : List (Fin n × ℝ) := by
  classical
  exact (Finset.univ ×ˢ gapValues (pairSlopes P)).toList

theorem mem_finiteMarks {p : Fin n} {t : ℝ} : (p, t) ∈ finiteMarks P ↔ GapMidpoint (pairSlopes P) t := by
  classical
  simp [finiteMarks, mem_gapValues]

theorem ChainFamily.packing_for_subfamilies (F : ChainFamily P m) (hh : 3 ≤ h)
    (hx : Function.Injective fun i => (P.pt i).1) (hLength : ∀ i, (F.edges i).length = h)
    (hBound : 5832 * phi n h ≤ (B : ℝ)) (initial : Finset (Fin m)) :
    HittingPasses.Packing (fun mark : Fin n × ℝ => F.cover mark.1 mark.2) (finiteMarks P) initial B := by
  intro alive _ hNonempty
  let G := F.restrict alive
  have hLen (i) : (G.edges i).length = h := hLength _
  have hAlive : 0 < alive.card := Finset.card_pos.mpr hNonempty
  obtain ⟨p, t, hGap, hPos, hDepth⟩ := G.exists_max_gap_depth hAlive (fun i => by rw [hLen i]; omega)
  refine ⟨(p, t), mem_finiteMarks.mpr hGap, ?_⟩
  have hs := (G.packing_ratio_bound hAlive hPos hh hx hLen hDepth).trans hBound
  have hPosR : 0 < ((G.cover p t).card : ℝ) := by exact_mod_cast hPos
  have hR := (div_le_iff₀ hPosR).mp hs
  change alive.card ≤ B * (alive ∩ F.cover p t).card
  rw [← F.restrict_cover_card]
  exact_mod_cast hR

noncomputable def ChainFamily.selectFinite (F : ChainFamily P m) (initial : Finset (Fin m)) : List (Fin n × ℝ) :=
  HittingPasses.select (fun mark : Fin n × ℝ => F.cover mark.1 mark.2) (finiteMarks P) initial

theorem ChainFamily.selectFinite_verified (F : ChainFamily P m) (hh : 3 ≤ h)
    (hx : Function.Injective fun i => (P.pt i).1) (hLength : ∀ i, (F.edges i).length = h)
    (hBound : 5832 * phi n h ≤ (B : ℝ)) (initial : Finset (Fin m)) :
    (∀ mark ∈ F.selectFinite initial, GapMidpoint (pairSlopes P) mark.2) ∧
    (∀ i ∈ initial, ∃ mark ∈ F.selectFinite initial, F.Hit i mark.1 mark.2) ∧
    (F.selectFinite initial).length ≤ 2 * B * (initial.card.log2 + 1) := by
  have hPack := F.packing_for_subfamilies hh hx hLength hBound initial
  have hHit (i : Fin m) (_ : i ∈ initial) : ∃ mark ∈ finiteMarks P, i ∈ F.cover mark.1 mark.2 := by
    obtain ⟨p, t, ht, hCov⟩ := F.some_gap_hit (i := i) (by rw [hLength i]; omega)
    exact ⟨(p, t), mem_finiteMarks.mpr ht, hCov⟩
  obtain ⟨hAllowed, hCovers, hSize⟩ := HittingPasses.select_verified hPack hHit
  refine ⟨?_, ?_, hSize⟩
  · rintro ⟨p, t⟩ hmem
    exact mem_finiteMarks.mp (hAllowed (p, t) hmem)
  · intro i hi
    obtain ⟨mark, hmem, hCov⟩ := hCovers i hi
    exact ⟨mark, hmem, F.mem_cover.mp hCov⟩

end ConvexLean.CrossingBound
