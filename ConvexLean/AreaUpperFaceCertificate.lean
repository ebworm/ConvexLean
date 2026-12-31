import ConvexLean.AreaPreparedBridgeEvent
import ConvexLean.AreaFaceLowerNeighbor
import ConvexLean.AreaUpperSupportFace

/-! Sound, complete upper-edge rows of the active face supply the full
certificate for the measured face order and outgoing bridge. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped Classical

private theorem upperEdge_reverse {S : Set Lift} {a b : Lift} (hb : b ∈ S)
    (h : UpperHullEdge S a b) : UpperHullEdge S b a := by
  obtain ⟨q, hOpt⟩ := h
  have he := (hOpt b hb).2.mpr (Or.inr rfl)
  refine ⟨q, fun w hw => ?_⟩
  rw [he]
  exact ⟨(hOpt w hw).1, (hOpt w hw).2.trans (or_comm ..)⟩

private theorem upperEdge_incident {S : Set Lift} {a b : Lift} (hb : b ∈ S)
    (h : UpperHullEdge S a b) : ExposedIncident S a b := by
  obtain ⟨q, hOpt⟩ := h
  refine ⟨objective q, ?_, ?_⟩
  · simp only [map_sub, objective_apply, sub_eq_zero]
    exact (hOpt b hb).2.mpr (Or.inr rfl)
  · intro w hw hwa hwb
    simp only [map_sub, objective_apply, sub_neg]
    exact (hOpt w hw).1.lt_of_ne (fun he => ((hOpt w hw).2.mp he).elim hwa hwb)

def upperFaceCertificate {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (block : Finset (Fin n)) (q : Point) (start : Fin n) (hStart : start ∈ block)
    (hMax : ∀ v ∈ block, value q (lift v) ≤ value q (lift start))
    (hExtreme : lift '' (block : Set (Fin n)) ⊆ (convexHull ℝ (lift '' (block : Set (Fin n)))).extremePoints ℝ)
    (hTurn : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c → orient (lift a).1 (lift b).1 (lift c).1 ≠ 0)
    (eligible : Fin n → Bool) (neighbors : Fin n → List (Fin n))
    (hEligible : ∀ v, eligible v = true ↔ v ∈ block ∧ value q (lift v) = value q (lift start))
    (hRows : ∀ a, eligible a = true → ∀ b,
      b ∈ neighbors a ↔ eligible b = true ∧ b ≠ a ∧ UpperHullEdge (lift '' (block : Set (Fin n))) (lift a) (lift b))
    (hNoDup : ∀ a, eligible a = true → (neighbors a).Nodup) : TiedFaceCertificate eligible neighbors start := by
  let S := lift '' (block : Set (Fin n))
  let face := block.filter (fun v => value q (lift v) = value q (lift start))
  let F := lift '' (face : Set (Fin n))
  have hLift : Function.Injective lift := fun _ _ h => hX.injective (congrArg (fun w : Lift => w.1.1) h)
  have hSem (v : Fin n) : eligible v = true ↔ v ∈ face := by
    change eligible v = true ↔ v ∈ block.filter (fun i => value q (lift i) = value q (lift start))
    rw [Finset.mem_filter]
    exact hEligible v
  have hGiven (v : Fin n) (hv : v ∈ face) : lift v ∈ F := ⟨v, hv, rfl⟩
  have hS : S.Finite := (Finset.finite_toSet _).image _
  have hF : F.Finite := (Finset.finite_toSet _).image _
  have hSupport (w : Lift) (hw : w ∈ S) : value q w ≤ value q (lift start) := by
    obtain ⟨v, hv, rfl⟩ := hw
    exact hMax v hv
  have hScope (w : Lift) : w ∈ F ↔ w ∈ S ∧ value q w = value q (lift start) := by
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨hB, hTie⟩ := Finset.mem_filter.mp hv
      exact ⟨⟨v, hB, rfl⟩, hTie⟩
    · rintro ⟨⟨v, hv, rfl⟩, hTie⟩
      exact ⟨v, Finset.mem_filter.mpr ⟨hv, hTie⟩, rfl⟩
  have hSub : F ⊆ S := fun w hw => ((hScope w).mp hw).1
  have hFExtreme : F ⊆ (convexHull ℝ F).extremePoints ℝ := fun w hw =>
    inter_extremePoints_subset_extremePoints_of_subset (convexHull_mono hSub)
      ⟨subset_convexHull ℝ F hw, hExtreme (hSub hw)⟩
  have hSeed : eligible start = true := (hEligible start).mpr ⟨hStart, rfl⟩
  have hWinner (v : Fin n) (hv : eligible v = true) : lift v ∈ S ∧ value q (lift v) = value q (lift start) := by
    obtain ⟨hMem, ht⟩ := (hEligible v).mp hv
    exact ⟨⟨v, hMem, rfl⟩, ht⟩
  have hElt (w : Lift) (hw : w ∈ S ∧ value q w = value q (lift start)) :
      ∃ v : Fin n, eligible v = true ∧ lift v = w := by
    obtain ⟨⟨v, hv, rfl⟩, hTie⟩ := hw
    exact ⟨v, (hEligible v).mpr ⟨hv, hTie⟩, rfl⟩
  refine ⟨face, hSeed, hSem, ?_, ?_, ?_, fun a ha => hNoDup a ((hSem a).mpr ha), ?_, ?_, ?_⟩
  · intro v hv
    let edge (a b : Lift) := (a ∈ S ∧ value q a = value q (lift start)) ∧
      (b ∈ S ∧ value q b = value q (lift start)) ∧ UpperHullEdge S a b
    let step (a b : Fin n) := b ∈ neighbors a ∧ eligible b = true
    have hPath : Relation.ReflTransGen edge (lift start) (lift v) :=
      upperSupportFace_graph_connected hS hExtreme q (lift start) hSupport (hWinner start hSeed) (hWinner v hv)
    have hIndex (w : Lift) (p : Relation.ReflTransGen edge (lift start) w) :
        ∀ i, lift i = w → Relation.ReflTransGen step start i := by
      induction p with
      | refl =>
        intro i hi
        exact (hLift hi).symm ▸ Relation.ReflTransGen.refl
      | @tail a b prior hAB ih =>
        intro i hi
        obtain ⟨j, hj, hJ⟩ := hElt a hAB.1
        obtain ⟨k, hk, hK⟩ := hElt b hAB.2.1
        have hik : i = k := hLift (hi.trans hK.symm)
        have hI : eligible i = true := hik.symm ▸ hk
        have hPrior := ih j hJ
        by_cases he : j = i
        · simpa only [he] using hPrior
        have hEdge : UpperHullEdge S (lift j) (lift i) := by rw [hJ, hi]; exact hAB.2.2
        exact hPrior.tail (show step j i from ⟨(hRows j hj i).mpr ⟨hI, Ne.symm he, hEdge⟩, hI⟩)
    exact hIndex (lift v) hPath v rfl
  · intro a ha b hb
    exact (hSem b).mp ((hRows a ((hSem a).mpr ha) b).mp hb).1
  · intro a ha
    let row := (neighbors a).toFinset.image lift
    have hTieA := ((hScope (lift a)).mp (hGiven a ha)).2
    have hPlane : ∀ w ∈ F, objective q (w - lift a) = 0 := by
      intro w hw
      simp only [map_sub, objective_apply, sub_eq_zero]
      exact ((hScope w).mp hw).2.trans hTieA.symm
    have hRow (w : Lift) (hw : w ∈ row) : w ∈ F ∧ w ≠ lift a ∧ ExposedIncident F (lift a) w := by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨hbValid, hNe, he⟩ := (hRows a ((hSem a).mpr ha) b).mp (List.mem_toFinset.mp hb)
      have hbF := hGiven b ((hSem b).mp hbValid)
      obtain ⟨f, hf, hs⟩ := upperEdge_incident (hSub hbF) he
      exact ⟨hbF, fun h => hNe (hLift h), ⟨f, hf, fun w hw => hs w (hSub hw)⟩⟩
    have hTurnRow (w : Lift) (hw : w ∈ row) (z : Lift) (hz : z ∈ row) (he : w ≠ z) :
        orient (lift a).1 w.1 z.1 ≠ 0 := by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
      exact hTurn a b c (fun h => (hRow _ hw).2.1 (congrArg lift h.symm))
        (fun h => (hRow _ hz).2.1 (congrArg lift h.symm)) (fun h => he (congrArg lift h))
    have hCard := supportFace_incident_card_le_two q (lift a) row hPlane hRow hTurnRow
    change ((neighbors a).toFinset.image lift).card ≤ 2 at hCard
    rwa [Finset.card_image_of_injective _ hLift, List.toFinset_card_of_nodup (hNoDup a ((hSem a).mpr ha))] at hCard
  · intro a ha hp
    exact ((hRows a ((hSem a).mpr ha) a).mp hp).2.1 rfl
  · intro a ha b hb
    have aValid := (hSem a).mpr ha
    obtain ⟨bValid, hNe, he⟩ := (hRows a aValid b).mp hb
    exact (hRows b bValid a).mpr ⟨aValid, Ne.symm hNe, upperEdge_reverse (hWinner b bValid).1 he⟩
  · intro minimum hm hMin a ha hNe
    have hmLt := lt_of_le_of_ne (hMin a ha) (Ne.symm hNe)
    obtain ⟨w, hw, hSmall, hIncident⟩ := exposedFace_lowerNeighbor hF hFExtreme (hGiven a ha) (hGiven minimum hm) (hX hmLt)
    obtain ⟨b, hb, rfl⟩ := hw
    have hFound : b < a := (hX.lt_iff_lt).mp hSmall
    have hA := hWinner a ((hSem a).mpr ha)
    have hB := hWinner b ((hSem b).mpr hb)
    have hTie := hB.2.trans hA.2.symm
    have hPlane : objective q (lift b - lift a) = 0 := by simpa only [map_sub, objective_apply, sub_eq_zero] using hTie
    have hCap (w : Lift) (hw : w ∈ S) : objective q (w - lift a) ≤ 0 := by
      simp only [map_sub, objective_apply, sub_nonpos]
      exact (hSupport w hw).trans_eq hA.2.symm
    have hEq : S ∩ {w | objective q (w - lift a) = 0} = F := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, map_sub, objective_apply, sub_eq_zero, hScope, hA.2]
    have hFull : ExposedIncident S (lift a) (lift b) :=
      (exposedIncident_support_face_iff hS (objective q) (lift a) (lift b) hPlane hCap).mp (hEq.symm ▸ hIncident)
    have hUpper := upperHullEdge_of_supported_exposedIncident q hTie
      (fun w hw => (hSupport w hw).trans_eq hA.2.symm) hFull
    exact ⟨b, (hRows a ((hSem a).mpr ha) b).mpr ⟨(hSem b).mpr hb, hFound.ne, hUpper⟩, hFound⟩

end ConvexLean.AreaEnvelope
