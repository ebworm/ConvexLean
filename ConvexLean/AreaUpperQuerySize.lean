import ConvexLean.AreaUpperQueryBatch

/-! The output rows and their incidences have linear size in the input. -/
namespace ConvexLean.AreaBuckets

open AreaEnvelope

private def upperIncidences (rows : List UpperWriteRow) : List (Lift × Lift) :=
  rows.flatMap fun row => row.neighbors.map fun z => (row.site.lift, z)

private theorem upperIncidences_length (rows : List UpperWriteRow) :
    (upperIncidences rows).length = upperSweepDegreeSum rows := by
  simp [upperIncidences, upperSweepDegreeSum, List.length_flatMap]

private theorem upperIncidence_reverse {S : Set Lift} {a b : Lift} (hb : b ∈ S)
    (he : UpperHullEdge S a b) : UpperHullEdge S b a := by
  obtain ⟨q, h⟩ := he
  have hEq : value q b = value q a := (h b hb).2.mpr (Or.inr rfl)
  exact ⟨q, fun w hw => by simpa only [hEq, or_comm] using h w hw⟩

theorem UpperHullOutput.size_bounds {ws : List Write} (hull : UpperHullOutput ws)
    (hx : Set.InjOn (fun z : Lift => z.1.1) (liftedSites ws)) :
    hull.rows.length ≤ ws.length ∧ upperSweepDegreeSum hull.rows ≤ 6 * ws.length := by
  classical
  let S := (ws.map Write.lift).toFinset
  have hS : (S : Set Lift) = liftedSites ws := by
    ext z
    simp [S, liftedSites]
  have hSCard : S.card ≤ ws.length := by simpa [S] using List.toFinset_card_le (ws.map Write.lift)
  have hSite (row : UpperWriteRow) (hr : row ∈ hull.rows) : row.site.lift ∈ S :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨row.site, hull.fromInput row hr, rfl⟩)
  have hRowNodup : (hull.rows.map fun row => row.site.lift).Nodup := by
    change List.Pairwise (· ≠ ·) (hull.rows.map fun row => row.site.lift)
    rw [List.pairwise_map]
    exact hull.distinctRows.imp fun h he => h (congrArg Prod.fst he)
  have hRowsSubset : (hull.rows.map fun row => row.site.lift).toFinset ⊆ S := by
    intro z hz
    obtain ⟨row, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    exact hSite row hr
  have hRowsCard := Finset.card_le_card hRowsSubset
  rw [List.toFinset_card_of_nodup hRowNodup, List.length_map] at hRowsCard
  refine ⟨hRowsCard.trans hSCard, ?_⟩
  let rank : ↥S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let lift (i : Fin S.card) : Lift := (rank.symm i).val
  have hSource (i : Fin S.card) : lift i ∈ S := (rank.symm i).property
  have hRank (z : Lift) (hz : z ∈ S) : lift (rank ⟨z, hz⟩) = z := by simp [lift]
  have hRange : Set.range lift = liftedSites ws := by
    rw [← hS]
    ext z
    exact ⟨by rintro ⟨i, rfl⟩; exact hSource i, fun hz => ⟨rank ⟨z, hz⟩, hRank z hz⟩⟩
  have hX : Function.Injective fun i => (lift i).1.1 := by
    intro i j h
    apply rank.symm.injective
    apply Subtype.ext
    exact hx (hS ▸ hSource i) (hS ▸ hSource j) h
  let E := (Finset.univ : Finset (Fin S.card × Fin S.card)).filter fun e =>
    (lift e.1).1.1 < (lift e.2).1.1 ∧ UpperHullEdge (liftedSites ws) (lift e.1) (lift e.2)
  have hEdge : E.card ≤ 3 * S.card := upperHullEdge_card_le lift hX E
    (fun _ he => (Finset.mem_filter.mp he).2.1)
    (fun _ he => hRange.symm ▸ (Finset.mem_filter.mp he).2.2)
  let U := E.image fun e => (lift e.1, lift e.2)
  let R := U.image (Prod.swap : Lift × Lift → Lift × Lift)
  have hForward {u v : Lift} (hu : u ∈ S) (hv : v ∈ S) (hLt : u.1.1 < v.1.1)
      (he : UpperHullEdge (liftedSites ws) u v) : (u, v) ∈ U := by
    let edge := (rank ⟨u, hu⟩, rank ⟨v, hv⟩)
    refine Finset.mem_image.mpr ⟨edge, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simpa [edge, hRank] using (And.intro hLt he)
    · simp [edge, hRank]
  have hIncNodup : (upperIncidences hull.rows).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun row hr => (hull.neighborsNodup row hr).map ?_, hull.distinctRows.imp ?_⟩
    · intro a b he
      exact congrArg Prod.snd he
    · intro a b hneq e ha hb
      obtain ⟨x, _, he⟩ := List.mem_map.mp ha
      obtain ⟨y, _, hf⟩ := List.mem_map.mp hb
      exact hneq (congrArg (fun z : Lift × Lift => z.1.1) (he.trans hf.symm))
  have hIncluded : (upperIncidences hull.rows).toFinset ⊆ U ∪ R := by
    intro e he
    obtain ⟨row, hr, hMapped⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp he)
    obtain ⟨z, hNeighbor, rfl⟩ := List.mem_map.mp hMapped
    obtain ⟨hZ, hNe, hUpper⟩ := (hull.neighborsExact row hr z).mp hNeighbor
    have hrS := hSite row hr
    have hzS : z ∈ S := by change z ∈ (S : Set Lift); rwa [hS]
    have hDiff : z.1.1 ≠ row.site.lift.1.1 := fun h => hNe (hx hZ (hull.row_site hr) h)
    rcases lt_or_gt_of_ne hDiff with hLt | hLt
    · exact Finset.mem_union_right U (Finset.mem_image.mpr
        ⟨(z, row.site.lift), hForward hzS hrS hLt (upperIncidence_reverse hZ hUpper), rfl⟩)
    · exact Finset.mem_union_left R (hForward hrS hzS hLt hUpper)
  have hCount := (Finset.card_le_card hIncluded).trans (Finset.card_union_le U R)
  rw [List.toFinset_card_of_nodup hIncNodup, upperIncidences_length] at hCount
  have hU : U.card ≤ E.card := Finset.card_image_le
  have hR : R.card ≤ U.card := Finset.card_image_le
  omega

end ConvexLean.AreaBuckets
