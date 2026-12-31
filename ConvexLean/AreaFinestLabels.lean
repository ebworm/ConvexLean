import ConvexLean.AreaFinestMesh

/-! The labels of a hierarchy ending at the computed finest mesh satisfy
the support-query interface. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open AreaBuckets (HullIncidence Write liftedSites)
open AreaPointLocation (Hierarchy Node)

theorem prepareFinestAreaMesh_label_source (r : ℝ) (rows : List HullCellInput) {i : Nat} {c : Node Write}
    (hLookup : (prepareFinestAreaMesh r rows).out[i]? = some c) :
    ∃ row ∈ rows, c.label = row.site := by
  let nodes := (prepareHullCells r rows).out.map (fun e => (⟨e.1, e.2, []⟩ : Node Write))
  have hAt : nodes[i]? = some c := by
    change nodes.toArray[i]? = some c at hLookup
    simpa using hLookup
  obtain ⟨⟨t, w⟩, hEntry, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hAt)
  rw [prepareHullCells_out] at hEntry
  obtain ⟨row, hr, hMatch⟩ := List.mem_flatMap.mp hEntry
  obtain ⟨_, _, he⟩ := List.mem_map.mp hMatch
  exact ⟨row, hr, (congrArg Prod.snd he).symm⟩

theorem prepareFinestAreaMesh_labels {ws : List Write} (hull : HullIncidence ws) (hNonempty : ws ≠ [])
    (hSlope : Set.InjOn Prod.fst (liftedSites ws))
    (hTurn : ∀ a ∈ liftedSites ws, ∀ b ∈ liftedSites ws, b ≠ a →
      ∀ c ∈ liftedSites ws, c ≠ a → b ≠ c → orient a.1 b.1 c.1 ≠ 0)
    {r : ℝ} (hr : 0 < r) (rows : List HullCellInput)
    (hLabels : rows.map HullCellInput.site = hull.vertices)
    (hNeighbors : ∀ row ∈ rows, row.incident.toFinset = hull.incident row.site)
    (hDistinct : rows.Pairwise fun a b => a.site.lift.1 ≠ b.site.lift.1)
    (T : Hierarchy Write) (hLast : T.last = (prepareFinestAreaMesh r rows).out) :
    AreaPointLocation.AreaBackend.Labels (hull.toLiftHull hTurn) T := by
  have hCorrect := prepareFinestAreaMesh_correct hull hNonempty hSlope hTurn hr rows hLabels hNeighbors hDistinct
  apply AreaPointLocation.AreaBackend.labels_of_cells (hull.toLiftHull hTurn) T (queryRectangle r)
  · intro i c hLookup
    rw [hLast] at hLookup
    obtain ⟨row, hRow, hLabel⟩ := prepareFinestAreaMesh_label_source r rows hLookup
    have hIn : row.site ∈ hull.vertices := hLabels ▸ List.mem_map_of_mem hRow
    rw [hLabel]
    exact hIn
  · intro i c hLookup
    rw [hLast] at hLookup
    exact hCorrect.2 i c hLookup

end ConvexLean.AreaEnvelope
