import ConvexLean.AreaSweepCellUpper
import ConvexLean.AreaUpperHullOutput

/-! The certified upper-hull rows produce a labelled, disjoint covering of the query rectangle. -/
namespace ConvexLean.AreaBuckets

open AreaEnvelope
open Cost (Counted)
open scoped Classical

noncomputable section

def prepareUpperSweepBands (r : ℝ) : List UpperWriteRow → Counted (List (SweepBand × Write))
  | [] => ⟨[], 4⟩
  | row :: tail =>
    let here := prepareUpperSweepCell r row.site.lift row.neighbors
    let rest := prepareUpperSweepBands r tail
    ⟨here.out.map (fun band => (band, row.site)) ++ rest.out,
      here.steps + rest.steps + 8 * here.out.length + 8⟩

theorem prepareUpperSweepBands_out (r : ℝ) (rows : List UpperWriteRow) :
    (prepareUpperSweepBands r rows).out = rows.flatMap
      (fun row => (prepareUpperSweepCell r row.site.lift row.neighbors).out.map (fun band => (band, row.site))) := by
  induction rows with
  | nil => rfl
  | cons row tail ih => simp only [prepareUpperSweepBands, ih, List.flatMap_cons]

theorem prepareUpperSweepBands_geometry {ws : List Write} (hull : UpperHullOutput ws) (hNonempty : ws ≠ [])
    (hSlope : Set.InjOn Prod.fst (liftedSites ws))
    (hTurn : ∀ u ∈ liftedSites ws, ∀ a ∈ liftedSites ws, ∀ b ∈ liftedSites ws,
      a ≠ u → b ≠ u → a ≠ b → orient u.1 a.1 b.1 ≠ 0) (r : ℝ) (hr : 0 < r) :
    let all := (prepareUpperSweepBands r hull.rows).out
    (∀ entry ∈ all, entry.2 ∈ ws ∧ entry.1.closedRegion ⊆ Cell (queryRectangle r) (liftedSites ws) entry.2.lift) ∧
    (∀ q ∈ queryRectangle r, ∃ entry ∈ all, q ∈ entry.1.closedRegion) ∧
    all.Pairwise (fun a b => Disjoint a.1.openRegion b.1.openRegion) := by
  let S := (liftedSites_finite ws).toFinset
  have hS : (S : Set Lift) = liftedSites ws := (liftedSites_finite ws).coe_toFinset
  let strips (row : UpperWriteRow) := (prepareUpperSweepCell r row.site.lift row.neighbors).out
  let region (row : UpperWriteRow) := Cell (queryRectangle r) (liftedSites ws) row.site.lift
  have hCell (row : UpperWriteRow) (hRow : row ∈ hull.rows) :
      (∀ band ∈ strips row, band.closedRegion ⊆ region row) ∧
      (∀ q ∈ region row, (interior (region row)).Nonempty → ∃ band ∈ strips row, q ∈ band.closedRegion) ∧
      (strips row).Pairwise (fun a b => Disjoint a.openRegion b.openRegion) := by
    have hStrict (v : Lift) (hv : v ∈ S) (hne : v ≠ row.site.lift) : value row.strictQuery v < value row.strictQuery row.site.lift :=
      hull.strict row hRow v (hS ▸ (show v ∈ (S : Set Lift) from hv)) hne
    have hNoFlat (a : Lift) (ha : a ∈ S) (b : Lift) (hb : b ∈ S) (ha' : a ≠ row.site.lift) (hb' : b ≠ row.site.lift)
        (hne : a ≠ b) : orient row.site.lift.1 a.1 b.1 ≠ 0 :=
      hTurn _ (hull.row_site hRow) a (hS ▸ (show a ∈ (S : Set Lift) from ha))
        b (hS ▸ (show b ∈ (S : Set Lift) from hb)) ha' hb' hne
    have hN (v : Lift) (hv : v ∈ row.neighbors) : v ∈ S ∧ v ≠ row.site.lift := by
      obtain ⟨hMem, hne, _⟩ := (hull.neighborsExact row hRow v).mp hv
      refine ⟨?_, hne⟩
      change v ∈ (S : Set Lift)
      rwa [hS]
    have hFull (v : Lift) (hv : v ∈ S) (hne : v ≠ row.site.lift) (he : UpperHullEdge (S : Set Lift) row.site.lift v) :
        v ∈ row.neighbors := (hull.neighborsExact row hRow v).mpr ⟨hS ▸ (show v ∈ (S : Set Lift) from hv), hne, hS ▸ he⟩
    simpa only [region, strips, hS] using prepareUpperSweepCell_geometry r S row.site.lift row.neighbors row.strictQuery hStrict hNoFlat hN hFull
  rw [prepareUpperSweepBands_out]
  refine ⟨?_, ?_, ?_⟩
  · intro entry he
    obtain ⟨row, hRow, hEntry⟩ := List.mem_flatMap.mp he
    obtain ⟨band, hBand, rfl⟩ := List.mem_map.mp hEntry
    exact ⟨hull.fromInput row hRow, (hCell row hRow).1 band hBand⟩
  · intro q hq
    obtain ⟨row, hRow, hPositive, hQ⟩ := hull.rectangle_cells_cover hNonempty hSlope hr hq
    obtain ⟨band, hBand, hInside⟩ := (hCell row hRow).2.1 q hQ hPositive
    exact ⟨(band, row.site), List.mem_flatMap.mpr ⟨row, hRow, List.mem_map_of_mem hBand⟩, hInside⟩
  · let output (rows : List UpperWriteRow) := rows.flatMap fun row => (strips row).map (fun band => (band, row.site))
    change (output hull.rows).Pairwise _
    have hAll (rows : List UpperWriteRow) (hSub : rows ⊆ hull.rows)
        (hDist : rows.Pairwise fun a b => a.site.lift.1 ≠ b.site.lift.1) :
        (output rows).Pairwise (fun a b => Disjoint a.1.openRegion b.1.openRegion) := by
      induction rows with
      | nil => simp [output]
      | cons row tail ih =>
        obtain ⟨hAcross, hTail⟩ := List.pairwise_cons.mp hDist
        have hRow := hSub List.mem_cons_self
        change ((strips row).map (fun band => (band, row.site)) ++ output tail).Pairwise _
        rw [List.pairwise_append]
        refine ⟨List.pairwise_map.mpr (hCell row hRow).2.2, ih (fun _ h => hSub (List.mem_cons_of_mem _ h)) hTail, ?_⟩
        intro a ha b hb
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
        obtain ⟨other, hOther, hEntry⟩ := List.mem_flatMap.mp hb
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hEntry
        have hMem := hSub (List.mem_cons_of_mem _ hOther)
        have hOne : u.openRegion ⊆ interior (region row) :=
          interior_maximal (u.open_in_closed.trans ((hCell row hRow).1 u hu)) u.isOpen
        have hTwo : v.openRegion ⊆ region other := v.open_in_closed.trans ((hCell other hMem).1 v hv)
        exact (interior_cell_disjoint_cell (hAcross other hOther) (hull.row_site hRow) (hull.row_site hMem)).mono hOne hTwo
    exact hAll hull.rows (fun _ h => h) hull.distinctRows

end
end ConvexLean.AreaBuckets
