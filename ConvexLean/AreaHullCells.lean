import ConvexLean.AreaSlabMesh
import ConvexLean.AreaCellSeparation

/-! Build labelled triangles from the hull's stored incident lists. The
sum of the per-cell degrees controls total work and triangulation size. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open AreaBuckets (Write)
open AreaPointLocation (Triangle)
open Cost (Counted)
open scoped Classical

structure HullCellInput where
  site : Write
  incident : List Lift

def prepareHullCells (r : ℝ) : List HullCellInput → Counted (List (Triangle × Write))
  | [] => ⟨[], 4⟩
  | row :: rest =>
    let here := prepareHullCellTriangles r row.site.lift row.incident
    let later := prepareHullCells r rest
    ⟨here.out.map (fun t => (t, row.site)) ++ later.out,
      here.steps + later.steps + 8 * here.out.length + 8⟩

theorem prepareHullCells_out (r : ℝ) (rows : List HullCellInput) :
    (prepareHullCells r rows).out = rows.flatMap fun row =>
      (prepareHullCellTriangles r row.site.lift row.incident).out.map (fun t => (t, row.site)) := by
  induction rows with
  | nil => rfl
  | cons row rest ih => simp only [prepareHullCells, ih, List.flatMap_cons]

private theorem prepareHullCells_mem (r : ℝ) (rows : List HullCellInput) (triangle : Triangle) (label : Write) :
    (triangle, label) ∈ (prepareHullCells r rows).out ↔
      ∃ row ∈ rows, label = row.site ∧ triangle ∈ (prepareHullCellTriangles r row.site.lift row.incident).out := by
  rw [prepareHullCells_out]
  simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨row, hr, t, ht, rfl, rfl⟩
    exact ⟨row, hr, rfl, ht⟩
  · rintro ⟨row, hr, rfl, ht⟩
    exact ⟨row, hr, triangle, ht, rfl, rfl⟩

theorem prepareHullCells_triangle_subset (r : ℝ) (rows : List HullCellInput) (S : Set Lift)
    (hIncident : ∀ row ∈ rows, ∀ u ∈ row.incident, u ∈ S)
    (hCone : ∀ row ∈ rows, ConeGenerated S row.site.lift row.incident.toFinset)
    {t : Triangle} {w : Write} (hMem : (t, w) ∈ (prepareHullCells r rows).out) :
    t.closed ⊆ Cell (queryRectangle r) S w.lift := by
  obtain ⟨row, hr, rfl, ht⟩ := (prepareHullCells_mem r rows t w).mp hMem
  let T := triangleUnion (prepareHullCellTriangles r row.site.lift row.incident).out
  have hSub : t.closed ⊆ T := fun q hq => Set.mem_iUnion₂.mpr ⟨t, ht, hq⟩
  have hPositive : (interior (Cell (queryRectangle r) S row.site.lift)).Nonempty := by
    rw [← prepareHullCellTriangles_interior r row.incident (hIncident row hr) (hCone row hr)]
    exact t.interior_nonempty.mono (interior_mono hSub)
  rw [← prepareHullCellTriangles_cover r row.incident (hIncident row hr) (hCone row hr) hPositive]
  exact hSub

theorem prepareHullCells_cover (r : ℝ) (rows : List HullCellInput) (S : Set Lift)
    (hIncident : ∀ row ∈ rows, ∀ u ∈ row.incident, u ∈ S)
    (hCone : ∀ row ∈ rows, ConeGenerated S row.site.lift row.incident.toFinset)
    (row : HullCellInput) (hr : row ∈ rows) (hPositive : (interior (Cell (queryRectangle r) S row.site.lift)).Nonempty)
    {q : Point} (hq : q ∈ Cell (queryRectangle r) S row.site.lift) :
    ∃ t, (t, row.site) ∈ (prepareHullCells r rows).out ∧ q ∈ t.closed := by
  rw [← prepareHullCellTriangles_cover r row.incident (hIncident row hr) (hCone row hr) hPositive] at hq
  obtain ⟨t, ht, hQ⟩ := Set.mem_iUnion₂.mp hq
  exact ⟨t, (prepareHullCells_mem r rows t row.site).mpr ⟨row, hr, rfl, ht⟩, hQ⟩

theorem prepareHullCells_separated_labels (r : ℝ) (rows : List HullCellInput) (S : Set Lift)
    (hIncident : ∀ row ∈ rows, ∀ u ∈ row.incident, u ∈ S)
    (hCone : ∀ row ∈ rows, ConeGenerated S row.site.lift row.incident.toFinset)
    {a b : Triangle} {u v : Write} (ha : (a, u) ∈ (prepareHullCells r rows).out)
    (hb : (b, v) ∈ (prepareHullCells r rows).out) (hSlope : u.lift.1 ≠ v.lift.1)
    (hu : u.lift ∈ S) (hv : v.lift ∈ S) : Disjoint (interior a.closed) b.closed :=
  (interior_cell_disjoint_cell hSlope hu hv).mono
    (interior_mono (prepareHullCells_triangle_subset r rows S hIncident hCone ha))
    (prepareHullCells_triangle_subset r rows S hIncident hCone hb)

def hullDegreeSum (rows : List HullCellInput) : Nat := (rows.map fun row => row.incident.length).sum

private theorem log2_le_of_le {a b : Nat} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases he : a = 0
  · simp [he]
  · exact (Nat.le_log2 ((Nat.pos_of_ne_zero he).trans_le h).ne').mpr ((Nat.log2_self_le he).trans h)

theorem prepareHullCells_budget (r : ℝ) (rows : List HullCellInput) (maxDegree : Nat)
    (hMax : ∀ row ∈ rows, row.incident.length + 2 ≤ maxDegree) :
    (prepareHullCells r rows).out.length ≤ 4 * hullDegreeSum rows + 20 * rows.length ∧
    (prepareHullCells r rows).steps ≤
      1664 * ((hullDegreeSum rows + 7 * rows.length) * (maxDegree.log2 + 5)) +
        32 * hullDegreeSum rows + 264 * rows.length + 4 := by
  let d := maxDegree.log2 + 5
  induction rows with
  | nil => simp [prepareHullCells, hullDegreeSum]
  | cons row rest ih =>
    let k := row.incident.length
    let here := prepareHullCellTriangles r row.site.lift row.incident
    let later := prepareHullCells r rest
    have hRow : k + 2 ≤ maxDegree := hMax row List.mem_cons_self
    have hTail := ih (fun z hz => hMax z (List.mem_cons_of_mem row hz))
    have hHere := prepareHullCellTriangles_budget r row.site.lift row.incident
    have hLog : (k + 2).log2 + 5 ≤ d := Nat.add_le_add_right (log2_le_of_le hRow) 5
    have hHereSteps : here.steps ≤ 1664 * ((k + 7) * d) + 96 :=
      hHere.2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 1664 (Nat.mul_le_mul_left (k + 7) hLog)) _)
    have hLength : here.out.length + later.out.length ≤ 4 * (k + hullDegreeSum rest) + 20 * (rest.length + 1) := by
      have h1 : here.out.length ≤ 4 * k + 20 := hHere.1
      have h2 : later.out.length ≤ 4 * hullDegreeSum rest + 20 * rest.length := hTail.1
      omega
    refine ⟨by simpa only [prepareHullCells, List.length_append, List.length_map, hullDegreeSum,
      List.length_cons, List.map_cons, List.sum_cons, k, here, later] using hLength, ?_⟩
    have hTailSteps : later.steps ≤
        1664 * ((hullDegreeSum rest + 7 * rest.length) * d) + 32 * hullDegreeSum rest + 264 * rest.length + 4 := hTail.2
    have hLocal : here.steps + 8 * here.out.length + 8 ≤ 1664 * ((k + 7) * d) + 32 * k + 264 := by
      have h := hHere.1
      change here.out.length ≤ 4 * k + 20 at h
      omega
    change here.steps + later.steps + 8 * here.out.length + 8 ≤
      1664 * (((k + hullDegreeSum rest) + 7 * (rest.length + 1)) * d) +
        32 * (k + hullDegreeSum rest) + 264 * (rest.length + 1) + 4
    calc
      _ = (here.steps + 8 * here.out.length + 8) + later.steps := by ring
      _ ≤ (1664 * ((k + 7) * d) + 32 * k + 264) +
          (1664 * ((hullDegreeSum rest + 7 * rest.length) * d) + 32 * hullDegreeSum rest + 264 * rest.length + 4) :=
        Nat.add_le_add hLocal hTailSteps
      _ = _ := by ring

private theorem degree_le_sum (rows : List HullCellInput) (row : HullCellInput) (hMem : row ∈ rows) :
    row.incident.length ≤ hullDegreeSum rows := by
  induction rows with
  | nil => simp at hMem
  | cons w rest ih =>
    rcases List.mem_cons.mp hMem with rfl | hMem
    · exact Nat.le_add_right _ _
    · exact (ih hMem).trans (Nat.le_add_left _ _)

theorem prepareHullCells_linear_budget (r : ℝ) (rows : List HullCellInput) (a : Nat)
    (hVertices : rows.length ≤ a) (hDegrees : hullDegreeSum rows ≤ 12 * a) :
    (prepareHullCells r rows).out.length ≤ 68 * a ∧
    (prepareHullCells r rows).steps ≤ (31616 * ((12 * a + 2).log2 + 5) + 648) * a + 4 := by
  let d := (12 * a + 2).log2 + 5
  have hMax (row : HullCellInput) (h : row ∈ rows) : row.incident.length + 2 ≤ 12 * a + 2 :=
    Nat.add_le_add_right ((degree_le_sum rows row h).trans hDegrees) 2
  obtain ⟨hLen, hWork⟩ := prepareHullCells_budget r rows (12 * a + 2) hMax
  have hScale : (hullDegreeSum rows + 7 * rows.length) * d ≤ (19 * a) * d :=
    Nat.mul_le_mul_right d (by omega)
  have hScaled := Nat.mul_le_mul_left 1664 hScale
  have hFinal : (prepareHullCells r rows).steps ≤ 1664 * ((19 * a) * d) + 648 * a + 4 := by
    change (prepareHullCells r rows).steps ≤ 1664 * ((hullDegreeSum rows + 7 * rows.length) * d) +
        32 * hullDegreeSum rows + 264 * rows.length + 4 at hWork
    omega
  refine ⟨by omega, hFinal.trans_eq ?_⟩
  change 1664 * (19 * a * d) + 648 * a + 4 = (31616 * d + 648) * a + 4
  ring

end ConvexLean.AreaEnvelope
