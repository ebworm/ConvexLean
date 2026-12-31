import ConvexLean.AreaFanPartition

/-! Split a radial triangle along exact marked positions on its outer side. -/
namespace ConvexLean.AreaPointLocation

open Cost (Counted)
open Projection (triangle mem_triangle_iff)

noncomputable section

theorem triangle_side_split {p a b m : Point} (hP : 0 < orient p a b) (hm : m ∈ openSegment ℝ a b) :
    triangle p a b = triangle p a m ∪ triangle p m b := by
  obtain ⟨r, s, hr, hs, hrs, rfl⟩ := hm
  let mid : Point := r • a + s • b
  have hR : r = 1 - s := by linarith
  have hS : s = 1 - r := by linarith
  have hAM (x : Point) : orient a mid x = s * orient a b x := by
    unfold mid orient
    rw [hR]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hMB (x : Point) : orient mid b x = r * orient a b x := by
    unfold mid orient
    rw [hS]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hTurn (x y : Point) : orient x y p = orient p x y := (orient_cycle p x y).symm
  have hLeft : 0 < orient p a mid := by rw [← hTurn, hAM, hTurn]; exact mul_pos hs hP
  have hRight : 0 < orient p mid b := by rw [← hTurn, hMB, hTurn]; exact mul_pos hr hP
  change triangle p a b = triangle p a mid ∪ triangle p mid b
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨ha, hb, hp⟩ := (mem_triangle_iff hP).mp hx
    rcases le_total 0 (orient p mid x) with h | h
    · exact Or.inr ((mem_triangle_iff hRight).mpr ⟨h, by rw [hMB]; exact mul_nonneg hr.le hb, hp⟩)
    · have hBack : 0 ≤ orient mid p x := by rw [orient_swap]; exact neg_nonneg.mpr h
      exact Or.inl ((mem_triangle_iff hLeft).mpr ⟨ha, by rw [hAM]; exact mul_nonneg hs.le hb, hBack⟩)
  · have hp : p ∈ triangle p a b := subset_convexHull ℝ _ (by simp)
    have ha : a ∈ triangle p a b := subset_convexHull ℝ _ (by simp)
    have hb : b ∈ triangle p a b := subset_convexHull ℝ _ (by simp)
    have hm : mid ∈ triangle p a b := (convex_convexHull ℝ _) ha hb hr.le hs.le hrs
    apply Set.union_subset
    · apply convexHull_min _ (convex_convexHull _ _)
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact hp
      · exact ha
      · exact hm
    · apply convexHull_min _ (convex_convexHull _ _)
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact hp
      · exact hm
      · exact hb

def sidePoint (a b : Point) (t : ℝ) : Point := a + t • (b - a)

theorem orient_sidePoint (p a b : Point) (l r : ℝ) :
    orient p (sidePoint a b l) (sidePoint a b r) = (r - l) * orient p a b := by
  unfold sidePoint orient
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem sidePoint_between (a b : Point) {l t r : ℝ} (hl : l < t) (hr : t < r) :
    sidePoint a b t ∈ openSegment ℝ (sidePoint a b l) (sidePoint a b r) := by
  let u := (r - t) / (r - l)
  let v := (t - l) / (r - l)
  have hd : 0 < r - l := sub_pos.mpr (hl.trans hr)
  refine ⟨u, v, div_pos (sub_pos.mpr hr) hd, div_pos (sub_pos.mpr hl) hd, ?_, ?_⟩
  · dsimp [u, v]; field_simp <;> ring
  · unfold sidePoint u v
    ext <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      field_simp <;> ring

private def sideTriangle (p a b : Point) (hAB : 0 < orient p a b) (lo hi : ℝ) (h : lo < hi) : Triangle :=
  ⟨p, sidePoint a b lo, sidePoint a b hi, by rw [orient_sidePoint]; exact mul_pos (sub_pos.mpr h) hAB⟩

def subdivideSide (p a b : Point) (hAB : 0 < orient p a b) (hi : ℝ) :
    (cuts : List ℝ) → (lo : ℝ) → lo < hi → List.Pairwise (· < ·) cuts →
    (∀ t ∈ cuts, lo < t ∧ t < hi) → Counted (List Triangle)
  | [], lo, hlo, _, _ => ⟨[sideTriangle p a b hAB lo hi hlo], 20⟩
  | t :: rest, lo, _, ordered, between =>
    let ht := between t List.mem_cons_self
    let cut := sideTriangle p a b hAB lo t ht.1
    let hOrder := List.pairwise_cons.mp ordered
    let later := subdivideSide p a b hAB hi rest t ht.2 hOrder.2
      (fun x hx => ⟨hOrder.1 x hx, (between x (List.mem_cons_of_mem _ hx)).2⟩)
    ⟨cut :: later.out, later.steps + 24⟩

theorem subdivideSide_verified (p a b : Point) (hAB : 0 < orient p a b) (hi : ℝ) (cuts : List ℝ)
    (lo : ℝ) (hlo : lo < hi) (ordered : cuts.Pairwise (· < ·)) (between : ∀ t ∈ cuts, lo < t ∧ t < hi) :
    let r := subdivideSide p a b hAB hi cuts lo hlo ordered between
    r.out.length = cuts.length + 1 ∧ r.steps = 24 * cuts.length + 20 ∧
    triangleRegion r.out = triangle p (sidePoint a b lo) (sidePoint a b hi) ∧ SeparatedTriangles r.out := by
  induction cuts generalizing lo with
  | nil => simp [subdivideSide, triangleRegion, sideTriangle, Triangle.closed, SeparatedTriangles]
  | cons t rest ih =>
    let ht := between t List.mem_cons_self
    let hOrder := List.pairwise_cons.mp ordered
    let later := subdivideSide p a b hAB hi rest t ht.2 hOrder.2
      (fun x hx => ⟨hOrder.1 x hx, (between x (List.mem_cons_of_mem _ hx)).2⟩)
    let left := sideTriangle p a b hAB lo t ht.1
    let right := sideTriangle p a b hAB t hi ht.2
    obtain ⟨hSize, hSteps, hArea, hSeparated⟩ := ih t ht.2 hOrder.2
      (fun x hx => ⟨hOrder.1 x hx, (between x (List.mem_cons_of_mem _ hx)).2⟩)
    change later.out.length = _ at hSize
    change later.steps = _ at hSteps
    change triangleRegion later.out = right.closed at hArea
    change SeparatedTriangles later.out at hSeparated
    refine ⟨by change (left :: later.out).length = _; simp only [List.length_cons, hSize],
      by change later.steps + 24 = _; simp only [hSteps, List.length_cons, Nat.mul_add, Nat.mul_one], ?_, ?_⟩
    · change left.closed ∪ triangleRegion later.out = _
      rw [hArea]
      have hWhole : 0 < orient p (sidePoint a b lo) (sidePoint a b hi) := by
        rw [orient_sidePoint]
        exact mul_pos (sub_pos.mpr hlo) hAB
      exact (triangle_side_split hWhole (sidePoint_between a b ht.1 ht.2)).symm
    · have hLR : Disjoint (interior left.closed) (interior right.closed) :=
        radial_triangle_separated left.positive right.positive
      change SeparatedTriangles (left :: later.out)
      refine SeparatedTriangles.cons_of_retile (old := [right]) ?_ hSeparated ?_
      · intro u hu
        rw [List.mem_singleton.mp hu]
        exact hLR
      · change right.closed ∪ ∅ = _
        rw [Set.union_empty, hArea]

end
end ConvexLean.AreaPointLocation
