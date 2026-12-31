import ConvexLean.AreaSupport
import ConvexLean.AreaBatch

/-! A counted rectangle enclosing a batch of area queries in its interior. -/
namespace ConvexLean.AreaEnvelope

open Cost (Counted)
open AreaBuckets (TaggedQuery)
open scoped Classical

noncomputable section

private def extent (xs : List TaggedQuery) : Counted ℝ :=
  xs.foldr (fun q rest =>
    let p := q.query.point
    ⟨max (max |p.1| |p.2|) rest.out, rest.steps + 12⟩) ⟨0, 2⟩

private theorem extent_correct (xs : List TaggedQuery) :
    0 ≤ (extent xs).out ∧
      (∀ q ∈ xs, |q.query.point.1| ≤ (extent xs).out ∧ |q.query.point.2| ≤ (extent xs).out) ∧
      (extent xs).steps = 12 * xs.length + 2 := by
  induction xs with
  | nil => simp [extent]
  | cons q tail ih =>
    let point := q.query.point
    let access := max |point.1| |point.2|
    have h0 := ih.1.trans (le_max_right access (extent tail).out)
    refine ⟨h0, ?_, ?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _)⟩
      · obtain ⟨hX, hY⟩ := ih.2.1 u hu
        exact ⟨hX.trans (le_max_right _ _), hY.trans (le_max_right _ _)⟩
    · change (extent tail).steps + 12 = _
      rw [ih.2.2, List.length_cons, Nat.mul_add]

def queryRadius (qs : List TaggedQuery) : Counted ℝ :=
  let r := extent qs
  ⟨r.out + 1, r.steps + 4⟩

def queryRectangle (r : ℝ) : Set Point := Set.Icc (-r) r ×ˢ Set.Icc (-r) r

theorem queryRectangle_compact (r : ℝ) : IsCompact (queryRectangle r) :=
  isCompact_Icc.prod isCompact_Icc

theorem queryRectangle_convex (r : ℝ) : Convex ℝ (queryRectangle r) :=
  (convex_Icc (-r) r).prod (convex_Icc (-r) r)

theorem queryRectangle_interior (r : ℝ) : interior (queryRectangle r) = Set.Ioo (-r) r ×ˢ Set.Ioo (-r) r := by
  rw [queryRectangle, interior_prod_eq]
  simp only [interior_Icc]

theorem queryRectangle_closure {r : ℝ} (hr : 0 < r) : closure (interior (queryRectangle r)) = queryRectangle r := by
  have hn : -r ≠ r := ne_of_lt (by linarith)
  rw [queryRectangle_interior, closure_prod_eq]
  simp only [closure_Ioo hn, queryRectangle]

theorem queryRadius_verified (qs : List TaggedQuery) :
    0 < (queryRadius qs).out ∧
      (∀ q ∈ qs, q.query.point ∈ interior (queryRectangle (queryRadius qs).out)) ∧
      (queryRadius qs).steps = 12 * qs.length + 6 := by
  obtain ⟨h0, hInterior, hWork⟩ := extent_correct qs
  refine ⟨by change 0 < (extent qs).out + 1; linarith, ?_, ?_⟩
  · intro q hq
    obtain ⟨hx, hy⟩ := hInterior q hq
    rw [queryRectangle_interior]
    change (-((extent qs).out + 1) < q.query.point.1 ∧ q.query.point.1 < (extent qs).out + 1) ∧
      (-((extent qs).out + 1) < q.query.point.2 ∧ q.query.point.2 < (extent qs).out + 1)
    exact ⟨abs_lt.mp (hx.trans_lt (by linarith)), abs_lt.mp (hy.trans_lt (by linarith))⟩
  · change (extent qs).steps + 4 = _
    rw [hWork]

theorem queryRectangle_covered (qs : List TaggedQuery) (S : Finset Lift) (hS : S.Nonempty)
    (hSlope : Set.InjOn Prod.fst (S : Set Lift)) :
    let R := queryRectangle (queryRadius qs).out
    R = ⋃ w ∈ S.filter (fun w => (interior (Cell R S w)).Nonempty), Cell R S w :=
  retained_cells_cover_closed_region (queryRectangle_compact _).isClosed
    (queryRectangle_closure (queryRadius_verified qs).1) S hS hSlope

end
end ConvexLean.AreaEnvelope
