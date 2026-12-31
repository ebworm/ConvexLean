import ConvexLean.PolygonFunnelExposedReflex

/-! A trace with three possible nonreflex vertices is contained in the
triangle of those vertices when its left side has nonzero winding. -/

namespace ConvexLean.PolygonVisibility.PolygonWinding

noncomputable section

variable {n : ℕ} {P : Input n}

private def projection (d p : Point) : ℝ := d.1*p.1+d.2*p.2

private theorem separating_direction_of_edge {a b c x : Point}
    (hTriangle : 0 < orient a b c) (hOutside : orient a b x < 0) :
    ∃ dir : Point, dir ≠ (0,0) ∧ projection dir a < projection dir x ∧
      projection dir b < projection dir x ∧ projection dir c < projection dir x := by
  let dir : Point := (b.2-a.2,a.1-b.1)
  have hDir : dir ≠ (0,0) := by
    intro he
    have hx : b.2-a.2 = 0 := congrArg Prod.fst he
    have hy : a.1-b.1 = 0 := congrArg Prod.snd he
    have hZero : orient a b c = 0 := by
      simp [orient,sub_eq_zero.mp hx,sub_eq_zero.mp hy]
    exact hTriangle.ne' hZero
  have hProjection (w : Point) : projection dir w-projection dir a = -orient a b w := by
    unfold projection dir orient
    dsimp
    ring
  have ha := sub_pos.mp ((hProjection x).symm ▸ neg_pos.mpr hOutside)
  have hb : projection dir b = projection dir a := by
    have hZero : orient a b b = 0 := by simp [orient,mul_comm]
    exact sub_eq_zero.mp (by rw [hProjection,hZero,neg_zero])
  have hc := sub_neg.mp ((hProjection c).symm ▸ neg_neg_of_pos hTriangle)
  exact ⟨dir,hDir,ha,hb.symm ▸ ha,hc.trans ha⟩

private theorem separating_direction_of_triangle {a b c x : Point}
    (hTriangle : 0 < orient a b c) (hOutside : x ∉ Projection.triangle a b c) :
    ∃ dir : Point, dir ≠ (0,0) ∧ projection dir a < projection dir x ∧
      projection dir b < projection dir x ∧ projection dir c < projection dir x := by
  by_cases hAB : orient a b x < 0
  · exact separating_direction_of_edge hTriangle hAB
  by_cases hBC : orient b c x < 0
  · have hTurn : 0 < orient b c a := orient_cycle a b c ▸ hTriangle
    obtain ⟨d,hd,hb,hc,ha⟩ := separating_direction_of_edge hTurn hBC
    exact ⟨d,hd,ha,hb,hc⟩
  have hCA : orient c a x < 0 := by
    by_contra! he
    exact hOutside ((Projection.mem_triangle_iff hTriangle).mpr ⟨le_of_not_gt hAB,le_of_not_gt hBC,he⟩)
  have hTurn : 0 < orient c a b := (orient_cycle c a b).symm ▸ hTriangle
  obtain ⟨d,hd,hc,ha,hb⟩ := separating_direction_of_edge hTurn hCA
  exact ⟨d,hd,ha,hb,hc⟩

/-- A visible, nonzero-wound trace is contained in the triangle formed by
its only three possible nonreflex vertices. -/
theorem Trace.support_subset_terminal_triangle (K : Trace n)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun u => (P.pt u).1)
    {a b c : Fin n} (hTriangle : 0 < orient (P.pt a) (P.pt b) (P.pt c))
    (hCorners : ∀ v, (∃ e ∈ K.edges, e.1 = v ∨ e.2 = v) →
      v ≠ a → v ≠ b → v ≠ c →
        ∃ u w, (u,v) ∈ K.edges ∧ (v,w) ∈ K.edges ∧ orient (P.pt u) (P.pt v) (P.pt w) < 0)
    {value : ℤ} (hValue : ∀ e ∈ K.edges, K.LeftEdgeWinding P e value) (hNonzero : value ≠ 0) :
    K.support P ⊆ Projection.triangle (P.pt a) (P.pt b) (P.pt c) := by
  classical
  intro x hx
  by_contra hOutside
  obtain ⟨d,hD,hA,hB,hC⟩ := separating_direction_of_triangle hTriangle hOutside
  let vertices := K.edges.image Prod.fst ∪ K.edges.image Prod.snd
  have hxCopy := hx
  obtain ⟨e,he,_⟩ := hxCopy
  have hNonempty : vertices.Nonempty := ⟨e.1,Finset.mem_union.mpr (Or.inl
    (Finset.mem_image.mpr ⟨e,he,rfl⟩))⟩
  obtain ⟨v,hv,hMax⟩ := vertices.exists_max_image (fun i => projection d (P.pt i)) hNonempty
  have hFull : ∀ y ∈ K.support P, projection d y ≤ projection d (P.pt v) := by
    intro y hy
    obtain ⟨f,hf,hSide⟩ := hy
    have hFirst := hMax f.1 (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨f,hf,rfl⟩)))
    have hSecond := hMax f.2 (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨f,hf,rfl⟩)))
    obtain ⟨s,t,hs,ht,hSum,rfl⟩ := hSide
    have hEq : projection d (s • P.pt f.1+t • P.pt f.2) =
        s*projection d (P.pt f.1)+t*projection d (P.pt f.2) := by
      unfold projection
      change d.1*(s*(P.pt f.1).1+t*(P.pt f.2).1)+d.2*(s*(P.pt f.1).2+t*(P.pt f.2).2) = _
      ring
    rw [hEq]
    calc
      _ ≤ s*projection d (P.pt v)+t*projection d (P.pt v) :=
        add_le_add (mul_le_mul_of_nonneg_left hFirst hs) (mul_le_mul_of_nonneg_left hSecond ht)
      _ = _ := by rw [← add_mul,hSum,one_mul]
  have hLarger := hFull x hx
  have hVa : v ≠ a := fun h => (hA.trans_le hLarger).ne' (congrArg (fun i => projection d (P.pt i)) h)
  have hVb : v ≠ b := fun h => (hB.trans_le hLarger).ne' (congrArg (fun i => projection d (P.pt i)) h)
  have hVc : v ≠ c := fun h => (hC.trans_le hLarger).ne' (congrArg (fun i => projection d (P.pt i)) h)
  have hUsed : ∃ f ∈ K.edges, f.1 = v ∨ f.2 = v := by
    rcases Finset.mem_union.mp hv with h | h
    · obtain ⟨f,hf,hEnd⟩ := Finset.mem_image.mp h
      exact ⟨f,hf,Or.inl hEnd⟩
    · obtain ⟨f,hf,hEnd⟩ := Finset.mem_image.mp h
      exact ⟨f,hf,Or.inr hEnd⟩
  obtain ⟨u,w,hu,hw,hReflex⟩ := hCorners v hUsed hVa hVb hVc
  obtain ⟨y,hy,hBeyond⟩ := K.reflex_corner_not_projection_max hGP hX hu hw hReflex
    (hValue _ hu) hNonzero d hD
  exact (not_lt_of_ge (hFull y hy)) hBeyond

end

end ConvexLean.PolygonVisibility.PolygonWinding
