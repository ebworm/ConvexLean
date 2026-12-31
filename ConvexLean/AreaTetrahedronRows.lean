import ConvexLean.AreaTetrahedron

/-! Explicit ordered incidence rows for the four-site spatial hull. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

private theorem tetrahedron_rotate (a b c d : Lift) : ({b, c, d, a} : Set Lift) = {a, b, c, d} := by
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private theorem tetrahedron_swap_middle (a b c d : Lift) :
    ({a, c, b, d} : Set Lift) = {a, b, c, d} := by
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private theorem det_rotate_ne {a b c d : Lift} (h : liftDet a b c d ≠ 0) : liftDet b c d a ≠ 0 := by
  rw [liftDet_rotate]
  exact neg_ne_zero.mpr h

private theorem det_swap_middle_ne {a b c d : Lift} (h : liftDet a b c d ≠ 0) : liftDet a c b d ≠ 0 := by
  rw [liftDet_swap_middle]
  exact neg_ne_zero.mpr h

theorem tetrahedron_extremes (a b c d : Lift) (h : liftDet a b c d ≠ 0) :
    (convexHull ℝ ({a, b, c, d} : Set Lift)).extremePoints ℝ = {a, b, c, d} := by
  refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
  intro x hx
  have h₁ := det_rotate_ne h
  have h₂ := det_rotate_ne h₁
  have h₃ := det_rotate_ne h₂
  have r₁ := tetrahedron_rotate a b c d
  have r₂ := (tetrahedron_rotate b c d a).trans r₁
  have r₃ := (tetrahedron_rotate c d a b).trans r₂
  have hA : a ∈ (convexHull ℝ ({a, b, c, d} : Set Lift)).extremePoints ℝ := by
    simpa only [r₁] using tetrahedron_last_extreme b c d a h₁
  have hB : b ∈ (convexHull ℝ ({a, b, c, d} : Set Lift)).extremePoints ℝ := by
    simpa only [r₂] using tetrahedron_last_extreme c d a b h₂
  have hC : c ∈ (convexHull ℝ ({a, b, c, d} : Set Lift)).extremePoints ℝ := by
    simpa only [r₃] using tetrahedron_last_extreme d a b c h₃
  have hD := tetrahedron_last_extreme a b c d h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> assumption

private theorem exposedIncident_reverse {S : Set Lift} {x y : Lift} (h : ExposedIncident S x y) :
    ExposedIncident S y x := by
  obtain ⟨f, hEq, hStrict⟩ := h
  simp only [map_sub, sub_eq_zero] at hEq
  refine ⟨f, by simp [map_sub, hEq], ?_⟩
  intro w hw hy hx
  simpa only [map_sub, hEq] using hStrict w hw hx hy

theorem tetrahedron_edges (a b c d : Lift) (h : liftDet a b c d ≠ 0) :
    ∀ x ∈ ({a, b, c, d} : Set Lift), ∀ y ∈ ({a, b, c, d} : Set Lift), x ≠ y →
      ExposedIncident ({a, b, c, d} : Set Lift) x y := by
  let S : Set Lift := {a, b, c, d}
  have h₁ := det_rotate_ne h
  have h₂ := det_rotate_ne h₁
  have h₃ := det_rotate_ne h₂
  have r₁ : ({b, c, d, a} : Set Lift) = S := tetrahedron_rotate a b c d
  have r₂ : ({c, d, a, b} : Set Lift) = S := (tetrahedron_rotate b c d a).trans r₁
  have r₃ : ({d, a, b, c} : Set Lift) = S := (tetrahedron_rotate c d a b).trans r₂
  have hAB : ExposedIncident S a b := tetrahedron_first_edge a b c d h
  have hBC : ExposedIncident S b c := by simpa only [r₁] using tetrahedron_first_edge b c d a h₁
  have hCD : ExposedIncident S c d := by simpa only [r₂] using tetrahedron_first_edge c d a b h₂
  have hDA : ExposedIncident S d a := by simpa only [r₃] using tetrahedron_first_edge d a b c h₃
  have hAC : ExposedIncident S a c := by
    simpa only [tetrahedron_swap_middle a b c d] using tetrahedron_first_edge a c b d (det_swap_middle_ne h)
  have hBD : ExposedIncident S b d := by
    simpa only [tetrahedron_swap_middle b c d a, r₁] using tetrahedron_first_edge b d c a (det_swap_middle_ne h₁)
  have hBA := exposedIncident_reverse hAB
  have hCB := exposedIncident_reverse hBC
  have hDC := exposedIncident_reverse hCD
  have hAD := exposedIncident_reverse hDA
  have hCA := exposedIncident_reverse hAC
  have hDB := exposedIncident_reverse hBD
  change ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ExposedIncident S x y
  intro x hx y hy hNe
  simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    first | exact (hNe rfl).elim | assumption

end ConvexLean.AreaEnvelope

namespace ConvexLean.AreaBuckets

open AreaEnvelope (Lift ExposedIncident liftDet ConeGenerated)
open Cost (Counted)
open scoped Classical BigOperators

private theorem liftedSites_tetrahedron (a b c d : Write) :
    liftedSites [a, b, c, d] = {a.lift, b.lift, c.lift, d.lift} := by
  ext z
  simp only [liftedSites, Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil, or_false,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨w, rfl | rfl | rfl | rfl, h⟩ <;> simp [← h]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨a, Or.inl rfl, rfl⟩
    · exact ⟨b, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨c, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    · exact ⟨d, Or.inr (Or.inr (Or.inr rfl)), rfl⟩

def prepareTetrahedron (a b c d : Write) (h : liftDet a.lift b.lift c.lift d.lift ≠ 0) :
    Counted (HullIncidence [a, b, c, d]) :=
  let sites : Finset Lift := {a.lift, b.lift, c.lift, d.lift}
  ⟨{ vertices := [a, b, c, d]
     fromInput := fun _ hw => hw
     extremes := by rw [liftedSites_tetrahedron, AreaEnvelope.tetrahedron_extremes _ _ _ _ h]
     incident := fun w => sites.erase w.lift
     incidentSites := by
       intro w hw v hv
       have hMem := Finset.mem_erase.mp hv
       rw [liftedSites_tetrahedron]
       exact ⟨by simpa only [sites, Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
         Set.mem_singleton_iff] using hMem.2, hMem.1⟩
     incidentComplete := by
       intro w hw v hv hNe _
       rw [liftedSites_tetrahedron] at hv
       exact Finset.mem_erase.mpr ⟨hNe, by simpa only [sites, Finset.mem_insert,
         Finset.mem_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] using hv⟩ }, 52⟩

theorem prepareTetrahedron_incident_exposed (a b c d : Write) (h : liftDet a.lift b.lift c.lift d.lift ≠ 0)
    {w : Write} (hw : w ∈ (prepareTetrahedron a b c d h).out.vertices)
    {v : Lift} (hv : v ∈ (prepareTetrahedron a b c d h).out.incident w) :
    ExposedIncident (liftedSites [a, b, c, d]) w.lift v := by
  let hull := (prepareTetrahedron a b c d h).out
  have hW : w.lift ∈ liftedSites [a,b,c,d] := ⟨w, hull.fromInput w hw, rfl⟩
  have hV := hull.incidentSites w hw hv
  rw [liftedSites_tetrahedron] at hW hV ⊢
  exact AreaEnvelope.tetrahedron_edges _ _ _ _ h w.lift hW v hV.1 (Ne.symm hV.2)

theorem prepareTetrahedron_steps (a b c d : Write) (h : liftDet a.lift b.lift c.lift d.lift ≠ 0) :
    (prepareTetrahedron a b c d h).steps = 52 := rfl

private theorem coneGenerated_all_other_sites {S : Set Lift} {u : Lift} {row : Finset Lift}
    (hAll : ∀ v ∈ S, v ≠ u → v ∈ row) : ConeGenerated S u row := by
  intro v hv
  by_cases hEq : v = u
  · subst v
    exact ⟨fun _ => 0, fun _ _ => le_rfl, by simp⟩
  · let factor (z : Lift) : ℝ := if z = v then 1 else 0
    refine ⟨factor, ?_, ?_⟩
    · intro z hz
      by_cases hNe : z = v <;> simp [factor, hNe]
    · rw [Finset.sum_eq_single v]
      · simp [factor]
      · intro z hz hNe
        simp [factor, hNe]
      · intro hMissing
        exact (hMissing (hAll v hv hEq)).elim

def prepareTetrahedronLiftHull (a b c d : Write) (h : liftDet a.lift b.lift c.lift d.lift ≠ 0) :
    Counted (LiftHull [a, b, c, d]) :=
  let prepared := prepareTetrahedron a b c d h
  let hull := prepared.out
  ⟨{ vertices := hull.vertices
     fromInput := hull.fromInput
     incident := hull.incident
     incidentSites := fun w hw => (hull.incidentSites w hw).trans Set.sdiff_subset
     cone := by
       intro w hw
       apply coneGenerated_all_other_sites
       intro z hz hNe
       apply hull.incidentComplete w hw z hz hNe
       have hwSite : w.lift ∈ liftedSites [a, b, c, d] := ⟨w, hull.fromInput w hw, rfl⟩
       rw [liftedSites_tetrahedron] at hwSite hz ⊢
       exact AreaEnvelope.tetrahedron_edges _ _ _ _ h w.lift hwSite z hz (Ne.symm hNe) }, prepared.steps⟩

theorem prepareTetrahedronLiftHull_steps (a b c d : Write) (h : liftDet a.lift b.lift c.lift d.lift ≠ 0) :
    (prepareTetrahedronLiftHull a b c d h).steps = 52 := rfl

end ConvexLean.AreaBuckets
