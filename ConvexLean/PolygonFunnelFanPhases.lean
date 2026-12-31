import ConvexLean.PolygonFunnelFanStartKey
import ConvexLean.PolygonFunnelFanBefore

/-! One sufficiently short positive displacement realizes every
symbolic comparison of the rays on either side of a batch. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

private theorem side_classes_inner {e : Fin n × Fin n} {u v : Fin n}
    (hEnd : u = e.1 ∨ u = e.2 ∨ v = e.1 ∨ v = e.2) :
    ¬ (sideEndpointClass e u = 1 ∧ sideEndpointClass e v = 1) := by
  have hEndpoint (w : Fin n) (hw : w = e.1 ∨ w = e.2) : sideEndpointClass e w ≠ 1 := by
    by_cases he : w = e.2
    · simp [sideEndpointClass,he]
    · simp only [sideEndpointClass,ite_eq_right he,ite_eq_left (hw.resolve_right he)]
      decide
  intro ⟨hu,hv⟩
  rcases hEnd with he | he | he | he
  · exact hEndpoint u (Or.inl he) hu
  · exact hEndpoint u (Or.inr he) hu
  · exact hEndpoint v (Or.inl he) hv
  · exact hEndpoint v (Or.inr he) hv

theorem symbolicFanComparisons_realize (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun w => (P.pt w).1) {e : Fin n × Fin n} (hE : e.1 ≠ e.2)
    {u v : Fin n} (hUH : 0 ≤ orient (P.pt e.1) (P.pt e.2) (P.pt u))
    (hVH : 0 ≤ orient (P.pt e.1) (P.pt e.2) (P.pt v)) {t : ℝ} (hLo : 0 < t) (hHi : t < 1) :
    ∃ ε > 0, ∀ d, 0 < d → d < ε →
      ((movingFanComparisonBefore P e t u v).out = true ↔
        visibleFanDirectionKey P e (sideParameterPoint (P.pt e.1) (P.pt e.2) (t-d)) u <
          visibleFanDirectionKey P e (sideParameterPoint (P.pt e.1) (P.pt e.2) (t-d)) v) ∧
      ((movingFanComparison P e t u v).out = true ↔
        visibleFanDirectionKey P e (sideParameterPoint (P.pt e.1) (P.pt e.2) (t+d)) u <
          visibleFanDirectionKey P e (sideParameterPoint (P.pt e.1) (P.pt e.2) (t+d)) v) := by
  by_cases hEnd : u = e.1 ∨ u = e.2 ∨ v = e.1 ∨ v = e.2
  · have hInner := side_classes_inner hEnd
    have hEqual : movingFanComparisonBefore P e t u v = movingFanComparison P e t u v := by
      simp only [movingFanComparisonBefore,movingFanComparison,ite_eq_right hInner]
    refine ⟨1,zero_lt_one,fun d _ _ => ⟨?_,endpoint_fan_comparison hE hEnd t _⟩⟩
    rw [hEqual]
    exact endpoint_fan_comparison hE hEnd t _
  · push Not at hEnd
    have hU := lt_of_le_of_ne hUH (hGP e.1 e.2 u hE hEnd.1.symm hEnd.2.1.symm).symm
    have hV := lt_of_le_of_ne hVH (hGP e.1 e.2 v hE hEnd.2.2.1.symm hEnd.2.2.2.symm).symm
    obtain ⟨a,ha,hBefore⟩ := movingFanComparisonBefore_inner_verified hGP hX hE ⟨hEnd.1,hEnd.2.1⟩
      ⟨hEnd.2.2.1,hEnd.2.2.2⟩ hU hV hLo hHi.le
    obtain ⟨b,hb,hAfter⟩ := movingFanComparison_inner_verified hGP hX hE ⟨hEnd.1,hEnd.2.1⟩
      ⟨hEnd.2.2.1,hEnd.2.2.2⟩ hU hV hLo.le hHi
    exact ⟨min a b,lt_min ha hb,fun d hd hD =>
      ⟨hBefore d hd (hD.trans_le (min_le_left _ _)),hAfter d hd (hD.trans_le (min_le_right _ _))⟩⟩

theorem exists_finite_positive_neighborhood {α : Type*} [DecidableEq α] (items : Finset α) (p : α → ℝ → Prop)
    (h : ∀ a ∈ items, ∃ ε > 0, ∀ d, 0 < d → d < ε → p a d) :
    ∃ ε > 0, ∀ d, 0 < d → d < ε → ∀ a ∈ items, p a d := by
  induction items using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert a items hFresh ih =>
    obtain ⟨ε,hε,hLocal⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨δ,hδ,hRest⟩ := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    refine ⟨min ε δ,lt_min hε hδ,?_⟩
    intro d hd hD b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact hLocal d hd (hD.trans_le (min_le_left _ _))
    · exact hRest d hd (hD.trans_le (min_le_right _ _)) b hb

theorem visibleFanDirectionKey_ne_off_event {u v : Fin n} (U : RootPaths P R u) (V : RootPaths P R v)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun w => (P.pt w).1) {e : Fin n × Fin n} (he : e ∈ S.sides)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hNe : u ≠ v)
    (hU : Sees R (P.pt u) (boundarySidePoint P e t)) (hV : Sees R (P.pt v) (boundarySidePoint P e t))
    (hNoU : ¬ U.BoundaryVisibilityEvent (boundarySidePoint P e t))
    (hNoV : ¬ V.BoundaryVisibilityEvent (boundarySidePoint P e t)) :
    visibleFanDirectionKey P e (boundarySidePoint P e t) u ≠ visibleFanDirectionKey P e (boundarySidePoint P e t) v := by
  intro hEqual
  have hE := S.distinctEndpoints e he
  have hClass := congrArg (fun x : ℕ ×ₗ ℝ => (ofLex x).1) hEqual
  change sideEndpointClass e u = sideEndpointClass e v at hClass
  by_cases hu₁ : u = e.1
  · subst u
    by_cases hv : v = e.2
    · simp [sideEndpointClass,hv,hE] at hClass
    · by_cases hv' : v = e.1
      · exact hNe hv'.symm
      · simp [sideEndpointClass,hv,hv',hE] at hClass
  by_cases hu₂ : u = e.2
  · subst u
    by_cases hv : v = e.2
    · exact hNe hv.symm
    · by_cases hv' : v = e.1 <;> simp [sideEndpointClass,hv,hv',hE] at hClass
  by_cases hv₁ : v = e.1
  · simp [sideEndpointClass,hu₁,hu₂,hv₁,hE] at hClass
  by_cases hv₂ : v = e.2
  · simp [sideEndpointClass,hu₁,hu₂,hv₂] at hClass
  let x := boundarySidePoint P e t
  have hOpen : x ∈ openSegment ℝ (P.pt e.1) (P.pt e.2) :=
    ⟨1-t,t,sub_pos.mpr ht.2,ht.1,by ring,rfl⟩
  have hSeenU : Sees R x (P.pt u) := by rw [Sees,segment_symm]; exact hU
  have hSeenV : Sees R x (P.pt v) := by rw [Sees,segment_symm]; exact hV
  have hHeightU := side_visible_vertex_has_positive_height S hLeft hGP he hOpen hSeenU hu₁ hu₂
  have hHeightV := side_visible_vertex_has_positive_height S hLeft hGP he hOpen hSeenV hv₁ hv₂
  have hLine := segment_collinear (openSegment_subset_segment ℝ _ _ hOpen)
  have hDX : (P.pt e.2).1 ≠ (P.pt e.1).1 := fun he => hE (hX he).symm
  have hNotU : ¬ 0 < orient x (P.pt u) (P.pt v) := fun h =>
    ((inner_fan_key_lt_iff hDX hLine ⟨hu₁,hu₂⟩ ⟨hv₁,hv₂⟩ hHeightU hHeightV).mpr h).ne hEqual
  have hNotV : ¬ 0 < orient x (P.pt v) (P.pt u) := fun h =>
    ((inner_fan_key_lt_iff hDX hLine ⟨hv₁,hv₂⟩ ⟨hu₁,hu₂⟩ hHeightV hHeightU).mpr h).ne hEqual.symm
  rw [orient_swap_last] at hNotV
  have hZero : orient x (P.pt u) (P.pt v) = 0 := le_antisymm (le_of_not_gt hNotU) (by linarith)
  exact (two_visible_directions_align_only_at_event U V S hLeft hGP hX hNe he ht ⟨hu₁,hu₂⟩ ⟨hv₁,hv₂⟩
    hU hV hZero).elim hNoU hNoV

end

end ConvexLean.PolygonVisibility.ParentJournal
