import ConvexLean.PolygonFunnelFanBuild

/-! At the start of a side, general position makes every comparison
between distinct nonendpoint rays strict already at the vertex. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

noncomputable section

variable {n : ℕ} {P : Input n}

theorem endpoint_fan_comparison {e : Fin n × Fin n} {u v : Fin n} (hE : e.1 ≠ e.2)
    (hCase : u = e.1 ∨ u = e.2 ∨ v = e.1 ∨ v = e.2) (t : ℝ) (x : Point) :
    (movingFanComparison P e t u v).out = true ↔ visibleFanDirectionKey P e x u < visibleFanDirectionKey P e x v := by
  rcases hCase with rfl | rfl | rfl | rfl
  · by_cases hV₁ : v = e.1
    · simp [hV₁,movingFanComparison,visibleFanDirectionKey,sideEndpointClass,hE,Prod.Lex.toLex_lt_toLex]
    · by_cases hV₂ : v = e.2 <;>
        simp [hV₁,hV₂,movingFanComparison,visibleFanDirectionKey,sideEndpointClass,hE,Prod.Lex.toLex_lt_toLex]
  · by_cases hV₂ : v = e.2
    · simp [hV₂,movingFanComparison,visibleFanDirectionKey,sideEndpointClass,Prod.Lex.toLex_lt_toLex]
    · by_cases hV₁ : v = e.1 <;>
        simp [hV₁,hV₂,movingFanComparison,visibleFanDirectionKey,sideEndpointClass,hE,Prod.Lex.toLex_lt_toLex]
  · by_cases hU₁ : u = e.1
    · simp [hU₁,movingFanComparison,visibleFanDirectionKey,sideEndpointClass,hE,Prod.Lex.toLex_lt_toLex]
    · by_cases hU₂ : u = e.2 <;>
        simp [hU₁,hU₂,movingFanComparison,visibleFanDirectionKey,sideEndpointClass,hE,Prod.Lex.toLex_lt_toLex]
  · by_cases hU₂ : u = e.2
    · simp [hU₂,movingFanComparison,visibleFanDirectionKey,sideEndpointClass,Prod.Lex.toLex_lt_toLex]
    · by_cases hU₁ : u = e.1 <;>
        simp [hU₁,hU₂,movingFanComparison,visibleFanDirectionKey,sideEndpointClass,hE,Prod.Lex.toLex_lt_toLex]

theorem movingFanComparison_at_start_verified (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun v => (P.pt v).1) {e : Fin n × Fin n} (hE : e.1 ≠ e.2) {u v : Fin n}
    (hU : 0 ≤ orient (P.pt e.1) (P.pt e.2) (P.pt u))
    (hV : 0 ≤ orient (P.pt e.1) (P.pt e.2) (P.pt v)) :
    (movingFanComparison P e 0 u v).out = true ↔
      visibleFanDirectionKey P e (P.pt e.1) u < visibleFanDirectionKey P e (P.pt e.1) v := by
  by_cases hEnd : u = e.1 ∨ u = e.2 ∨ v = e.1 ∨ v = e.2
  · exact endpoint_fan_comparison hE hEnd 0 _
  have hEnd' : u ≠ e.1 ∧ u ≠ e.2 ∧ v ≠ e.1 ∧ v ≠ e.2 := by push_neg at hEnd; exact hEnd
  obtain ⟨hu₁,hu₂,hv₁,hv₂⟩ := hEnd'
  by_cases hEq : u = v
  · subst v
    simp [movingFanComparison,sideEndpointClass,hu₁,hu₂,orient,mul_comm]
  have hU' := lt_of_le_of_ne hU (hGP _ _ _ hE hu₁.symm hu₂.symm).symm
  have hV' := lt_of_le_of_ne hV (hGP _ _ _ hE hv₁.symm hv₂.symm).symm
  have hDx : (P.pt e.2).1 ≠ (P.pt e.1).1 := fun h => hE (hX h).symm
  rw [inner_fan_key_lt_iff hDx (by simp [orient]) ⟨hu₁,hu₂⟩ ⟨hv₁,hv₂⟩ hU' hV']
  have hTurn := hGP e.1 u v hu₁.symm hv₁.symm hEq
  simp [movingFanComparison,sideEndpointClass,hu₁,hu₂,hv₁,hv₂,sideParameterPoint,hTurn]

theorem visibleFanDirectionKey_at_start_ne (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun v => (P.pt v).1) {e : Fin n × Fin n} (hE : e.1 ≠ e.2) {u v : Fin n}
    (hU : 0 ≤ orient (P.pt e.1) (P.pt e.2) (P.pt u))
    (hV : 0 ≤ orient (P.pt e.1) (P.pt e.2) (P.pt v)) (hNe : u ≠ v) :
    visibleFanDirectionKey P e (P.pt e.1) u ≠ visibleFanDirectionKey P e (P.pt e.1) v := by
  intro hEq
  have hClass : sideEndpointClass e u = sideEndpointClass e v := by
    exact congrArg (fun k : ℕ ×ₗ ℝ => (ofLex k).1) hEq
  have hU₁ : u ≠ e.1 := by
    intro he
    subst u
    have hv₁ : v ≠ e.1 := hNe.symm
    by_cases hv₂ : v = e.2 <;> simp [sideEndpointClass,hE,hv₁,hv₂] at hClass
  have hU₂ : u ≠ e.2 := by
    intro he
    subst u
    have hv₂ : v ≠ e.2 := hNe.symm
    by_cases hv₁ : v = e.1 <;> simp [sideEndpointClass,hE,hv₁,hv₂] at hClass
  have hV₁ : v ≠ e.1 := by
    intro he
    simp [sideEndpointClass,he,hE,hU₁,hU₂] at hClass
  have hV₂ : v ≠ e.2 := by
    intro he
    simp [sideEndpointClass,he,hU₁,hU₂] at hClass
  have hU' := lt_of_le_of_ne hU (hGP _ _ _ hE hU₁.symm hU₂.symm).symm
  have hV' := lt_of_le_of_ne hV (hGP _ _ _ hE hV₁.symm hV₂.symm).symm
  have hDx : (P.pt e.2).1 ≠ (P.pt e.1).1 := fun h => hE (hX h).symm
  have hLine : orient (P.pt e.1) (P.pt e.2) (P.pt e.1) = 0 := by simp [orient]
  rcases lt_or_gt_of_ne (hGP e.1 u v hU₁.symm hV₁.symm hNe) with hNeg | hPos
  · have hPos' : 0 < orient (P.pt e.1) (P.pt v) (P.pt u) := by rw [orient_swap_last]; exact neg_pos.mpr hNeg
    exact ((inner_fan_key_lt_iff hDx hLine ⟨hV₁,hV₂⟩ ⟨hU₁,hU₂⟩ hV' hU').mpr hPos').ne hEq.symm
  · exact ((inner_fan_key_lt_iff hDx hLine ⟨hU₁,hU₂⟩ ⟨hV₁,hV₂⟩ hU' hV').mpr hPos).ne hEq

end

end ConvexLean.PolygonVisibility.ParentJournal
