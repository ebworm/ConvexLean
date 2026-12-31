import ConvexLean.PolygonShear
import ConvexLean.VisibilityDeltaReports

/-! Count each unordered visible pair once, including vertical edges of the original input. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

def originalVisiblePairs (P : Input n) (R : Set Point) : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun e => e.1 < e.2 ∧ Sees R (P.pt e.1) (P.pt e.2)

private theorem sees_reverse {R : Set Point} {a b : Point} : Sees R a b ↔ Sees R b a := by
  rw [Sees, Sees, segment_symm]

theorem visibleEdges_sheared_card (P : Input n) (R : Set Point) :
    (visibleEdges (sheared P) (shear (shearCoefficient P) '' R)).card = (originalVisiblePairs P R).card := by
  classical
  let x (i : Fin n) := ((sheared P).pt i).1
  let forward (e : Fin n × Fin n) := if e.1 < e.2 then e else e.swap
  let backward (e : Fin n × Fin n) := if x e.1 < x e.2 then e else e.swap
  have hShear (a b : Fin n) :
      Sees (shear (shearCoefficient P) '' R) ((sheared P).pt a) ((sheared P).pt b) ↔ Sees R (P.pt a) (P.pt b) :=
    sees_shear_iff _ _ _
  have hFrom (e : Fin n × Fin n) (he : e ∈ visibleEdges (sheared P) (shear (shearCoefficient P) '' R)) :
      forward e ∈ originalVisiblePairs P R := by
    have ⟨hx, hSee⟩ : x e.1 < x e.2 ∧ Sees R (P.pt e.1) (P.pt e.2) := by
      simpa only [visibleEdges, Finset.mem_filter, Finset.mem_univ, true_and, hShear] using he
    have hNe : e.1 ≠ e.2 := fun he => (lt_irrefl _) (he ▸ hx)
    by_cases h : e.1 < e.2
    · simp [forward, h, originalVisiblePairs, hSee]
    · have hRev : e.2 < e.1 := lt_of_le_of_ne (le_of_not_gt h) hNe.symm
      simp [forward, h, originalVisiblePairs, hRev, sees_reverse.mp hSee]
  have hTo (e : Fin n × Fin n) (he : e ∈ originalVisiblePairs P R) :
      backward e ∈ visibleEdges (sheared P) (shear (shearCoefficient P) '' R) := by
    have ⟨hLabel, hSee⟩ : e.1 < e.2 ∧ Sees R (P.pt e.1) (P.pt e.2) := by simpa [originalVisiblePairs] using he
    have hNe : x e.1 ≠ x e.2 := fun h => hLabel.ne (sheared_x_injective P h)
    by_cases h : x e.1 < x e.2
    · simp [backward, h, visibleEdges, hShear, hSee, x] at ⊢
    · have hRev : x e.2 < x e.1 := lt_of_le_of_ne (le_of_not_gt h) hNe.symm
      simp only [backward, ite_eq_right h, visibleEdges, Finset.mem_filter, Finset.mem_univ, true_and,
        Prod.fst_swap, Prod.snd_swap, hShear]
      exact ⟨hRev, sees_reverse.mp hSee⟩
  refine Finset.card_bij' (fun e _ => forward e) (fun e _ => backward e) hFrom hTo ?_ ?_
  · intro e he
    have hx : x e.1 < x e.2 := (Finset.mem_filter.mp he).2.1
    by_cases h : e.1 < e.2
    · simp [forward, backward, h, hx]
    · have hn : ¬ x e.2 < x e.1 := not_lt_of_ge hx.le
      simp [forward, backward, h, hn]
  · intro e he
    have hLabel : e.1 < e.2 := (Finset.mem_filter.mp he).2.1
    by_cases h : x e.1 < x e.2
    · simp [forward, backward, h, hLabel]
    · have hn : ¬ e.2 < e.1 := not_lt_of_ge hLabel.le
      simp [forward, backward, h, hn]

end
end ConvexLean.PolygonVisibility.ParentJournal
