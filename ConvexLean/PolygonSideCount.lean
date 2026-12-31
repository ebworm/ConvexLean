import ConvexLean.PolygonVisibilityTest
import ConvexLean.PilotCount

/-! A simple straight-line boundary has only linearly many sides.
    The bound also covers unordered side input. -/
noncomputable section
namespace ConvexLean.PolygonVisibility

open VisibilityTest

variable {n : ℕ} {P : Input n} {R : Set Point}

private def rightSide (P : Input n) (e : Fin n × Fin n) : Fin n × Fin n :=
  if (P.pt e.1).1 < (P.pt e.2).1 then e else e.swap

private theorem rightSide_open (P : Input n) (e : Fin n × Fin n) :
    openSegment ℝ (P.pt (rightSide P e).1) (P.pt (rightSide P e).2) =
      openSegment ℝ (P.pt e.1) (P.pt e.2) := by
  unfold rightSide
  split
  · rfl
  · exact openSegment_symm _ _ _

private theorem rightSide_lt (hx : Function.Injective fun v => (P.pt v).1)
    {e : Fin n × Fin n} (he : e.1 ≠ e.2) :
    (P.pt (rightSide P e).1).1 < (P.pt (rightSide P e).2).1 := by
  unfold rightSide
  split
  · assumption
  · rename_i h
    exact lt_of_le_of_ne (le_of_not_gt h) (fun heq => he (hx heq.symm))

private theorem point_on_height {a b : Point} {x : ℝ} (ha : a.1 < x) (hb : x < b.1) :
    (x,height a b x) ∈ openSegment ℝ a b := by
  let s := (x-a.1)/(b.1-a.1)
  let r := 1-s
  have hD := sub_pos.mpr (ha.trans hb)
  have hs : 0 < s := div_pos (sub_pos.mpr ha) hD
  have hr : 0 < r := sub_pos.mpr ((div_lt_one hD).mpr (by linarith))
  have hSum : r+s = 1 := by simp [r]
  refine ⟨r,s,hr,hs,hSum,Prod.ext ?_ ?_⟩
  · change r*a.1+s*b.1 = x
    dsimp [r,s]
    field_simp [hD.ne']
    ring
  · change r*a.2+s*b.2 = height a b x
    unfold height slope
    dsimp [r,s]
    field_simp [hD.ne']
    ring

theorem PolygonSides.card_le_three_mul (S : PolygonSides P R)
    (hx : Function.Injective fun v => (P.pt v).1) (hGP : Projection.GeneralPosition P) :
    S.sides.card ≤ 3*n := by
  let E := S.sides.image (rightSide P)
  have hInj : Set.InjOn (rightSide P) (S.sides : Set (Fin n × Fin n)) := by
    intro e he f hf hEq
    let x := (1/2 : ℝ) • (P.pt e.1)+(1/2 : ℝ) • (P.pt e.2)
    have hX : x ∈ openSegment ℝ (P.pt e.1) (P.pt e.2) :=
      ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
    have hY : x ∈ openSegment ℝ (P.pt f.1) (P.pt f.2) := by
      rw [← rightSide_open P f,← hEq,rightSide_open]
      exact hX
    exact S.uniqueSide e he f hf x (openSegment_nonvertex hGP (S.distinctEndpoints e he) hX)
      (openSegment_subset_segment _ _ _ hX) (openSegment_subset_segment _ _ _ hY)
  have hRight : ∀ e ∈ E, (P.pt e.1).1 < (P.pt e.2).1 := by
    intro e he
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
    exact rightSide_lt hx (S.distinctEndpoints f hf)
  have hNo : Pilot.NoCrossing P E := by
    intro e he f hf hDiff x hea heb hfa hfb hEq
    obtain ⟨e',he',rfl⟩ := Finset.mem_image.mp he
    obtain ⟨f',hf',rfl⟩ := Finset.mem_image.mp hf
    let z := (x,height (P.pt (rightSide P e').1) (P.pt (rightSide P e').2) x)
    have hz₁ : z ∈ openSegment ℝ (P.pt e'.1) (P.pt e'.2) := by
      rw [← rightSide_open P e']
      exact point_on_height hea heb
    have hz₂ : z ∈ openSegment ℝ (P.pt f'.1) (P.pt f'.2) := by
      rw [← rightSide_open P f']
      exact (show z = (x,height (P.pt (rightSide P f').1) (P.pt (rightSide P f').2) x) from
        Prod.ext rfl hEq).symm ▸ point_on_height hfa hfb
    have heq := S.uniqueSide e' he' f' hf' z
      (openSegment_nonvertex hGP (S.distinctEndpoints e' he') hz₁)
      (openSegment_subset_segment _ _ _ hz₁) (openSegment_subset_segment _ _ _ hz₂)
    exact hDiff (congrArg (rightSide P) heq)
  have hCard : E.card = S.sides.card := Finset.card_image_of_injOn hInj
  exact hCard ▸ Pilot.edge_card_le_three_mul P E hx hRight hNo

end ConvexLean.PolygonVisibility
end
