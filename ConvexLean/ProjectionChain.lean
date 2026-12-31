import ConvexLean.ProjectionPolygon
import ConvexLean.Turns
import Mathlib.Data.List.Chain

/-! Strict consecutive slope growth is the projected-chain form of
    Lemma 3.1(1). -/
noncomputable section
namespace ConvexLean.Projection

open scoped List

variable {n : ℕ} {P : Input n} {p : Fin n}

/-- Extend projected rightward coordinates to an injective coordinate map on
    the original index type so that the existing trail lemmas apply unchanged.
    The unused vertices have nonpositive projected height. -/
private def extendPoint (P : Input n) (p i : Fin n) : Point :=
  if (P.pt p).1 < (P.pt i).1 then project (P.pt p) (P.pt i)
  else ((P.pt i).2, dx (P.pt p) (P.pt i))

private theorem extendPoint_injective (P : Input n) (p : Fin n) :
    Function.Injective (extendPoint P p) := by
  intro a b he
  by_cases ha : (P.pt p).1 < (P.pt a).1 <;> by_cases hb : (P.pt p).1 < (P.pt b).1
  · exact P.distinct (project_injective ha hb (by simpa [extendPoint, ha, hb] using he))
  · have hp : 0 < (project (P.pt p) (P.pt a)).2 := div_pos one_pos (sub_pos.mpr ha)
    have hn : dx (P.pt p) (P.pt b) ≤ 0 := sub_nonpos.mpr (le_of_not_gt hb)
    have hZ : (project (P.pt p) (P.pt a)).2 = dx (P.pt p) (P.pt b) := by
      simpa [extendPoint, ha, hb] using congrArg Prod.snd he
    exact False.elim (hp.not_ge (hZ.symm ▸ hn))
  · have hp : 0 < (project (P.pt p) (P.pt b)).2 := div_pos one_pos (sub_pos.mpr hb)
    have hn : dx (P.pt p) (P.pt a) ≤ 0 := sub_nonpos.mpr (le_of_not_gt ha)
    have hZ : dx (P.pt p) (P.pt a) = (project (P.pt p) (P.pt b)).2 := by
      simpa [extendPoint, ha, hb] using congrArg Prod.snd he
    exact False.elim (hp.not_ge (hZ ▸ hn))
  · have hX : dx (P.pt p) (P.pt a) = dx (P.pt p) (P.pt b) := by
      simpa [extendPoint, ha, hb] using congrArg Prod.snd he
    have hY : (P.pt a).2 = (P.pt b).2 := by
      simpa [extendPoint, ha, hb] using congrArg Prod.fst he
    change (P.pt a).1 - (P.pt p).1 = (P.pt b).1 - (P.pt p).1 at hX
    exact P.distinct (Prod.ext (by linarith) hY)

private def extendInput (P : Input n) (p : Fin n) : Input n :=
  ⟨extendPoint P p, extendPoint_injective P p⟩

@[simp] private theorem extendInput_right (q : RightVertex P p) :
    (extendInput P p).pt q.val = terrainPoint P p q := by
  simp [extendInput, extendPoint, q.property, terrainPoint]

private theorem projected_sorted {qs : List (RightVertex P p)} (h : Angular qs) :
    XSorted (extendInput P p) (indices qs) := by
  unfold XSorted indices
  rw [List.pairwise_map]
  simpa only [Angular, extendInput_right] using h

private theorem projected_ccw_iff {qs : List (RightVertex P p)} :
    ProjectedCCW qs ↔ CCW (extendInput P p) (indices qs) := by
  constructor
  · intro h a b c hSub
    obtain ⟨u, v, w, hu, hv, hw, hTrip⟩ := lift_triple hSub
    subst a b c
    simpa only [extendInput_right] using h u v w hTrip
  · intro h u v w hs
    simpa only [extendInput_right] using h u v w (hs.map Subtype.val)

private theorem map_trail {α β : Type} (f : α → β) (a : α) (as : List α) :
    (trail a as).map (fun e => (f e.1, f e.2)) = trail (f a) (as.map f) := by
  induction as generalizing a with
  | nil => rfl
  | cons b bs ih => simp [trail, ih]

def projectedEdgeSlope (P : Input n) (p : Fin n) (e : Scan.Edge (RightVertex P p)) : ℝ :=
  slope (terrainPoint P p e.1) (terrainPoint P p e.2)

/-- The slopes of successive edges of the projected terrain word increase
    strictly. -/
def IncreasingChain (qs : List (RightVertex P p)) : Prop :=
  match qs with
  | [] => True
  | a :: as => (trail a as).IsChain (fun e f => projectedEdgeSlope P p e < projectedEdgeSlope P p f)

theorem projected_ccw_iff_increasing {qs : List (RightVertex P p)} (hAng : Angular qs) :
    ProjectedCCW qs ↔ IncreasingChain qs := by
  cases qs with
  | nil =>
    refine ⟨fun _ => trivial, ?_⟩
    intro _ a b c h
    have hl := h.length_le
    simp at hl
  | cons a as =>
    have hx := projected_sorted hAng
    let : IsTrans (Scan.Edge (RightVertex P p))
        (fun e f => projectedEdgeSlope P p e < projectedEdgeSlope P p f) :=
      ⟨fun _ _ _ h₁ h₂ => h₁.trans h₂⟩
    have hTrail : (trail a as).Pairwise (fun e f => projectedEdgeSlope P p e < projectedEdgeSlope P p f) ↔
        (trail a.val (indices as)).Pairwise (fun e f => Directions.edgeSlope (extendInput P p) e <
          Directions.edgeSlope (extendInput P p) f) := by
      rw [← map_trail Subtype.val a as, List.pairwise_map]
      simp only [projectedEdgeSlope, Directions.edgeSlope, extendInput_right]
    rw [projected_ccw_iff, IncreasingChain, List.isChain_iff_pairwise, hTrail]
    exact ⟨trail_of_ccw hx, ccw_of_trail hx⟩

/-- Lemma 3.1(1): a sorted list of rightward vertices gives a counterclockwise
    convex polygon with its anchor exactly when the projected slopes increase. -/
theorem anchored_convex_ccw_iff_increasing {qs : List (RightVertex P p)}
    (hAng : Angular qs) (hlen : 2 ≤ qs.length) :
    (CCW P (p :: indices qs) ∧ InConvexPosition (pts P (p :: indices qs).toFinset)) ↔
      IncreasingChain qs := by
  have hCCW := (anchored_ccw_iff_projected_ccw hAng).trans (projected_ccw_iff_increasing hAng)
  refine ⟨fun h => hCCW.mp h.1, fun h => ⟨hCCW.mpr h, ?_⟩⟩
  exact position_of_ccw (hCCW.mpr h) (by simpa using Nat.succ_le_succ hlen)

end ConvexLean.Projection

