import ConvexLean.OrdinaryContracted
import ConvexLean.CutDAGAdapter

/-! Interpret the strict-slope state language as canonical convex polygons. -/

namespace ConvexLean.OrdinaryDAG

open Projection
open RaySearch (Terrain)
open CutDAGAdapter (terrainIndex terrainIndex_lt)

variable {n : ℕ}

private theorem continue_iff_chains (T : Terrain (Fin n)) (u v : Fin n) (ws : List (Fin n)) :
    Continue T u v ws ↔
      (v :: ws).IsChain (· < ·) ∧
        ((u, v) :: trail v ws).IsChain (fun e f => key T e.1 e.2 < key T f.1 f.2) := by
  induction ws generalizing u v with
  | nil => simp [Continue, trail]
  | cons w ws ih =>
    simp only [Continue, trail, List.isChain_cons_cons, ih v w]
    tauto

private theorem trail_map {A B : Type} (f : A → B) (u : A) (xs : List A) :
    trail (f u) (xs.map f) = (trail u xs).map (fun e => (f e.1, f e.2)) := by
  induction xs generalizing u with
  | nil => rfl
  | cons v xs ih => simp [trail, ih]

noncomputable def orderedTerrain (P : Input n) (p : Fin n) (hGP : GeneralPosition P) :
    Terrain (Fin (Nat.card (RightVertex P p))) :=
  ⟨fun i => terrainPoint P p (terrainIndex P p hGP i), fun _ _ hi => (terrainIndex_lt P p hGP).mpr hi⟩

theorem word_polygon (P : Input n) (p : Fin n) (hGP : GeneralPosition P)
    (w : List (Fin (Nat.card (RightVertex P p)))) :
    let vs := w.map (terrainIndex P p hGP)
    Word (orderedTerrain P p hGP) w ↔ 2 ≤ vs.length ∧ CCW P (p :: indices vs) ∧
      InConvexPosition (pts P (p :: indices vs).toFinset) := by
  let T := orderedTerrain P p hGP
  let get := terrainIndex P p hGP
  cases w with
  | nil => simp [Word]
  | cons a w =>
    cases w with
    | nil => simp [Word]
    | cons b ws =>
      let vs := (a :: b :: ws).map get
      have hLen : 2 ≤ vs.length := by simp [vs] <;> omega
      have hAng : Angular vs ↔ (a :: b :: ws).IsChain (· < ·) := by
        unfold Angular vs
        rw [List.pairwise_map, List.isChain_iff_pairwise]
        exact ⟨fun h => h.imp (fun hh => (terrainIndex_lt P p hGP).mp hh),
          fun h => h.imp (fun hh => (terrainIndex_lt P p hGP).mpr hh)⟩
      have hInc : IncreasingChain vs ↔
          ((a, b) :: trail b ws).IsChain (fun e f => key T e.1 e.2 < key T f.1 f.2) := by
        change (trail (get a) ((b :: ws).map get)).IsChain
          (fun e f => projectedEdgeSlope P p e < projectedEdgeSlope P p f) ↔ _
        rw [trail_map, List.isChain_map]
        rfl
      have hWord : Word T (a :: b :: ws) ↔ Angular vs ∧ IncreasingChain vs := by
        rw [hAng, hInc, Word, continue_iff_chains, List.isChain_cons_cons]
        tauto
      change Word T (a :: b :: ws) ↔ 2 ≤ vs.length ∧ CCW P (p :: indices vs) ∧
        InConvexPosition (pts P (p :: indices vs).toFinset)
      constructor
      · intro h
        obtain ⟨ha, hi⟩ := hWord.mp h
        exact ⟨hLen, (anchored_convex_ccw_iff_increasing ha hLen).mpr hi⟩
      · rintro ⟨hl, hCcw, hPos⟩
        have ha := angular_of_anchored_ccw hCcw
        exact hWord.mpr ⟨ha, (anchored_convex_ccw_iff_increasing ha hl).mp ⟨hCcw, hPos⟩⟩

theorem contracted_polygon (P : Input n) (p : Fin n) (hGP : GeneralPosition P)
    (w : List (Fin (Nat.card (RightVertex P p)))) :
    let vs := w.map (terrainIndex P p hGP)
    (contracted (orderedTerrain P p hGP)).Spells w ↔ 2 ≤ vs.length ∧ CCW P (p :: indices vs) ∧
      InConvexPosition (pts P (p :: indices vs).toFinset) :=
  (contracted_represents (orderedTerrain P p hGP) w).trans (word_polygon P p hGP w)

end ConvexLean.OrdinaryDAG
