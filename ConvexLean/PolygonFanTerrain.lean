import ConvexLean.PolygonLocalAngle
import ConvexLean.TerrainCompact

/-! Order the vertices in each visible part of a polygon fan. -/
namespace ConvexLean.PolygonVisibility

open Projection (GeneralPosition RightVertex terrainPoint triangle)
open RaySearch

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {p : Fin n}

theorem Terrain_capped {V : Type*} [LinearOrder V] (T : Terrain V) : T.visibilityGraph.Capped := by
  have edge (a b : V) : T.visibilityGraph.edge a b ↔ Projection.ChordVisible T.pt a b := by
    change T.Visible a b ↔ _
    rw [Terrain.visible_iff_chord]
    unfold Projection.ChordVisible
    simp only [T.x_strict.lt_iff_lt]
  intro a b c d hab hbc hcd hac hbd
  exact (edge _ _).mpr (Projection.chordVisible_x (T.x_strict hab) (T.x_strict hbc) (T.x_strict hcd)
    ((edge _ _).mp hac) ((edge _ _).mp hbd))

structure RankedPart (S : Set (RightVertex P p)) where
  size : ℕ
  terrain : Terrain (Fin size)
  vertex : Fin size ≃ {v : RightVertex P p // v ∈ S}
  coordinates : ∀ a, terrain.pt a = terrainPoint P p (vertex a).val

def RankedPart.labels {S : Set (RightVertex P p)} (U : RankedPart S) (i : Fin U.size) : Fin n :=
  (U.vertex i).val.val

theorem RankedPart.labels_injective {S : Set (RightVertex P p)} (U : RankedPart S) : Function.Injective U.labels :=
  (Subtype.val_injective.comp Subtype.val_injective).comp U.vertex.injective

theorem RankedPart.size_le {S : Set (RightVertex P p)} (U : RankedPart S) : U.size ≤ n := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective U.labels U.labels_injective

theorem RankedPart.lt_iff {S : Set (RightVertex P p)} (U : RankedPart S) (a b : Fin U.size) :
    a < b ↔ (terrainPoint P p (U.vertex a).val).1 < (terrainPoint P p (U.vertex b).val).1 := by
  rw [← U.coordinates a, ← U.coordinates b, U.terrain.x_strict.lt_iff_lt]

theorem RankedPart.edge_iff {S : Set (RightVertex P p)} (U : RankedPart S) (a b : Fin U.size) :
    U.terrain.visibilityGraph.edge a b ↔ VisibleIn P p S (U.vertex a).val (U.vertex b).val := by
  change U.terrain.Visible a b ↔ _
  rw [Terrain.visible_iff_chord]
  change (a < b ∧ ∀ i, a < i → i < b → (U.terrain.pt i).2 < height (U.terrain.pt a) (U.terrain.pt b) (U.terrain.pt i).1) ↔
    (terrainPoint P p (U.vertex a).val).1 < (terrainPoint P p (U.vertex b).val).1 ∧
      ∀ z ∈ S, (terrainPoint P p (U.vertex a).val).1 < (terrainPoint P p z).1 →
        (terrainPoint P p z).1 < (terrainPoint P p (U.vertex b).val).1 →
        (terrainPoint P p z).2 < height (terrainPoint P p (U.vertex a).val) (terrainPoint P p (U.vertex b).val) (terrainPoint P p z).1
  rw [U.lt_iff a b, U.coordinates a, U.coordinates b]
  constructor
  · rintro ⟨hab, h⟩
    refine ⟨hab, ?_⟩
    intro z hz haz hzb
    obtain ⟨i, hi⟩ := U.vertex.surjective ⟨z, hz⟩
    have hRead : (U.vertex i).val = z := congrArg Subtype.val hi
    have h₁ : a < i := (U.lt_iff a i).mpr (by simpa only [hRead] using haz)
    have h₂ : i < b := (U.lt_iff i b).mpr (by simpa only [hRead] using hzb)
    simpa only [U.coordinates i, hRead] using h i h₁ h₂
  · rintro ⟨hab, h⟩
    refine ⟨hab, fun i hai hib => ?_⟩
    rw [U.coordinates i]
    exact h (U.vertex i).val (U.vertex i).property ((U.lt_iff a i).mp hai) ((U.lt_iff i b).mp hib)

def AngularVisibility (P : Input n) (R : Set Point) (p : Fin n) (a b : RightVertex P p) : Prop :=
  (terrainPoint P p a).1 < (terrainPoint P p b).1 ∧ Sees R (P.pt a.val) (P.pt b.val)

theorem RankedPart.visibility_iff (L : LocalAngle P R p) (B : EmbeddedBoundary P R)
    (hx : Function.Injective fun v => (P.pt v).1) (hGP : GeneralPosition P) (hConnected : IsPreconnected Rᶜ)
    (hOutside : ∃ z ∉ R, ∀ v, z.1 < (P.pt v).1) (j : Bool) (U : RankedPart (L.part hx hGP j))
    (a b : Fin U.size) : U.terrain.visibilityGraph.edge a b ↔ AngularVisibility P R p (U.vertex a).val (U.vertex b).val := by
  let v := (U.vertex a).val
  let w := (U.vertex b).val
  have hv := (U.vertex a).property
  have hw := (U.vertex b).property
  obtain ⟨z, hz, hFar⟩ := hOutside
  have hzTri : z ∉ triangle (P.pt p) (P.pt v.val) (P.pt w.val) := by
    let right := {x : Point | z.1 < x.1}
    have hConv : Convex ℝ right := convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear _
    have hSub : ({P.pt p, P.pt v.val, P.pt w.val} : Set Point) ⊆ right := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> exact hFar _
    intro h
    have hz' := convexHull_min hSub hConv h
    change z.1 < z.1 at hz'
    exact (lt_irrefl z.1) hz'
  rw [U.edge_iff]
  change VisibleIn P p (L.part hx hGP j) v w ↔ AngularVisibility P R p v w
  constructor
  · intro h
    exact ⟨h.1, (L.pair_visibility B hx hGP hConnected hv hw h.1 ⟨z, hz, hzTri⟩).mpr ⟨rfl, h⟩⟩
  · rintro ⟨hOrd, he⟩
    exact ((L.pair_visibility B hx hGP hConnected hv hw hOrd ⟨z, hz, hzTri⟩).mp he).2

theorem RankedPart.clique_iff (L : LocalAngle P R p) (B : EmbeddedBoundary P R)
    (hx : Function.Injective fun v => (P.pt v).1) (hGP : GeneralPosition P) (hConnected : IsPreconnected Rᶜ)
    (hOutside : ∃ z ∉ R, ∀ v, z.1 < (P.pt v).1) (j : Bool) (U : RankedPart (L.part hx hGP j))
    (word : List (Fin U.size)) : U.terrain.visibilityGraph.Clique word ↔
      (word.map (Subtype.val ∘ U.vertex)).Pairwise (AngularVisibility P R p) := by
  rw [OrderedGraph.Clique, List.pairwise_map]
  exact List.Pairwise.iff (visibility_iff L B hx hGP hConnected hOutside j U)

end
end ConvexLean.PolygonVisibility
