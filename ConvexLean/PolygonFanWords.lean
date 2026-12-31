import ConvexLean.PolygonFanTerrain

/-! A nontrivial visibility clique lies in one rightward part of its first vertex. -/
namespace ConvexLean.PolygonVisibility

open Projection (GeneralPosition RightVertex terrainPoint indices triangle)

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {p : Fin n}

structure FanModel (P : Input n) (R : Set Point) where
  boundary : EmbeddedBoundary P R
  horizontal : Function.Injective fun v => (P.pt v).1
  generalPosition : GeneralPosition P
  exterior : IsPreconnected Rᶜ
  farLeft : ∃ z ∉ R, ∀ v, z.1 < (P.pt v).1
  angle : ∀ p, LocalAngle P R p

def FanModel.part (F : FanModel P R) (p : Fin n) (j : Bool) : Set (RightVertex P p) :=
  (F.angle p).part F.horizontal F.generalPosition j

theorem FanModel.outside_triangle (F : FanModel P R) (a b c : Fin n) :
    ∃ z, z ∉ R ∧ z ∉ triangle (P.pt a) (P.pt b) (P.pt c) := by
  obtain ⟨z, hz, hFar⟩ := F.farLeft
  let right := {x : Point | z.1 < x.1}
  have hConv : Convex ℝ right := convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear _
  have hSub : ({P.pt a, P.pt b, P.pt c} : Set Point) ⊆ right := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> exact hFar _
  refine ⟨z, hz, fun h => ?_⟩
  have hz' := convexHull_min hSub hConv h
  change z.1 < z.1 at hz'
  exact (lt_irrefl z.1) hz'

theorem FanModel.same_part (F : FanModel P R) {a b : RightVertex P p} {i j : Bool}
    (ha : a ∈ F.part p i) (hb : b ∈ F.part p j) (hab : AngularVisibility P R p a b) : i = j :=
  (((F.angle p).pair_visibility F.boundary F.horizontal F.generalPosition F.exterior ha hb hab.1
    (F.outside_triangle p a.val b.val)).mp hab.2).1

def FanModel.fanWord (F : FanModel P R) (p : Fin n) (j : Bool) (word : List (Fin n)) : Prop :=
  ∃ qs : List (RightVertex P p), indices qs = word ∧ (∀ v ∈ qs, v ∈ F.part p j) ∧
    qs.Pairwise (AngularVisibility P R p)

def CanonicalVisibilityWord (P : Input n) (R : Set Point) (word : List (Fin n)) : Prop :=
  word = [] ∨ ∃ (p : Fin n) (qs : List (RightVertex P p)), word = p :: indices qs ∧
    (∀ v ∈ qs, Sees R (P.pt p) (P.pt v.val)) ∧ qs.Pairwise (AngularVisibility P R p)

theorem FanModel.fanWord_cons (F : FanModel P R) (p : Fin n) (j : Bool) (word : List (Fin n))
    (h : F.fanWord p j word) : CanonicalVisibilityWord P R (p :: word) := by
  obtain ⟨qs, rfl, hPart, hPair⟩ := h
  exact Or.inr ⟨p, qs, rfl, fun v hv => (hPart v hv).1, hPair⟩

theorem FanModel.routed (F : FanModel P R) (p : Fin n) (qs : List (RightVertex P p))
    (hSee : ∀ v ∈ qs, Sees R (P.pt p) (P.pt v.val)) (hPair : qs.Pairwise (AngularVisibility P R p)) :
    ∃ j, F.fanWord p j (indices qs) ∧ (j = true → qs ≠ []) := by
  cases qs with
  | nil => exact ⟨false, ⟨[], rfl, by simp, .nil⟩, by simp⟩
  | cons a tail =>
    obtain ⟨j, ha, _⟩ := (F.angle p).visible_part F.horizontal F.generalPosition a (hSee a List.mem_cons_self)
    refine ⟨j, ⟨a :: tail, rfl, ?_, hPair⟩, by simp⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | ht
    · exact ha
    · obtain ⟨k, hk, _⟩ := (F.angle p).visible_part F.horizontal F.generalPosition v (hSee v (List.mem_cons_of_mem _ ht))
      have he := F.same_part ha hk ((List.pairwise_cons.mp hPair).1 v ht)
      exact he.symm ▸ hk

theorem FanModel.route_unique (F : FanModel P R) (p : Fin n) {i j : Bool} {word : List (Fin n)}
    (hi : F.fanWord p i word) (hj : F.fanWord p j word)
    (hI : i = true → word ≠ []) (hJ : j = true → word ≠ []) : i = j := by
  obtain ⟨xs, hX, hIX, _⟩ := hi
  obtain ⟨ys, hY, hJY, _⟩ := hj
  have he : xs = ys := (List.map_injective_iff.mpr Subtype.val_injective) (hX.trans hY.symm)
  subst ys
  cases xs with
  | nil =>
    have hw : word = [] := hX.symm
    subst word
    cases i <;> cases j <;> simp_all
  | cons a tail =>
    exact ((F.angle p).wedge F.horizontal F.generalPosition).band_unique
      (hIX a List.mem_cons_self).2 (hJY a List.mem_cons_self).2

theorem RankedPart.fanWord_iff (F : FanModel P R) (j : Bool) (U : RankedPart (F.part p j)) (word : List (Fin n)) :
    F.fanWord p j word ↔ ∃ ranks : List (Fin U.size), ranks.map U.labels = word ∧ U.terrain.visibilityGraph.Clique ranks := by
  have read (r : List (Fin U.size)) : r.map U.labels = indices (r.map (Subtype.val ∘ U.vertex)) := by
    simp [RankedPart.labels, List.map_map, Function.comp_def]
  constructor
  · rintro ⟨qs, hQ, hIn, hPair⟩
    have lift (xs : List (RightVertex P p)) (hMem : ∀ v ∈ xs, v ∈ F.part p j) :
        ∃ lifted : List {v : RightVertex P p // v ∈ F.part p j}, lifted.map Subtype.val = xs := by
      induction xs with
      | nil => exact ⟨[], rfl⟩
      | cons a tail ih =>
        obtain ⟨ys, he⟩ := ih (fun v hv => hMem v (List.mem_cons_of_mem _ hv))
        exact ⟨⟨a, hMem a List.mem_cons_self⟩ :: ys, by simp [he]⟩
    obtain ⟨lifted, hLift⟩ := lift qs hIn
    let ranks := lifted.map U.vertex.symm
    have he : ranks.map (Subtype.val ∘ U.vertex) = qs := by
      simpa [ranks, List.map_map, Function.comp_def] using hLift
    refine ⟨ranks, (read ranks).trans ((congrArg indices he).trans hQ), ?_⟩
    apply (clique_iff (F.angle p) F.boundary F.horizontal F.generalPosition F.exterior F.farLeft j U ranks).mpr
    exact he.symm ▸ hPair
  · rintro ⟨ranks, hR, hClique⟩
    refine ⟨ranks.map (Subtype.val ∘ U.vertex), (read ranks).symm.trans hR, ?_,
      (clique_iff (F.angle p) F.boundary F.horizontal F.generalPosition F.exterior F.farLeft j U ranks).mp hClique⟩
    intro v hv
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hv
    exact (U.vertex r).property

end
end ConvexLean.PolygonVisibility
