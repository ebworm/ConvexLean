import ConvexLean.ProjectionTriangle

/-! Lemma 3.1 for lists of rightward vertices of a fixed anchor. -/
noncomputable section

namespace ConvexLean

/-- Definition 1.1 emptiness, tested against the entire input point set. -/
def IsEmptyHull {n : ℕ} (P : Input n) (s : Finset (Fin n)) : Prop :=
  ∀ z : Fin n, P.pt z ∉ interior (convexHull ℝ (pts P s))

def InEmptyConvexPosition {n : ℕ} (P : Input n) (s : Finset (Fin n)) : Prop :=
  InConvexPosition (pts P s) ∧ IsEmptyHull P s

structure EmptyOptimal {n : ℕ} (P : Input n) (vs : List (Fin n)) : Prop where
  nodup : vs.Nodup
  order : CCW P vs
  valid : InEmptyConvexPosition P vs.toFinset
  best : ∀ s : Finset (Fin n), InEmptyConvexPosition P s → s.card ≤ vs.length

end ConvexLean

namespace ConvexLean.Projection

open scoped List

variable {n : ℕ} {P : Input n} {p : Fin n}

abbrev indices (qs : List (RightVertex P p)) : List (Fin n) := qs.map Subtype.val

def Angular (qs : List (RightVertex P p)) : Prop :=
  qs.Pairwise (fun a b => (terrainPoint P p a).1 < (terrainPoint P p b).1)

def ProjectedCCW (qs : List (RightVertex P p)) : Prop :=
  ∀ a b c, [a, b, c] <+ qs → 0 < orient (terrainPoint P p a) (terrainPoint P p b) (terrainPoint P p c)

def TerrainClique (qs : List (RightVertex P p)) : Prop :=
  qs.Pairwise (Visible P p)

def PolygonHull (qs : List (RightVertex P p)) : Set Point :=
  convexHull ℝ (pts P (p :: indices qs).toFinset)

def EmptyAnchoredPolygon (qs : List (RightVertex P p)) : Prop :=
  CCW P (p :: indices qs) ∧ InEmptyConvexPosition P (p :: indices qs).toFinset

private theorem lift_pair {a b : Fin n} {qs : List (RightVertex P p)}
    (h : [a, b] <+ indices qs) :
    ∃ u v : RightVertex P p, u.val = a ∧ v.val = b ∧ [u, v] <+ qs := by
  obtain ⟨xs, hxs, hxe⟩ := List.sublist_map_iff.mp h
  obtain ⟨u, ys, rfl, hu, hy⟩ := List.map_eq_cons_iff.mp hxe.symm
  obtain ⟨v, rfl, hv⟩ := List.map_eq_singleton_iff.mp hy
  exact ⟨u, v, hu, hv, hxs⟩

theorem lift_triple {a b c : Fin n} {qs : List (RightVertex P p)}
    (h : [a, b, c] <+ indices qs) :
    ∃ u v w : RightVertex P p, u.val = a ∧ v.val = b ∧ w.val = c ∧ [u, v, w] <+ qs := by
  obtain ⟨xs, hxs, hxe⟩ := List.sublist_map_iff.mp h
  obtain ⟨u, ys, rfl, hu, hy⟩ := List.map_eq_cons_iff.mp hxe.symm
  obtain ⟨v, zs, rfl, hv, hz⟩ := List.map_eq_cons_iff.mp hy
  obtain ⟨w, rfl, hw⟩ := List.map_eq_singleton_iff.mp hz
  exact ⟨u, v, w, hu, hv, hw, hxs⟩

theorem anchored_ccw_iff_projected_ccw {qs : List (RightVertex P p)} (hAng : Angular qs) :
    CCW P (p :: indices qs) ↔ ProjectedCCW qs := by
  constructor
  · intro h u v w hTri
    exact (orient_project_pos_iff u.property v.property w.property).mpr
      (h u v w ((hTri.map Subtype.val).cons p))
  · intro h a b c hTri
    rcases List.sublist_cons_iff.mp hTri with hTail | ⟨rs, he, hRest⟩
    · obtain ⟨u, v, w, rfl, rfl, rfl, hSub⟩ := lift_triple hTail
      exact (orient_project_pos_iff u.property v.property w.property).mp (h u v w hSub)
    · obtain ⟨rfl, rfl⟩ := List.cons.inj he
      obtain ⟨u, v, rfl, rfl, hSub⟩ := lift_pair hRest
      have hBefore := (List.pairwise_cons.mp (hAng.sublist hSub)).1 v (by simp)
      exact (orient_anchor_pos_iff u.property v.property).mpr hBefore

theorem clique_angular {qs : List (RightVertex P p)} (h : TerrainClique qs) : Angular qs :=
  h.imp (fun h => h.1)

theorem clique_ccw {qs : List (RightVertex P p)} (hc : TerrainClique qs) :
    CCW P (p :: indices qs) := by
  apply (anchored_ccw_iff_projected_ccw (clique_angular hc)).mpr
  intro a b c ht
  obtain ⟨hHead, hTail⟩ := List.pairwise_cons.mp (hc.sublist ht)
  have hab := hHead b (by simp)
  have hac := hHead c (by simp)
  have hbc := (List.pairwise_cons.mp hTail).1 c (by simp)
  have hBelow := hac.2 b hab.1 hbc.1
  rw [orient_swap_last]
  apply neg_pos.mpr
  rw [orient_eq_height hac.1.ne']
  exact mul_neg_of_pos_of_neg (sub_pos.mpr hac.1) (sub_neg.mpr hBelow)

private theorem vertex_mem_pts {vs : List (Fin n)} {a : Fin n} (ha : a ∈ vs) :
    P.pt a ∈ pts P vs.toFinset := ⟨a, List.mem_toFinset.mpr ha, rfl⟩

theorem clique_of_empty_hull {qs : List (RightVertex P p)} (hGP : GeneralPosition P) (hAng : Angular qs)
    (hEmpty : ∀ z : Fin n, P.pt z ∉ interior (PolygonHull qs)) :
    TerrainClique qs := by
  apply List.Pairwise.imp_of_mem ?_ hAng
  intro a b ha hb hOrder
  apply (visible_iff_emptyTriangle (p := p) (a := a) (b := b) hGP hOrder).mpr
  intro z hz
  apply hEmpty z
  apply interior_mono (convexHull_mono ?_) hz
  intro q hq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl | rfl
  · exact vertex_mem_pts (List.mem_cons_self ..)
  · exact vertex_mem_pts (List.mem_cons_of_mem _ (List.mem_map_of_mem ha))
  · exact vertex_mem_pts (List.mem_cons_of_mem _ (List.mem_map_of_mem hb))

private theorem hull_append_comm (P : Input n) (l r : List (Fin n)) :
    convexHull ℝ (pts P (l ++ r).toFinset) = convexHull ℝ (pts P (r ++ l).toFinset) := by
  have he : (l ++ r).toFinset = (r ++ l).toFinset := by
    ext i
    simp [or_comm]
  rw [he]

private theorem interior_left_first_edge {a b : Fin n} {rs : List (Fin n)}
    (h : CCW P (a :: b :: rs)) (hRest : rs ≠ []) {z : Point}
    (hz : z ∈ interior (convexHull ℝ (pts P (a :: b :: rs).toFinset))) :
    0 < orient (P.pt a) (P.pt b) z := by
  have hHull : convexHull ℝ (pts P (a :: b :: rs).toFinset) ⊆
      {q | 0 ≤ orient (P.pt a) (P.pt b) q} := by
    refine convexHull_min ?_ (convex_orient_halfplane _ _)
    rintro _ ⟨q, hq, rfl⟩
    change q ∈ (a :: b :: rs).toFinset at hq
    rw [List.mem_toFinset] at hq
    rcases List.mem_cons.mp hq with rfl | hq
    · simp [orient]
    rcases List.mem_cons.mp hq with rfl | hq
    · simp [orient, mul_comm]
    · exact (ccw_first_edge_support h hq).le
  exact interior_side_pos (ccw_first_edge_support h (List.head_mem hRest)) (interior_mono hHull hz)

private theorem interior_left_successive {a b : Fin n} {l r : List (Fin n)}
    (h : CCW P (l ++ a :: b :: r)) (hRest : r ++ l ≠ []) {z : Point}
    (hz : z ∈ interior (convexHull ℝ (pts P (l ++ a :: b :: r).toFinset))) :
    0 < orient (P.pt a) (P.pt b) z := by
  rw [hull_append_comm] at hz
  exact interior_left_first_edge (ccw_append_comm h) hRest hz

private theorem right_of_between_rays {p a b z : Point}
    (ha : p.1 < a.1) (hb : p.1 < b.1) (hab : 0 < orient p a b)
    (haZ : 0 < orient p a z) (hzB : 0 < orient p z b) : p.1 < z.1 := by
  have hsum := add_pos (mul_pos (sub_pos.mpr hb) haZ) (mul_pos (sub_pos.mpr ha) hzB)
  have he : (b.1 - p.1) * orient p a z + (a.1 - p.1) * orient p z b =
      orient p a b * (z.1 - p.1) := by unfold orient; ring
  rw [he, mul_pos_iff_of_pos_left hab, sub_pos] at hsum
  exact hsum

private theorem straddles_adjacent {α : Type} (x : α → ℝ) (t : ℝ) (middle : List α) (a b : α)
    (ha : x a ≤ t) (hb : t ≤ x b) :
    ∃ pre u v post, a :: (middle ++ [b]) = pre ++ u :: v :: post ∧ x u ≤ t ∧ t ≤ x v := by
  induction middle generalizing a with
  | nil => exact ⟨[], a, b, [], rfl, ha, hb⟩
  | cons c cs ih =>
    by_cases h : t ≤ x c
    · exact ⟨[], a, c, cs ++ [b], rfl, ha, h⟩
    · obtain ⟨pre, u, v, post, he, h₁, h₂⟩ := ih c (le_of_not_ge h)
      exact ⟨a :: pre, u, v, post, congrArg (a :: ·) he, h₁, h₂⟩

theorem clique_empty_hull {qs : List (RightVertex P p)} (hGP : GeneralPosition P)
    (hc : TerrainClique qs) (hlen : 2 ≤ qs.length) :
    ∀ z : Fin n, P.pt z ∉ interior (PolygonHull qs) := by
  intro z hz
  cases qs with
  | nil => simp at hlen
  | cons a tail =>
    cases tail using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton middle b =>
      have hAngle := clique_angular hc
      have hab := (List.pairwise_cons.mp hAngle).1 b (by simp)
      have hOri := (orient_anchor_pos_iff a.property b.property).mpr hab
      let firstPart := p :: a.val :: indices middle
      have hList : p :: indices (a :: (middle ++ [b])) = firstPart ++ [b.val] := by simp [firstPart]
      have hCCW := hList ▸ clique_ccw hc
      unfold PolygonHull at hz
      rw [hList] at hz
      have haZ : 0 < orient (P.pt p) (P.pt a) (P.pt z) :=
        interior_left_first_edge hCCW (by simp [firstPart]) hz
      have hRot := ccw_append_comm hCCW
      have hEnd : 0 < orient (P.pt b) (P.pt p) (P.pt z) := by
        rw [hull_append_comm] at hz
        exact interior_left_first_edge hRot (by simp [firstPart]) hz
      have hzB : 0 < orient (P.pt p) (P.pt z) (P.pt b) :=
        orient_cycle (P.pt b) (P.pt p) (P.pt z) ▸ hEnd
      have hzRight := right_of_between_rays a.property b.property hOri haZ hzB
      let zr : RightVertex P p := ⟨z, hzRight⟩
      have haAngle := (orient_anchor_pos_iff a.property hzRight).mp haZ
      have hbAngle := (orient_anchor_pos_iff hzRight b.property).mp hzB
      obtain ⟨pre, u, v, post, hCut, hu, hv⟩ := straddles_adjacent
        (fun i : RightVertex P p => (terrainPoint P p i).1) (terrainPoint P p zr).1
        middle a b haAngle.le hbAngle.le
      have hCutList : p :: indices (a :: (middle ++ [b])) =
          (p :: indices pre) ++ u.val :: v.val :: indices post := by simp [hCut]
      have hW := hCutList ▸ clique_ccw hc
      have hz' : P.pt z ∈ interior (convexHull ℝ
          (pts P ((p :: indices pre) ++ u.val :: v.val :: indices post).toFinset)) := by
        rw [← hCutList, hList]
        exact hz
      have hUV : 0 < orient (P.pt u) (P.pt v) (P.pt z) :=
        interior_left_successive hW (by simp) hz'
      have huNe : (terrainPoint P p u).1 ≠ (terrainPoint P p zr).1 := by
        intro he
        have he' : u.val = z := congrArg Subtype.val (terrainSlope_injective hGP he)
        have hoEq := congrArg (orient (P.pt u) (P.pt v) ∘ P.pt) he'
        change orient (P.pt u) (P.pt v) (P.pt u) = orient (P.pt u) (P.pt v) (P.pt z) at hoEq
        simp [orient] at hoEq
        exact hUV.ne' hoEq.symm
      have hvNe : (terrainPoint P p zr).1 ≠ (terrainPoint P p v).1 := by
        intro he
        have he' : z = v.val := congrArg Subtype.val (terrainSlope_injective hGP he)
        simpa [he', orient, mul_comm] using hUV
      have hPair : [u, v] <+ a :: (middle ++ [b]) := by
        rw [hCut]
        exact (((List.nil_sublist post).cons_cons v).cons_cons u).trans (List.sublist_append_right pre _)
      have hVis := (List.pairwise_cons.mp (hc.sublist hPair)).1 v (by simp)
      have hImage : 0 < orient (terrainPoint P p u) (terrainPoint P p v) (terrainPoint P p zr) :=
        (orient_project_pos_iff u.property v.property zr.property).mpr hUV
      exact ((orient_pos_iff_above hVis.1).mp hImage).not_gt
        (hVis.2 zr (lt_of_le_of_ne hu huNe) (lt_of_le_of_ne hv hvNe))

/-- Lemma 3.1(2): an angularly ordered word encodes an empty convex polygon
    exactly when its projected vertices form a terrain clique. -/
theorem emptyAnchoredPolygon_iff_clique {qs : List (RightVertex P p)}
    (hGP : GeneralPosition P) (hAng : Angular qs) (hlen : 2 ≤ qs.length) :
    EmptyAnchoredPolygon qs ↔ TerrainClique qs := by
  constructor
  · intro h
    exact clique_of_empty_hull hGP hAng h.2.2
  · intro hc
    have hCCW := clique_ccw hc
    have hLen : 3 ≤ (p :: indices qs).length := by simpa using Nat.succ_le_succ hlen
    exact ⟨hCCW, position_of_ccw hCCW hLen, clique_empty_hull hGP hc hlen⟩

end ConvexLean.Projection


