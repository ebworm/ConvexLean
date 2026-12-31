import ConvexLean.TerrainTurns
import ConvexLean.ProjectionTerrain
import ConvexLean.EmptyTriangleQueues

/-! The geometric splitting recurrence for a strict terrain visibility edge.
    A minimum vertical deficit below the long chord supplies a split. -/
namespace ConvexLean.EmptyTriangleQueueGeometry

open RaySearch
open EmptyTriangleLatestNeighbors (Rules)

private theorem gap_lt_of_endpoints {a b p q : Point} {x bound : ℝ}
    (hax : a.1 < x) (hxb : x < b.1)
    (ha : height p q a.1-a.2 ≤ bound) (hb : height p q b.1-b.2 ≤ bound)
    (hStrict : height p q a.1-a.2 < bound ∨ height p q b.1-b.2 < bound) :
    height p q x-height a b x < bound := by
  let t := (x-a.1)/(b.1-a.1)
  have hab := hax.trans hxb
  have hd : 0 < b.1-a.1 := sub_pos.mpr hab
  have hPos : 0 < t := div_pos (sub_pos.mpr hax) hd
  have hLess : t < 1 := (div_lt_iff₀ hd).mpr (by linarith)
  have ht : t*(b.1-a.1) = x-a.1 := div_mul_cancel₀ _ hd.ne'
  have hx : (1-t)*a.1+t*b.1 = x := by linarith
  have hsum : (1-t)+t = 1 := by ring
  calc
    _ = (1-t)*(height p q a.1-a.2)+t*(height p q b.1-b.2) := by
      rw [← hx, height_affine _ _ _ _ _ _ hsum, height_affine _ _ _ _ _ _ hsum, height_left,
        height_right hab.ne']
      ring
    _ < (1-t)*bound+t*bound := by
      rcases hStrict with h | h
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h (sub_pos.mpr hLess))
          (mul_le_mul_of_nonneg_left hb hPos.le)
      · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left ha (sub_pos.mpr hLess).le)
          (mul_lt_mul_of_pos_left h hPos)
    _ = bound := by ring

variable {V : Type*} [LinearOrder V]

section Finite

variable [Fintype V]

/-- A nonconsecutive visible edge splits at an intermediate vertex that sees
    both endpoints and forms a strict left turn. -/
theorem visible_split (T : Terrain V) {a c : V} (hEdge : T.Visible a c)
    (hMiddle : ∃ w, a < w ∧ w < c) :
    ∃ b, T.Visible a b ∧ T.Visible b c ∧ 0 < orient (T.pt a) (T.pt b) (T.pt c) := by
  classical
  let gap (w : V) := height (T.pt a) (T.pt c) (T.pt w).1-(T.pt w).2
  let middle : Finset V := Finset.univ.filter fun w => a < w ∧ w < c
  have hMiddle' : middle.Nonempty := by
    obtain ⟨w,hw⟩ := hMiddle
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩⟩
  obtain ⟨b,hb,hMin⟩ := middle.exists_min_image gap hMiddle'
  obtain ⟨hab,hbc⟩ := (Finset.mem_filter.mp hb).2
  have hAB := T.x_strict hab
  have hBC := T.x_strict hbc
  have hAC := hAB.trans hBC
  have hGap : 0 < gap b := sub_pos.mpr ((T.visible_iff_chord.mp hEdge).2 b hab hbc)
  have hA : gap a < gap b := by simpa only [gap, height_left, sub_self] using hGap
  have hC : gap c < gap b := by simpa only [gap, height_right hAC.ne', sub_self] using hGap
  refine ⟨b, T.visible_iff_chord.mpr ⟨hab,?_⟩, T.visible_iff_chord.mpr ⟨hbc,?_⟩, ?_⟩
  · intro w haw hwb
    have hBelow := gap_lt_of_endpoints (p := T.pt a) (q := T.pt c) (x := (T.pt w).1)
      (T.x_strict haw) (T.x_strict hwb) hA.le (le_refl (gap b)) (Or.inl hA)
    have hGapMin := hMin w (Finset.mem_filter.mpr ⟨Finset.mem_univ _,haw,hwb.trans hbc⟩)
    dsimp only [gap] at hGapMin hBelow
    linarith only [hGapMin, hBelow]
  · intro w hbw hwc
    have hBelow := gap_lt_of_endpoints (p := T.pt a) (q := T.pt c) (x := (T.pt w).1)
      (T.x_strict hbw) (T.x_strict hwc) (le_refl (gap b)) hC.le (Or.inr hC)
    have hGapMin := hMin w (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab.trans hbw,hwc⟩)
    dsimp only [gap] at hGapMin hBelow
    linarith only [hGapMin, hBelow]
  · rw [orient_swap_last]
    exact neg_pos.mpr ((orient_neg_iff_below hAC).mpr (sub_pos.mp hGap))

theorem visible_iff_adjacent_or_split (T : Terrain V) {a c : V} :
    T.Visible a c ↔
      (a < c ∧ ¬ ∃ w, a < w ∧ w < c) ∨
        ∃ b, T.Visible a b ∧ T.Visible b c ∧ 0 < orient (T.pt a) (T.pt b) (T.pt c) := by
  constructor
  · intro hEdge
    by_cases hMiddle : ∃ w, a < w ∧ w < c
    · exact Or.inr (visible_split T hEdge hMiddle)
    · exact Or.inl ⟨hEdge.1,hMiddle⟩
  · rintro (⟨hOrder,hEmpty⟩ | ⟨b,hab,hbc,hTurn⟩)
    · exact ⟨hOrder, fun w haw hwc => (hEmpty ⟨w,haw,hwc⟩).elim⟩
    · rw [orient_eq_slope_difference (T.x_strict hab.1) (T.x_strict hbc.1),
        mul_pos_iff_of_pos_left (mul_pos (sub_pos.mpr (T.x_strict hab.1))
          (sub_pos.mpr (T.x_strict hbc.1))), sub_pos] at hTurn
      exact T.visible_long_chord hab hbc hTurn

/-- An already visible vertex's last earlier neighbor also sees the new target. -/
theorem last_neighbor_reaches (T : Terrain V) {a b c : V}
    (hab : T.Visible a b) (hbc : b < c) (hac : T.Visible a c)
    (hLast : ∀ w, b < w → w < c → ¬ T.Visible a w) :
    T.Visible b c ∧ 0 < orient (T.pt a) (T.pt b) (T.pt c) := by
  classical
  let prior : Finset V := Finset.univ.filter fun w => a < w ∧ w < c
  have hb : b ∈ prior := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab.1,hbc⟩
  obtain ⟨best,hBest⟩ := earliestSlopeMaximum_exists T ⟨b,hb,hab.1⟩
  have hComplete : ∀ z ∈ prior, ∀ w, a < w → w < z → w ∈ prior := by
    intro z hz w haw hwz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,haw,hwz.trans (Finset.mem_filter.mp hz).2.2⟩
  obtain ⟨hBestVis,hBestLast⟩ := earliestSlopeMaximum_lastVisible T hComplete hBest
  have hBestB : best ≤ b := by
    apply le_of_not_gt
    intro hGt
    exact hLast best hGt (Finset.mem_filter.mp hBest.mem).2.2 hBestVis
  have hEq : best = b := hBestB.antisymm (hBestLast b hb hab)
  subst best
  have hAB := T.x_strict hab.1
  have hBC := T.x_strict hbc
  have hAC := hAB.trans hBC
  have hAtB := (T.visible_iff_chord.mp hac).2 b hab.1 hbc
  have hTurn : 0 < orient (T.pt a) (T.pt b) (T.pt c) := by
    rw [orient_swap_last]
    exact neg_pos.mpr ((orient_neg_iff_below hAC).mpr hAtB)
  have hSlope := (orient_pos_iff_slope_lt hAB hBC).mp hTurn
  refine ⟨T.visible_iff_chord.mpr ⟨hbc,?_⟩, hTurn⟩
  intro w hbw hwc
  have haw := hab.1.trans hbw
  have hAW := T.x_strict haw
  have hBW := T.x_strict hbw
  have hMax := hBest.max w (Finset.mem_filter.mpr ⟨Finset.mem_univ _,haw,hwc⟩) haw
  have hBelow : (T.pt w).2 ≤ height (T.pt a) (T.pt b) (T.pt w).1 := by
    change ((T.pt w).2-(T.pt a).2)/((T.pt w).1-(T.pt a).1) ≤ slope (T.pt a) (T.pt b) at hMax
    have h := (div_le_iff₀ (sub_pos.mpr hAW)).mp hMax
    unfold height
    linarith only [h]
  apply hBelow.trans_lt
  rw [height_from_right hAB]
  change (T.pt b).2 - slope (T.pt a) (T.pt b)*((T.pt b).1-(T.pt w).1) <
    (T.pt b).2 + slope (T.pt b) (T.pt c)*((T.pt w).1-(T.pt b).1)
  nlinarith only [mul_lt_mul_of_pos_right hSlope (sub_pos.mpr hBW)]

end Finite

/-- At a fixed middle vertex, an earlier visible predecessor passes any
    left-turn test that a later visible predecessor passes. -/
theorem visible_predecessor_turn_prefix (T : Terrain V) {a b c d : V}
    (hab : a < b) (hac : T.Visible a c) (hbc : T.Visible b c) (hcd : c < d)
    (hTurn : 0 < orient (T.pt b) (T.pt c) (T.pt d)) :
    0 < orient (T.pt a) (T.pt c) (T.pt d) := by
  have hFirst := (T.visible_iff_right_slopes.mp hac).2 b hab hbc.1
  have hSecond := (orient_pos_iff_slope_lt (T.x_strict hbc.1) (T.x_strict hcd)).mp hTurn
  exact (orient_pos_iff_slope_lt (T.x_strict hac.1) (T.x_strict hcd)).mpr
    (hFirst.trans hSecond)

/-- Edges to last earlier neighbors cannot cross one another. -/
theorem last_neighbor_no_cross (T : Terrain V) {a b c d e : V}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (hac : T.Visible a c) (hbd : T.Visible b d)
    (hLast : ∀ w, c < w → w < e → ¬ T.Visible a w) : False := by
  have hForm (x y : V) : T.Visible x y ↔ Projection.ChordVisible T.pt x y := by
    rw [Terrain.visible_iff_chord]
    unfold Projection.ChordVisible
    simp only [T.x_strict.lt_iff_lt]
  have hCross := Projection.chordVisible_x (T.x_strict hab) (T.x_strict hbc) (T.x_strict hcd)
    ((hForm _ _).mp hac) ((hForm _ _).mp hbd)
  exact hLast d hcd hde ((hForm _ _).mpr hCross)

private theorem adjacent_visible {n : Nat} (T : Terrain (Fin n)) {a b : Fin n}
    (hAdj : a.val+1 = b.val) : T.Visible a b := by
  have hLt : a < b := by change a.val < b.val; omega
  refine ⟨hLt, fun w haw hwb => ?_⟩
  change a.val < w.val at haw
  change w.val < b.val at hwb
  omega

theorem report_terrain_sound {n : Nat} (T : Terrain (Fin n))
    (leftTurn : Fin n → Fin n → Fin n → Bool)
    (hTurn : ∀ a b c, leftTurn a b c = true → 0 < orient (T.pt a) (T.pt b) (T.pt c)) :
    ∀ a b, (a,b) ∈ (EmptyTriangleQueues.report leftTurn).out.edges → T.Visible a b := by
  apply EmptyTriangleQueues.report_sound leftTurn T.Visible
  · exact fun _ _ => adjacent_visible T
  · intro a b c hab hbc ht
    exact T.visible_long_chord hab hbc
      ((orient_pos_iff_slope_lt (T.x_strict hab.1) (T.x_strict hbc.1)).mp (hTurn a b c ht))

theorem terrain_rules {n : Nat} (T : Terrain (Fin n))
    (leftTurn : Fin n → Fin n → Fin n → Bool)
    (hTurn : ∀ a b c, leftTurn a b c = true ↔ 0 < orient (T.pt a) (T.pt b) (T.pt c)) :
    Rules T.Visible leftTurn := by
  refine ⟨fun _ _ h => h.1, fun _ _ => adjacent_visible T, ?_, ?_, ?_, ?_⟩
  · intro a b c d hab hbc hcd hac hbd
    have hForm (x y : Fin n) : T.Visible x y ↔ Projection.ChordVisible T.pt x y := by
      rw [Terrain.visible_iff_chord]
      unfold Projection.ChordVisible
      simp only [T.x_strict.lt_iff_lt]
    exact (hForm _ _).mpr (Projection.chordVisible_x (T.x_strict hab) (T.x_strict hbc) (T.x_strict hcd)
      ((hForm _ _).mp hac) ((hForm _ _).mp hbd))
  · intro a b c hab hbc ht
    exact T.visible_long_chord hab hbc
      ((orient_pos_iff_slope_lt (T.x_strict hab.1) (T.x_strict hbc.1)).mp ((hTurn a b c).mp ht))
  · intro a b c d hab hac hbc hcd hPass
    exact (hTurn a c d).mpr (visible_predecessor_turn_prefix T hab hac hbc hcd ((hTurn b c d).mp hPass))
  · intro a b c hab hbc hac hLast
    obtain ⟨hbVis,hLeft⟩ := last_neighbor_reaches T hab hbc hac hLast
    exact ⟨hbVis,(hTurn a b c).mpr hLeft⟩

theorem report_terrain_exact {n : Nat} (T : Terrain (Fin n))
    (leftTurn : Fin n → Fin n → Fin n → Bool)
    (hTurn : ∀ a b c, leftTurn a b c = true ↔ 0 < orient (T.pt a) (T.pt b) (T.pt c)) :
    ∀ a b, (a,b) ∈ (EmptyTriangleQueues.report leftTurn).out.edges ↔ T.Visible a b :=
  EmptyTriangleQueues.report_exact (terrain_rules T leftTurn hTurn)

/-- Any supplied angular ranking suffices to interpret the actual reported
    pairs as empty triangles with the original anchor. -/
theorem report_anchor_sound {n m : Nat} (P : Input n) (p : Fin n)
    (hGP : Projection.GeneralPosition P) (v : Fin m ≃ Projection.RightVertex P p)
    (hRank : StrictMono fun i => (Projection.terrainPoint P p (v i)).1)
    (leftTurn : Fin m → Fin m → Fin m → Bool)
    (hTurn : ∀ a b c, leftTurn a b c = true → 0 < orient (P.pt (v a).val) (P.pt (v b).val) (P.pt (v c).val)) :
    ∀ a b, (a,b) ∈ (EmptyTriangleQueues.report leftTurn).out.edges →
      Projection.EmptyTriangle P p (v a).val (v b).val := by
  let T : Terrain (Fin m) := ⟨fun i => Projection.terrainPoint P p (v i), hRank⟩
  have hCmp (a b c : Fin m) (h : leftTurn a b c = true) : 0 < orient (T.pt a) (T.pt b) (T.pt c) :=
    (Projection.orient_project_pos_iff (v a).property (v b).property (v c).property).mpr (hTurn a b c h)
  intro a b he
  have h := report_terrain_sound T leftTurn hCmp a b he
  obtain ⟨hab,hBelow⟩ := T.visible_iff_chord.mp h
  refine (Projection.visible_iff_emptyTriangle hGP (hRank hab)).mp ⟨hRank hab, ?_⟩
  intro z haz hzb
  obtain ⟨k,rfl⟩ := v.surjective z
  exact hBelow k (hRank.lt_iff_lt.mp haz) (hRank.lt_iff_lt.mp hzb)

/-- With an angular order of the right-side points, the indexed queue run
    reports exactly the empty triangles with this leftmost anchor. -/
theorem report_anchor_exact {n m : Nat} (P : Input n) (p : Fin n)
    (hGP : Projection.GeneralPosition P) (v : Fin m ≃ Projection.RightVertex P p)
    (hRank : StrictMono fun i => (Projection.terrainPoint P p (v i)).1)
    (leftTurn : Fin m → Fin m → Fin m → Bool)
    (hTurn : ∀ a b c, leftTurn a b c = true ↔ 0 < orient (P.pt (v a).val) (P.pt (v b).val) (P.pt (v c).val)) :
    ∀ a b, (a,b) ∈ (EmptyTriangleQueues.report leftTurn).out.edges ↔
      a < b ∧ Projection.EmptyTriangle P p (v a).val (v b).val := by
  let T : Terrain (Fin m) := ⟨fun i => Projection.terrainPoint P p (v i), hRank⟩
  have hCmp (a b c : Fin m) : leftTurn a b c = true ↔ 0 < orient (T.pt a) (T.pt b) (T.pt c) :=
    (hTurn a b c).trans (Projection.orient_project_pos_iff (v a).property (v b).property (v c).property).symm
  intro a b
  rw [report_terrain_exact T leftTurn hCmp]
  constructor
  · intro h
    refine ⟨h.1, (Projection.visible_iff_emptyTriangle hGP (hRank h.1)).mp ⟨hRank h.1, ?_⟩⟩
    intro z haz hzb
    obtain ⟨k,rfl⟩ := v.surjective z
    exact (T.visible_iff_chord.mp h).2 k (hRank.lt_iff_lt.mp haz) (hRank.lt_iff_lt.mp hzb)
  · rintro ⟨hab,hEmpty⟩
    refine T.visible_iff_chord.mpr ⟨hab, fun k hak hkb => ?_⟩
    exact ((Projection.visible_iff_emptyTriangle hGP (hRank hab)).mpr hEmpty).2 (v k) (hRank hak) (hRank hkb)

noncomputable def anchoredEmptyPairs {n m : Nat} (P : Input n) (p : Fin n)
    (v : Fin m ≃ Projection.RightVertex P p) : Finset (Fin m × Fin m) := by
  classical
  exact Finset.univ.filter fun e => e.1 < e.2 ∧ Projection.EmptyTriangle P p (v e.1).val (v e.2).val

theorem report_anchor_rate {n m : Nat} (P : Input n) (p : Fin n)
    (hGP : Projection.GeneralPosition P) (v : Fin m ≃ Projection.RightVertex P p)
    (hRank : StrictMono fun i => (Projection.terrainPoint P p (v i)).1)
    (leftTurn : Fin m → Fin m → Fin m → Bool)
    (hTurn : ∀ a b c, leftTurn a b c = true ↔ 0 < orient (P.pt (v a).val) (P.pt (v b).val) (P.pt (v c).val)) :
    (EmptyTriangleQueues.report leftTurn).out.edges.length = (anchoredEmptyPairs P p v).card ∧
      (EmptyTriangleQueues.report leftTurn).steps ≤ 128*(anchoredEmptyPairs P p v).card+64*m+20 := by
  classical
  have hSets : (EmptyTriangleQueues.report leftTurn).out.edges.toFinset = anchoredEmptyPairs P p v := by
    ext ⟨a,b⟩
    simpa [anchoredEmptyPairs] using report_anchor_exact P p hGP v hRank leftTurn hTurn a b
  have hCard := List.toFinset_card_of_nodup (EmptyTriangleQueues.report_complete leftTurn).2.2
  rw [hSets] at hCard
  exact ⟨hCard.symm, hCard ▸ EmptyTriangleQueues.report_steps leftTurn⟩

/-- If a completed target has no passing predecessor left in any reported
    vertex's waiting queue, then it contains every true visible source. -/
theorem coverage_if_last_neighbors_blocked {n : Nat} (T : Terrain (Fin n)) (target : Fin n)
    (reported : Fin n → Prop)
    (hAdjacent : ∀ a, a.val+1 = target.val → reported a)
    (hBlocked : ∀ a b, b < target → T.Visible a b →
      (∀ w, b < w → w < target → ¬ T.Visible a w) →
      T.Visible b target → reported b → ¬ reported a →
      ¬ 0 < orient (T.pt a) (T.pt b) (T.pt target)) :
    ∀ a, T.Visible a target → reported a := by
  classical
  intro v hv
  by_contra hNot
  let missing : Finset (Fin n) := Finset.univ.filter fun a => T.Visible a target ∧ ¬ reported a
  have hMissing : missing.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv,hNot⟩⟩
  obtain ⟨a,ha,hMax⟩ := missing.exists_max_image id hMissing
  obtain ⟨haVis,haNot⟩ := (Finset.mem_filter.mp ha).2
  have hBefore : a.val+1 < target.val := by
    have haTarget : a.val < target.val := haVis.1
    have hGap : a.val+1 ≠ target.val := fun he => haNot (hAdjacent a he)
    omega
  let next : Fin n := ⟨a.val+1, hBefore.trans target.isLt⟩
  let prior : Finset (Fin n) := Finset.univ.filter fun b => b < target ∧ T.Visible a b
  have hPrior : prior.Nonempty := ⟨next, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hBefore, adjacent_visible T (b := next) rfl⟩⟩
  obtain ⟨b,hb,hLatest⟩ := prior.exists_max_image id hPrior
  obtain ⟨hbTarget,hab⟩ := (Finset.mem_filter.mp hb).2
  have hLast (w : Fin n) (hbw : b < w) (hwt : w < target) : ¬ T.Visible a w :=
    fun he => hbw.not_ge (hLatest w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt, he⟩))
  obtain ⟨hbVis,hTurn⟩ := last_neighbor_reaches T hab hbTarget haVis hLast
  have hbYes : reported b := by
    by_contra hn
    exact hab.1.not_ge (hMax b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbVis, hn⟩))
  exact (hBlocked a b hbTarget hab hLast hbVis hbYes haNot) hTurn

end ConvexLean.EmptyTriangleQueueGeometry
