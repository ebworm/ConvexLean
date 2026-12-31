import ConvexLean.AnchorConstruction
import ConvexLean.GenericPlanarPerturbation

/-! Assemble the selected hexagons into the cross-anchor splice family. -/

namespace ConvexLean.AnchorArc

open DyadicWitnesses PathRepresentation Filter
open scoped Topology

noncomputable section

variable {H : ℕ}

def siteName (H : ℕ) : Site H ≃ Fin (4 * 2 ^ H) := Fintype.equivFinOfCardEq (by
  simp only [Site, TerrainVertex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring)

def witnessWord (i : TerrainVertex H) (w : Witness H) : List (Fin (4 * 2 ^ H)) :=
  (List.finRange 6).map (siteName H ∘ hexSites i w)

def witnessFamily (H : ℕ) : SpliceFamily (TerrainVertex H × Witness H) (Fin (4 * 2 ^ H)) where
  before s := [siteName H (.inr (s.1, 0)), siteName H (.inl s.2.left)]
  middle s := siteName H (.inl s.2.middle)
  after s := [siteName H (.inl s.2.right), siteName H (.inr (s.1, 1)), siteName H (.inr (s.1, 2))]

theorem witnessFamily_word (i : TerrainVertex H) (w : Witness H) :
    (witnessFamily H).cross (i, w) (i, w) = witnessWord i w := rfl

theorem hexSites_injective (i : TerrainVertex H) (w : Witness H) : Function.Injective (hexSites i w) := by
  have hLeft := w.left_middle.ne
  have hRight := w.middle_right.ne
  have hOuter := (w.left_middle.trans w.middle_right).ne
  intro a b he
  fin_cases a <;> fin_cases b <;> simp [hexSites, hLeft, hLeft.symm, hRight, hRight.symm, hOuter, hOuter.symm] at he ⊢

structure CrossAnchorModel (H : ℕ) (P : Input (4 * 2 ^ H)) : Prop where
  generalPosition : Projection.GeneralPosition P
  distinctX : Function.Injective (fun v => (P.pt v).1)
  turns : ∀ (i : TerrainVertex H) (w : Witness H), AllLeftTurns (P.pt ∘ siteName H ∘ hexSites i w)
  outside : ∀ (i : TerrainVertex H) (w : Witness H) (z : Site H), z ∉ Set.range (hexSites i w) →
    P.pt (siteName H z) ∉ convexHull ℝ (Set.range (P.pt ∘ siteName H ∘ hexSites i w))
  leftmost : ∀ (i : TerrainVertex H) (w : Witness H) (j : Fin 6), (0 : Fin 6) < j →
    (P.pt (siteName H (hexSites i w 0))).1 < (P.pt (siteName H (hexSites i w j))).1
  remoteTurn : ∀ a b c : TerrainVertex H,
    orient ((finiteTerrain H).pt a) ((finiteTerrain H).pt b) ((finiteTerrain H).pt c) < 0 →
    orient (P.pt (siteName H (.inl a))) (P.pt (siteName H (.inl b))) (P.pt (siteName H (.inl c))) < 0
  mixed : ∀ {i j : TerrainVertex H}, i < j → ∀ w : Witness H,
    P.pt (siteName H (.inr (i, 2))) ∈ interior (Projection.triangle
      (P.pt (siteName H (.inr (i, 0)))) (P.pt (siteName H (.inl w.left))) (P.pt (siteName H (.inr (j, 2)))))

theorem witnessWord_points (P : Input (4 * 2 ^ H)) (i : TerrainVertex H) (w : Witness H) :
    pts P (witnessWord i w).toFinset = Set.range (P.pt ∘ siteName H ∘ hexSites i w) := by
  ext z
  simp only [pts, Set.mem_image, Finset.mem_coe, List.mem_toFinset, witnessWord, List.mem_map, List.mem_finRange,
    true_and, Set.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨_, ⟨j, rfl⟩, rfl⟩

private theorem not_interior_of_extreme {S : Set Point} {z : Point} (hExt : z ∈ S.extremePoints ℝ) :
    z ∉ interior S := by
  intro hInt
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hInt)
  let shift : Point := (r / 2, 0)
  have hShift : ‖shift‖ < r := by
    change max ‖r / 2‖ ‖(0 : ℝ)‖ < r
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), norm_zero, max_lt_iff]
    exact ⟨by linarith, hr⟩
  have hMinus : z - shift ∈ S := hBall (by
    rw [Metric.mem_ball, dist_eq_norm, show z - shift - z = -shift by abel, norm_neg]
    exact hShift)
  have hPlus : z + shift ∈ S := hBall (by
    rw [Metric.mem_ball, dist_eq_norm, show z + shift - z = shift by abel]
    exact hShift)
  have he := congrArg Prod.fst (hExt.2 hMinus hPlus (mem_openSegment_sub_add z shift))
  change z.1 - r / 2 = z.1 at he
  linarith

theorem witnessWord_empty {P : Input (4 * 2 ^ H)} (M : CrossAnchorModel H P) (i : TerrainVertex H) (w : Witness H) :
    CCW P (witnessWord i w) ∧ InEmptyConvexPosition P (witnessWord i w).toFinset := by
  have hC : CCW P (witnessWord i w) := ccw_of_ordered_vertices _ _ (M.turns i w)
  have hLen : 3 ≤ (witnessWord i w).length := by simp [witnessWord]
  refine ⟨hC, position_of_ccw hC hLen, ?_⟩
  intro v hv
  by_cases hIn : v ∈ (witnessWord i w).toFinset
  · let S := pts P (witnessWord i w).toFinset
    have hFin : S.Finite := (Finset.finite_toSet _).image _
    have hExt : P.pt v ∈ (convexHull ℝ S).extremePoints ℝ := by
      rw [(position_iff_extreme S hFin).mp (position_of_ccw hC hLen)]
      exact ⟨v, hIn, rfl⟩
    exact not_interior_of_extreme hExt hv
  · have hvSite : (siteName H).symm v ∉ Set.range (hexSites i w) := by
      rintro ⟨j, hj⟩
      apply hIn
      rw [List.mem_toFinset, witnessWord]
      exact List.mem_map.mpr ⟨j, List.mem_finRange _, by simpa [Function.comp_def] using congrArg (siteName H) hj⟩
    exact M.outside i w _ hvSite (by simpa only [Equiv.apply_symm_apply, ← witnessWord_points] using interior_subset hv)

theorem witnessWord_leftmost {P : Input (4 * 2 ^ H)} (M : CrossAnchorModel H P) (i : TerrainVertex H) (w : Witness H) :
    ∀ j ∈ (witnessWord i w).tail, (P.pt (siteName H (.inr (i, 0)))).1 < (P.pt j).1 := by
  intro j hj
  have hList : (witnessWord i w).tail = (List.finRange 5).map (siteName H ∘ hexSites i w ∘ Fin.succ) := rfl
  rw [hList] at hj
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hj
  exact M.leftmost i w k.succ (Fin.succ_pos k)

theorem remotePoint_clockwise {a b c : TerrainVertex H}
    (h : orient ((finiteTerrain H).pt a) ((finiteTerrain H).pt b) ((finiteTerrain H).pt c) < 0) :
    orient (remotePoint a) (remotePoint b) (remotePoint c) < 0 := by
  have hScale : 0 < 20 * ((2 ^ H : ℕ) : ℝ) := by positivity
  have hBox : orient ((boxTerrain (2 ^ H)).pt a) ((boxTerrain (2 ^ H)).pt b) ((boxTerrain (2 ^ H)).pt c) < 0 := by
    rw [box_orient]
    exact div_neg_of_neg_of_pos ((integerTerrain_signs a b c).2 h) hScale
  rw [orient_swap_last] at hBox ⊢
  rw [neg_lt_zero] at hBox ⊢
  exact (InverseTerrain.remote_orientation_positive (boxTerrain (2 ^ H)) box_positive a c b).mpr hBox

theorem placement_anchor_first {scale offset : ℝ} (hs : 0 < scale) (hOffset : 0 < offset)
    (h : PentagonsStable H scale) (i : TerrainVertex H) (w : Witness H) (j : Fin 6) (hj : 0 < j) :
    (placement scale offset (hexSites i w 0)).1 < (placement scale offset (hexSites i w j)).1 := by
  have hm : 0 < (2 : ℝ) ^ H := by positivity
  have hSD := x_order hm hs (arcIndex_pair i) (arcIndex_bounds i true).2
  change ((placement scale offset ∘ hexSites i w) 0).1 < ((placement scale offset ∘ hexSites i w) j).1
  rw [placement_hexSites]
  fin_cases j
  · exact (lt_irrefl _ hj).elim
  all_goals norm_num [hexagon, twin]
  · exact (h.shallow i false w.left).1
  · exact (h.shallow i false w.middle).1
  · exact (h.shallow i false w.right).1
  · exact hSD.trans (lt_add_of_pos_right _ hOffset)
  · exact hSD

theorem placement_intervening {scale offset : ℝ} (hs : 0 < scale) (h : PentagonsStable H scale)
    {i j : TerrainVertex H} (hij : i < j) (w : Witness H) :
    placement scale offset (.inr (i, 2)) ∈ interior (Projection.triangle
      (placement scale offset (.inr (i, 0))) (placement scale offset (.inl w.left))
      (placement scale offset (.inr (j, 2)))) := by
  simp only [placement, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, if_false, if_true]
  exact intervening_arc_inside (by positivity) hs (arcIndex_bounds i false).1 (arcIndex_pair i)
    (arcIndex_separate hij true true) (arcIndex_bounds j true).2 (h.shallow j true w.left).1
    ((h.shallow i false w.left).2.trans (by norm_num)) ((h.shallow i true w.left).2.trans (by norm_num))

theorem placement_mixed_triangle_turn {scale offset : ℝ} (hs : 0 < scale) (h : PentagonsStable H scale)
    {i j : TerrainVertex H} (hij : i < j) (w : Witness H) :
    0 < orient (placement scale offset (.inr (i, 0))) (placement scale offset (.inl w.left))
      (placement scale offset (.inr (j, 2))) := by
  simp only [placement, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, if_false, if_true]
  exact two_arc_turn (by positivity) hs (arcIndex_bounds i false).1 (arcIndex_separate hij false true)
    (arcIndex_bounds j true).2 (h.shallow j true w.left).1 ((h.shallow i false w.left).2.trans (by norm_num))

theorem eventually_inside_triangle {a b c z : ℝ → Point} (ha : ContinuousAt a 0) (hb : ContinuousAt b 0)
    (hc : ContinuousAt c 0) (hz : ContinuousAt z 0) (hPos : 0 < orient (a 0) (b 0) (c 0))
    (hInside : z 0 ∈ interior (Projection.triangle (a 0) (b 0) (c 0))) :
    ∀ᶠ t in 𝓝 (0 : ℝ), z t ∈ interior (Projection.triangle (a t) (b t) (c t)) := by
  obtain ⟨h₁, h₂, h₃⟩ := (Projection.mem_interior_triangle_iff hPos).mp hInside
  filter_upwards [eventually_left_turn ha hb hc hPos, eventually_left_turn ha hb hz h₁,
    eventually_left_turn hb hc hz h₂, eventually_left_turn hc ha hz h₃] with t hA hB hC hD
  exact (Projection.mem_interior_triangle_iff hA).mpr ⟨hB, hC, hD⟩

set_option maxHeartbeats 1000000 in
theorem exists_crossAnchorModel_with (H : ℕ) (extra : (Site H → Point) → Prop)
    (hExtra : ∀ᶠ scale in 𝓝 (0 : ℝ), 0 < scale →
      ∀ᶠ offset in 𝓝 (0 : ℝ), 0 < offset →
        ∀ᶠ t in 𝓝 (0 : ℝ),
          extra (fun z => genericMove (placement scale offset ∘ (siteName H).symm) t (siteName H z))) :
    ∃ P : Input (4 * 2 ^ H), CrossAnchorModel H P ∧ extra (P.pt ∘ siteName H) := by
  classical
  obtain ⟨scale,hs,hP,hScale⟩ := exists_positive_of_eventually_zero ((eventually_pentagons H).and hExtra)
  have hPent := hP hs
  obtain ⟨offset,hOffset,hX,hOff⟩ := exists_positive_of_eventually_zero
    ((eventually_hexagons hs hPent).and (hScale hs))
  have hHex := hX hOffset
  let raw := placement scale offset ∘ (siteName H).symm
  let pos (t : ℝ) (z : Site H) := genericMove raw t (siteName H z)
  have hZero (z : Site H) : pos 0 z = placement scale offset z := by simp [pos, raw, genericMove_zero]
  have hCont (z : Site H) : ContinuousAt (fun t => pos t z) 0 := (genericMove_continuous raw _).continuousAt
  have hTurns : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i (w : Witness H), AllLeftTurns (pos t ∘ hexSites i w) := by
    apply Filter.eventually_all.mpr; intro i
    apply Filter.eventually_all.mpr; intro w
    change ∀ᶠ t in 𝓝 (0 : ℝ), ∀ a b c : Fin 6, a < b → b < c → _
    apply Filter.eventually_all.mpr; intro a
    apply Filter.eventually_all.mpr; intro b
    apply Filter.eventually_all.mpr; intro c
    by_cases h : a < b ∧ b < c
    · have h0 := eventually_left_turn (hCont (hexSites i w a)) (hCont (hexSites i w b)) (hCont (hexSites i w c))
        (by simpa only [hZero, Function.comp_def] using hHex.turns i w h.1 h.2)
      exact h0.mono (fun _ hx _ _ => hx)
    · exact Eventually.of_forall (fun _ hab hbc => (h ⟨hab, hbc⟩).elim)
  have hOutside : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i (w : Witness H) z, z ∉ Set.range (hexSites i w) →
      pos t z ∉ convexHull ℝ (Set.range (pos t ∘ hexSites i w)) := by
    apply Filter.eventually_all.mpr; intro i
    apply Filter.eventually_all.mpr; intro w
    apply Filter.eventually_all.mpr; intro z
    by_cases h : z ∈ Set.range (hexSites i w)
    · exact Eventually.of_forall (fun _ hz => (hz h).elim)
    · have h0 := eventually_outside_hull (fun t j => pos t (hexSites i w j)) (fun t => pos t z) 0
        (fun j => hCont (hexSites i w j)) (hCont z) (by simpa only [hZero, Function.comp_def] using hHex.outside i w z h)
      exact h0.mono (fun _ hx _ => hx)
  have hFirst : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i (w : Witness H) j, (0 : Fin 6) < j →
      (pos t (hexSites i w 0)).1 < (pos t (hexSites i w j)).1 := by
    apply Filter.eventually_all.mpr; intro i
    apply Filter.eventually_all.mpr; intro w
    apply Filter.eventually_all.mpr; intro j
    by_cases h : (0 : Fin 6) < j
    · have hc := (hCont (hexSites i w j)).fst.sub (hCont (hexSites i w 0)).fst
      have h0 := eventually_positive_of_continuousAt_zero hc (sub_pos.mpr (by
        simpa only [hZero] using placement_anchor_first hs hOffset hPent i w j h))
      exact h0.mono (fun _ hx _ => sub_pos.mp hx)
    · exact Eventually.of_forall (fun _ hh => (h hh).elim)
  have hRemote : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ a b c : TerrainVertex H,
      orient ((finiteTerrain H).pt a) ((finiteTerrain H).pt b) ((finiteTerrain H).pt c) < 0 →
      orient (pos t (.inl a)) (pos t (.inl b)) (pos t (.inl c)) < 0 := by
    apply Filter.eventually_all.mpr; intro a
    apply Filter.eventually_all.mpr; intro b
    apply Filter.eventually_all.mpr; intro c
    by_cases h : orient ((finiteTerrain H).pt a) ((finiteTerrain H).pt b) ((finiteTerrain H).pt c) < 0
    · have h0 : 0 < orient (pos 0 (.inl a)) (pos 0 (.inl c)) (pos 0 (.inl b)) := by
        simp only [hZero, placement]
        rw [orient_swap_last]
        exact neg_pos.mpr (remotePoint_clockwise h)
      exact (eventually_left_turn (hCont (.inl a)) (hCont (.inl c)) (hCont (.inl b)) h0).mono
        (fun t ht _ => by rw [orient_swap_last]; exact neg_neg_of_pos ht)
    · exact Eventually.of_forall (fun _ hh => (h hh).elim)
  have hMixed : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j : TerrainVertex H, i < j → ∀ w : Witness H,
      pos t (.inr (i, 2)) ∈ interior (Projection.triangle
        (pos t (.inr (i, 0))) (pos t (.inl w.left)) (pos t (.inr (j, 2)))) := by
    apply Filter.eventually_all.mpr; intro i
    apply Filter.eventually_all.mpr; intro j
    by_cases h : i < j
    · have hf : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ w : Witness H,
          pos t (.inr (i, 2)) ∈ interior (Projection.triangle
            (pos t (.inr (i, 0))) (pos t (.inl w.left)) (pos t (.inr (j, 2)))) := by
        apply Filter.eventually_all.mpr; intro w
        exact eventually_inside_triangle (hCont (.inr (i, 0))) (hCont (.inl w.left)) (hCont (.inr (j, 2))) (hCont (.inr (i, 2)))
          (by simpa only [hZero] using placement_mixed_triangle_turn (offset := offset) hs hPent h w)
          (by simpa only [hZero] using placement_intervening (offset := offset) hs hPent h w)
      exact hf.mono (fun _ hx _ => hx)
    · exact Eventually.of_forall (fun _ hh => (h hh).elim)
  obtain ⟨t, ht, hGeneric, h₁, h₂, h₃, h₄, h₅, hExtra'⟩ := exists_positive_of_eventually_zero
    ((eventually_genericMove raw).and (hTurns.and (hOutside.and (hFirst.and (hRemote.and (hMixed.and (hOff hOffset)))))))
  obtain ⟨hx, hGP⟩ := hGeneric ht
  let P : Input (4 * 2 ^ H) := ⟨genericMove raw t, fun _ _ he => hx (congrArg Prod.fst he)⟩
  exact ⟨P,⟨hGP,hx,h₁,h₂,h₃,h₄,fun {i j} => h₅ i j⟩,hExtra'⟩

theorem exists_crossAnchorModel (H : ℕ) : ∃ P : Input (4 * 2 ^ H), CrossAnchorModel H P := by
  obtain ⟨P,M,_⟩ := exists_crossAnchorModel_with H (fun _ => True)
    (Eventually.of_forall fun _ _ => Eventually.of_forall fun _ _ => Eventually.of_forall fun _ => trivial)
  exact ⟨P,M⟩

theorem crossAnchor_emissions {P : Input (4 * 2 ^ H)} (M : CrossAnchorModel H P)
    {N : Type*} [Fintype N] (D : LabeledDAG N (Fin (4 * 2 ^ H)))
    (hAccept : ∀ i w, D.Spells (witnessWord i w))
    (hSound : ∀ vs, D.Spells vs → CCW P vs ∧ IsEmptyHull P vs.toFinset) :
    ((2 : ℝ) ^ H) * (((H - 6 : ℕ) : ℝ) * ((2 : ℝ) ^ (H - 7) / 20)) ≤
      (Fintype.card {v : N // (D.label v).isSome} : ℝ) := by
  have hForbidTurn (i j : TerrainVertex H) (u v : Witness H)
      (hTurn : orient ((finiteTerrain H).pt u.left) ((finiteTerrain H).pt u.middle) ((finiteTerrain H).pt v.right) < 0)
      (hSpells : D.Spells ((witnessFamily H).cross (i, u) (j, v))) : False := by
    let p := siteName H (.inl u.left)
    let b := siteName H (.inl u.middle)
    let q := siteName H (.inl v.right)
    have hSub : List.Sublist [p, b, q] ((witnessFamily H).cross (i, u) (j, v)) :=
      .cons _ (.cons₂ _ (.cons₂ _ (.cons₂ _ (List.nil_sublist _))))
    exact (M.remoteTurn u.left u.middle v.right hTurn).not_gt ((hSound _ hSpells).1 p b q hSub)
  have hForbidMixed (i j : TerrainVertex H) (hij : i < j) (w : Witness H)
      (hSpells : D.Spells ((witnessFamily H).cross (i, w) (j, w))) : False := by
    let xs := (witnessFamily H).cross (i, w) (j, w)
    have hFirst : siteName H (.inr (i, 0)) ∈ xs.toFinset := by simp [xs, witnessFamily, SpliceFamily.cross]
    have hRemote : siteName H (.inl w.left) ∈ xs.toFinset := by simp [xs, witnessFamily, SpliceFamily.cross]
    have hLast : siteName H (.inr (j, 2)) ∈ xs.toFinset := by simp [xs, witnessFamily, SpliceFamily.cross]
    exact interior_triangle_forbids_empty hFirst hRemote hLast (M.mixed hij w) (hSound _ hSpells).2
  have hCount := (witnessFamily H).lower_bound D (fun ⟨i, w⟩ => hAccept i w) (by
    rintro ⟨i, u⟩ ⟨j, v⟩ hNe hMid ⟨hIJ, hJI⟩
    have hm : u.middle = v.middle := Sum.inl.inj ((siteName H).injective hMid)
    by_cases hEq : u = v
    · subst v
      have hIJNe : i ≠ j := fun he => hNe (Prod.ext he rfl)
      rcases lt_or_gt_of_ne hIJNe with hl | hr
      · exact hForbidMixed i j hl u hIJ
      · exact hForbidMixed j i hr u hJI
    · rcases cross_negative u v hEq hm with hUV | hVU
      · exact hForbidTurn i j u v hUV hIJ
      · exact hForbidTurn j i v u hVU hJI)
  have hReal : ((2 : ℝ) ^ H) * (Fintype.card (Witness H) : ℝ) ≤ (Fintype.card {v : N // (D.label v).isSome} : ℝ) := by
    simp only [Fintype.card_prod, TerrainVertex, Fintype.card_fin] at hCount
    exact_mod_cast hCount
  exact (mul_le_mul_of_nonneg_left (witness_card H) (by positivity)).trans hReal

def StandardHexagon {n : ℕ} (P : Input n) (vs : List (Fin n)) : Prop :=
  vs.length = 6 ∧ vs.Nodup ∧ CCW P vs ∧ InEmptyConvexPosition P vs.toFinset ∧
    ∀ v ∈ vs.tail, ∀ first ∈ vs.head?, (P.pt first).1 < (P.pt v).1

theorem witnessWord_standard {P : Input (4 * 2 ^ H)} (M : CrossAnchorModel H P)
    (i : TerrainVertex H) (w : Witness H) : StandardHexagon P (witnessWord i w) := by
  have hLen : (witnessWord i w).length = 6 := by simp [witnessWord]
  obtain ⟨hCcw, hEmpty⟩ := witnessWord_empty M i w
  have hNo : (witnessWord i w).Nodup :=
    (List.nodup_finRange 6).map ((siteName H).injective.comp (hexSites_injective i w))
  refine ⟨hLen, hNo, hCcw, hEmpty, ?_⟩
  intro v hv first hFirst
  have hHead : (witnessWord i w).head? = some (siteName H (.inr (i, 0))) := rfl
  rw [hHead] at hFirst
  have hEq : first = siteName H (.inr (i, 0)) := (Option.mem_some_iff.mp hFirst).symm
  simpa only [hEq] using witnessWord_leftmost M i w v hv

theorem exists_emptyHexagon_crossAnchor_lower_bound (H : ℕ) :
    ∃ P : Input (4 * 2 ^ H), Projection.GeneralPosition P ∧ Function.Injective (fun v => (P.pt v).1) ∧
      ∀ (N : Type) [Fintype N] (D : LabeledDAG N (Fin (4 * 2 ^ H))),
        D.Represents (StandardHexagon P) →
        ((2 : ℝ) ^ H) * (((H - 6 : ℕ) : ℝ) * ((2 : ℝ) ^ (H - 7) / 20)) ≤
          (Fintype.card {v : N // (D.label v).isSome} : ℝ) := by
  obtain ⟨P, M⟩ := exists_crossAnchorModel H
  refine ⟨P, M.generalPosition, M.distinctX, fun N _ D hD => crossAnchor_emissions M D ?_ ?_⟩
  · exact fun i w => (hD _).mpr (witnessWord_standard M i w)
  · intro vs hv
    have h := (hD vs).mp hv
    exact ⟨h.2.2.1, h.2.2.2.1.2⟩

theorem fixedAnchor_emissions {P : Input (4 * 2 ^ H)} (M : CrossAnchorModel H P) (i : TerrainVertex H)
    {N : Type*} [Fintype N] (D : LabeledDAG N (Fin (4 * 2 ^ H)))
    (hAccept : ∀ w, D.Spells (witnessWord i w)) (hSound : ∀ vs, D.Spells vs → CCW P vs) :
    ((H - 6 : ℕ) : ℝ) * ((2 : ℝ) ^ (H - 7) / 20) ≤ (Fintype.card {v : N // (D.label v).isSome} : ℝ) := by
  let F : SpliceFamily (Witness H) (Fin (4 * 2 ^ H)) :=
    ⟨fun w => (witnessFamily H).before (i, w), fun w => (witnessFamily H).middle (i, w),
      fun w => (witnessFamily H).after (i, w)⟩
  have hBad (u v : Witness H)
      (hTurn : orient ((finiteTerrain H).pt u.left) ((finiteTerrain H).pt u.middle) ((finiteTerrain H).pt v.right) < 0)
      (hSpells : D.Spells (F.cross u v)) : False := by
    let p := siteName H (.inl u.left)
    let b := siteName H (.inl u.middle)
    let q := siteName H (.inl v.right)
    have hSub : List.Sublist [p, b, q] (F.cross u v) := .cons _ (.cons₂ _ (.cons₂ _ (.cons₂ _ (List.nil_sublist _))))
    exact (M.remoteTurn u.left u.middle v.right hTurn).not_gt (hSound _ hSpells p b q hSub)
  have hC := F.lower_bound D hAccept (by
    intro u v hNe hMid hBoth
    have hm : u.middle = v.middle := Sum.inl.inj ((siteName H).injective hMid)
    rcases cross_negative u v hNe hm with hUV | hVU
    · exact hBad u v hUV hBoth.1
    · exact hBad v u hVU hBoth.2)
  exact (witness_card H).trans (by exact_mod_cast hC)

theorem exists_emptyHexagon_fixedAnchor_lower_bound (H : ℕ) :
    ∃ (P : Input (4 * 2 ^ H)) (p : Fin (4 * 2 ^ H)), Projection.GeneralPosition P ∧
      ∀ (N : Type) [Fintype N] (D : LabeledDAG N (Fin (4 * 2 ^ H))),
        D.Represents (fun word => StandardHexagon P word ∧ word.head? = some p) →
        ((H - 6 : ℕ) : ℝ) * ((2 : ℝ) ^ (H - 7) / 20) ≤
          (Fintype.card {v : N // (D.label v).isSome} : ℝ) := by
  obtain ⟨P, M⟩ := exists_crossAnchorModel H
  let i : TerrainVertex H := ⟨0, by positivity⟩
  refine ⟨P, siteName H (.inr (i, 0)), M.generalPosition, fun N _ D hD => fixedAnchor_emissions M i D ?_ ?_⟩
  · exact fun w => (hD _).mpr ⟨witnessWord_standard M i w, rfl⟩
  · exact fun w hw => ((hD w).mp hw).1.2.2.1

end
end ConvexLean.AnchorArc
