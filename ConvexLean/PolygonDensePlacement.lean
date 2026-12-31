import ConvexLean.PolygonDenseFrontier

/-! The strict fan inequalities survive the same finite perturbations as the witnesses. -/

noncomputable section
namespace ConvexLean.PolygonDenseLower

open AnchorArc Filter
open scoped Topology

abbrev Near (H : ℕ) := TerrainVertex H × Fin 3

def nearName {H : ℕ} (z : Near H) : Site H :=
  .inr (z.1,if z.2 = 0 then 0 else if z.2 = 1 then 2 else 1)

def nearKey {H : ℕ} (z : Near H) : Fin (2^H*3) := finProdFinEquiv z

private theorem nearKey_val {H : ℕ} (z : Near H) : (nearKey z).val = 3*z.1.val+z.2.val := by
  change z.2.val+3*z.1.val = _
  exact Nat.add_comm _ _

private def upperRole (r : Fin 3) : Bool := decide (r ≠ 0)

private def nearParam {H : ℕ} (z : Near H) : ℝ := arcIndex z.1 (upperRole z.2)

private theorem nearParam_bounds {H : ℕ} (z : Near H) :
    0 ≤ nearParam z ∧ nearParam z ≤ 2*(2 : ℝ)^H := arcIndex_bounds z.1 (upperRole z.2)

private theorem nearParam_cases {H : ℕ} {z u : Near H} (h : nearKey z < nearKey u) :
    nearParam z < nearParam u ∨ ∃ i : TerrainVertex H, z = (i,1) ∧ u = (i,2) := by
  have hk : (nearKey z).val < (nearKey u).val := h
  rw [nearKey_val,nearKey_val] at hk
  have hz := z.2.isLt
  have hu := u.2.isLt
  have hIndex : z.1.val ≤ u.1.val := by omega
  rcases lt_or_eq_of_le hIndex with hlt | he
  · exact Or.inl (arcIndex_separate (show z.1 < u.1 from hlt) _ _)
  · have hRoles : z.2.val < u.2.val := by omega
    have hI : z.1 = u.1 := Fin.ext he
    by_cases h0 : z.2 = 0
    · have hU0 : u.2 ≠ 0 := by intro he; rw [he,h0] at hRoles; exact (lt_irrefl _ hRoles)
      refine Or.inl ?_
      have hZB : upperRole z.2 = false := by rw [h0]; decide
      have hUB : upperRole u.2 = true := by simp [upperRole,hU0]
      rw [nearParam,nearParam,hZB,hUB,hI]
      exact arcIndex_pair _
    · have hz0 : z.2.val ≠ 0 := fun hE => h0 (Fin.ext hE)
      have hZ : z.2 = 1 := Fin.ext (by change z.2.val = 1; omega)
      have hU : u.2 = 2 := Fin.ext (by change u.2.val = 2; omega)
      exact Or.inr ⟨u.1,Prod.ext hI hZ,Prod.ext rfl hU⟩

private theorem placement_zero_near {H : ℕ} (scale : ℝ) (z : Near H) :
    placement scale 0 (nearName z) = arcEndpoint scale z.1 (upperRole z.2) := by
  obtain ⟨i,r⟩ := z
  have hVal : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 := by have := r.isLt; omega
  rcases hVal with h0 | h1 | h2
  · obtain rfl : r = 0 := Fin.ext h0
    rfl
  · obtain rfl : r = 1 := Fin.ext h1
    rfl
  · obtain rfl : r = 2 := Fin.ext h2
    simp [nearName,placement,twin,upperRole]

structure OrderedPlacement (H : ℕ) (pos : Site H → Point) : Prop where
  nearX : ∀ z u : Near H, nearKey z < nearKey u → (pos (nearName z)).1 < (pos (nearName u)).1
  separated : ∀ (z : Near H) (k : TerrainVertex H), (pos (nearName z)).1 < (pos (.inl k)).1
  slopes : ∀ (z u : Near H) (k : TerrainVertex H), nearKey z < nearKey u →
    0 < orient (pos (nearName z)) (pos (.inl k)) (pos (nearName u))
  angular : ∀ (z : Near H) (j k : TerrainVertex H), j < k →
    0 < orient (pos (nearName z)) (pos (.inl j)) (pos (.inl k))

private theorem eventually_ordered {H : ℕ} {pos : ℝ → Site H → Point}
    (hCont : ∀ z, ContinuousAt (fun t => pos t z) 0) (h0 : OrderedPlacement H (pos 0)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), OrderedPlacement H (pos t) := by
  have hX : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z u : Near H, nearKey z < nearKey u →
      (pos t (nearName z)).1 < (pos t (nearName u)).1 := by
    apply Filter.eventually_all.mpr; intro z
    apply Filter.eventually_all.mpr; intro u
    by_cases h : nearKey z < nearKey u
    · exact (eventually_positive_of_continuousAt_zero
        ((hCont (nearName u)).fst.sub (hCont (nearName z)).fst) (sub_pos.mpr (h0.nearX z u h))).mono
        (fun _ ht _ => sub_pos.mp ht)
    · exact Eventually.of_forall fun _ ht => (h ht).elim
  have hSep : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ (z : Near H) (k : TerrainVertex H),
      (pos t (nearName z)).1 < (pos t (.inl k)).1 := by
    apply Filter.eventually_all.mpr; intro z
    apply Filter.eventually_all.mpr; intro k
    exact (eventually_positive_of_continuousAt_zero
      ((hCont (.inl k)).fst.sub (hCont (nearName z)).fst) (sub_pos.mpr (h0.separated z k))).mono
      (fun _ ht => sub_pos.mp ht)
  have hSlopes : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ (z u : Near H) (k : TerrainVertex H), nearKey z < nearKey u →
      0 < orient (pos t (nearName z)) (pos t (.inl k)) (pos t (nearName u)) := by
    apply Filter.eventually_all.mpr; intro z
    apply Filter.eventually_all.mpr; intro u
    apply Filter.eventually_all.mpr; intro k
    by_cases h : nearKey z < nearKey u
    · exact (eventually_left_turn (hCont (nearName z)) (hCont (.inl k)) (hCont (nearName u))
        (h0.slopes z u k h)).mono (fun _ ht _ => ht)
    · exact Eventually.of_forall fun _ ht => (h ht).elim
  have hAng : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ (z : Near H) (j k : TerrainVertex H), j < k →
      0 < orient (pos t (nearName z)) (pos t (.inl j)) (pos t (.inl k)) := by
    apply Filter.eventually_all.mpr; intro z
    apply Filter.eventually_all.mpr; intro j
    apply Filter.eventually_all.mpr; intro k
    by_cases h : j < k
    · exact (eventually_left_turn (hCont (nearName z)) (hCont (.inl j)) (hCont (.inl k))
        (h0.angular z j k h)).mono (fun _ ht _ => ht)
    · exact Eventually.of_forall fun _ ht => (h ht).elim
  filter_upwards [hX,hSep,hSlopes,hAng] with t hx hs hSl hA
  exact ⟨hx,hs,hSl,hA⟩

private theorem slope_origin_strict {H : ℕ} {j k : TerrainVertex H} (h : j < k) :
    slope (0 : Point) (remotePoint j) < slope (0 : Point) (remotePoint k) := by
  have hRead (v : TerrainVertex H) : slope (0 : Point) (remotePoint v) =
      (((v.val : ℝ)+1)/(20*((2^H : ℕ) : ℝ))) := by
    exact congrArg Prod.fst (InverseTerrain.project_inverse (p := (0 : Point)) (box_positive v))
  rw [hRead,hRead]
  have hOrd : (j.val : ℝ) < (k.val : ℝ) := by exact_mod_cast h
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

private theorem scale_conditions (H : ℕ) : ∀ᶠ scale in 𝓝 (0 : ℝ),
    (∀ (i : TerrainVertex H) (right : Bool) (k : TerrainVertex H),
      (arcEndpoint scale i right).1 < (remotePoint k).1 ∧ slope (arcEndpoint scale i right) (remotePoint k) < 1) ∧
    ∀ (i : TerrainVertex H) (right : Bool) (j k : TerrainVertex H), j < k →
      0 < orient (arcEndpoint scale i right) (remotePoint j) (remotePoint k) := by
  have hShallow : ∀ᶠ scale in 𝓝 (0 : ℝ), ∀ (i : TerrainVertex H) (right : Bool) (k : TerrainVertex H),
      (arcEndpoint scale i right).1 < (remotePoint k).1 ∧ slope (arcEndpoint scale i right) (remotePoint k) < 1 := by
    apply Filter.eventually_all.mpr; intro i
    apply Filter.eventually_all.mpr; intro right
    apply Filter.eventually_all.mpr; intro k
    exact eventual_shallow _ _ (remote_positive k) ((remote_shallow k).trans (by norm_num))
  have hAng : ∀ᶠ scale in 𝓝 (0 : ℝ), ∀ (i : TerrainVertex H) (right : Bool) (j k : TerrainVertex H), j < k →
      0 < orient (arcEndpoint scale i right) (remotePoint j) (remotePoint k) := by
    apply Filter.eventually_all.mpr; intro i
    apply Filter.eventually_all.mpr; intro right
    apply Filter.eventually_all.mpr; intro j
    apply Filter.eventually_all.mpr; intro k
    by_cases h : j < k
    · have h0 : 0 < orient (arcEndpoint 0 i right) (remotePoint j) (remotePoint k) := by
        have hz : arcEndpoint 0 i right = (0 : Point) := by simp [arcEndpoint,point]
        rw [hz]
        exact (Projection.orient_anchor_pos_iff (remote_positive j) (remote_positive k)).mpr
          (slope_origin_strict h)
      have hC : ContinuousAt (fun scale => arcEndpoint scale i right) 0 := by
        unfold arcEndpoint point
        fun_prop
      exact (eventually_left_turn (b := fun _ => remotePoint j) (c := fun _ => remotePoint k)
        hC continuousAt_const continuousAt_const h0).mono (fun _ ht _ => ht)
    · exact Eventually.of_forall fun _ ht => (h ht).elim
  exact hShallow.and hAng

private theorem offset_conditions {H : ℕ} {scale : ℝ} (hs : 0 < scale)
    (hShallow : ∀ (i : TerrainVertex H) (r : Bool) (k : TerrainVertex H),
      (arcEndpoint scale i r).1 < (remotePoint k).1 ∧ slope (arcEndpoint scale i r) (remotePoint k) < 1)
    (hAng : ∀ (i : TerrainVertex H) (r : Bool) (j k : TerrainVertex H), j < k →
      0 < orient (arcEndpoint scale i r) (remotePoint j) (remotePoint k)) :
    ∀ᶠ offset in 𝓝 (0 : ℝ), 0 < offset → OrderedPlacement H (placement scale offset) := by
  let pos (t : ℝ) (z : Site H) := placement scale t z
  have hC (z : Site H) : ContinuousAt (fun t => pos t z) 0 := (placement_continuous scale z).continuousAt
  have hArc (z : Near H) : pos 0 (nearName z) = point (2^H) scale (nearParam z) := placement_zero_near scale z
  have hPair (z u : Near H) (h : nearParam z < nearParam u) : (pos 0 (nearName z)).1 < (pos 0 (nearName u)).1 := by
    rw [hArc,hArc]
    exact x_order (by positivity) hs h (nearParam_bounds u).2
  have hSh (z : Near H) (k : TerrainVertex H) :
      (pos 0 (nearName z)).1 < (pos 0 (.inl k)).1 ∧ slope (pos 0 (nearName z)) (pos 0 (.inl k)) < 1 := by
    change (placement scale 0 (nearName z)).1 < (remotePoint k).1 ∧
      slope (placement scale 0 (nearName z)) (remotePoint k) < 1
    rw [placement_zero_near]
    exact hShallow z.1 (upperRole z.2) k
  have hX : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z u : Near H, nearKey z < nearKey u → 0 < t →
      (pos t (nearName z)).1 < (pos t (nearName u)).1 := by
    apply Filter.eventually_all.mpr; intro z
    apply Filter.eventually_all.mpr; intro u
    by_cases h : nearKey z < nearKey u
    · rcases nearParam_cases h with hStrict | ⟨i,rfl,rfl⟩
      · exact (eventually_positive_of_continuousAt_zero
          ((hC (nearName u)).fst.sub (hC (nearName z)).fst) (sub_pos.mpr (hPair z u hStrict))).mono
          (fun _ ht _ _ => sub_pos.mp ht)
      · exact Eventually.of_forall fun t _ ht => by
          change (arcEndpoint scale i true).1 < (twin (arcEndpoint scale i true) t).1
          simpa [twin] using lt_add_of_pos_right (arcEndpoint scale i true).1 ht
    · exact Eventually.of_forall fun _ ht _ => (h ht).elim
  have hSep : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ (z : Near H) (k : TerrainVertex H),
      (pos t (nearName z)).1 < (pos t (.inl k)).1 := by
    apply Filter.eventually_all.mpr; intro z
    apply Filter.eventually_all.mpr; intro k
    exact (eventually_positive_of_continuousAt_zero
      ((hC (.inl k)).fst.sub (hC (nearName z)).fst) (sub_pos.mpr (hSh z k).1)).mono
      (fun _ ht => sub_pos.mp ht)
  have hSlopes : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ (z u : Near H) (k : TerrainVertex H), nearKey z < nearKey u → 0 < t →
      0 < orient (pos t (nearName z)) (pos t (.inl k)) (pos t (nearName u)) := by
    apply Filter.eventually_all.mpr; intro z
    apply Filter.eventually_all.mpr; intro u
    apply Filter.eventually_all.mpr; intro k
    by_cases h : nearKey z < nearKey u
    · rcases nearParam_cases h with hStrict | ⟨i,rfl,rfl⟩
      · have hSteep : 2 < slope (pos 0 (nearName z)) (pos 0 (nearName u)) := by
          rw [hArc,hArc]
          exact steep_secant (by positivity) hs (nearParam_bounds z).1 hStrict (nearParam_bounds u).2
        have hTurn : 0 < orient (pos 0 (nearName z)) (pos 0 (.inl k)) (pos 0 (nearName u)) :=
          (Projection.orient_anchor_pos_iff (hSh z k).1 (hPair z u hStrict)).mpr
            ((hSh z k).2.trans ((by norm_num : (1 : ℝ) < 2).trans hSteep))
        exact (eventually_left_turn (hC (nearName z)) (hC (.inl k)) (hC (nearName u)) hTurn).mono
          (fun _ ht _ _ => ht)
      · exact Eventually.of_forall fun t _ ht => by
          change 0 < orient (arcEndpoint scale i true) (remotePoint k) (twin (arcEndpoint scale i true) t)
          rw [orient_cycle]
          exact twin_after_remote ht (hShallow i true k).1 (hShallow i true k).2
    · exact Eventually.of_forall fun _ ht _ => (h ht).elim
  have hAngles : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ (z : Near H) (j k : TerrainVertex H), j < k →
      0 < orient (pos t (nearName z)) (pos t (.inl j)) (pos t (.inl k)) := by
    apply Filter.eventually_all.mpr; intro z
    apply Filter.eventually_all.mpr; intro j
    apply Filter.eventually_all.mpr; intro k
    by_cases h : j < k
    · have hAt : 0 < orient (pos 0 (nearName z)) (pos 0 (.inl j)) (pos 0 (.inl k)) := by
        change 0 < orient (placement scale 0 (nearName z)) (remotePoint j) (remotePoint k)
        rw [placement_zero_near]
        exact hAng z.1 (upperRole z.2) j k h
      exact (eventually_left_turn (hC (nearName z)) (hC (.inl j)) (hC (.inl k)) hAt).mono
        (fun _ ht _ => ht)
    · exact Eventually.of_forall fun _ ht => (h ht).elim
  filter_upwards [hX,hSep,hSlopes,hAngles] with t hx hsep hsl ha ht
  exact ⟨fun z u h => hx z u h ht,hsep,fun z u k h => hsl z u k h ht,ha⟩

private theorem eventual_dense_placement (H : ℕ) :
    ∀ᶠ scale in 𝓝 (0 : ℝ), 0 < scale →
      ∀ᶠ offset in 𝓝 (0 : ℝ), 0 < offset →
        ∀ᶠ t in 𝓝 (0 : ℝ),
          OrderedPlacement H (fun z => genericMove (placement scale offset ∘ (siteName H).symm) t (siteName H z)) := by
  filter_upwards [scale_conditions H] with scale hk hs
  filter_upwards [offset_conditions hs hk.1 hk.2] with offset h' hoff
  let raw := placement scale offset ∘ (siteName H).symm
  let pos (t : ℝ) (z : Site H) := genericMove raw t (siteName H z)
  have hEq : pos 0 = placement scale offset := by
    funext z
    simp [pos,raw,genericMove_zero]
  have hZero : OrderedPlacement H (pos 0) := by rw [hEq]; exact h' hoff
  exact eventually_ordered (fun z => (genericMove_continuous raw _).continuousAt) hZero

private def nearAt {H : ℕ} (p : Site H → Point) (i : ℕ) : Point :=
  if h : i < 2^H*3 then p (nearName (finProdFinEquiv.symm ⟨i,h⟩)) else 0

private def remoteAt {H : ℕ} (p : Site H → Point) (j : ℕ) : Point :=
  if h : j < 2^H then p (.inl ⟨j,h⟩) else 0

private theorem nearAt_read {H : ℕ} (p : Site H → Point) (z : Near H) :
    nearAt p (nearKey z).val = p (nearName z) := by
  rw [nearAt,dif_pos (nearKey z).isLt]
  exact congrArg (p ∘ nearName) (finProdFinEquiv.symm_apply_apply z)

private theorem code_near {H : ℕ} {i : ℕ} (hi : i ≤ nearLimit H) :
    ∃ z : Near H, (nearKey z).val = i := by
  have hp : 0 < (2 : ℕ)^H := Nat.pow_pos (by decide)
  have hh : i < 2^H*3 := by unfold nearLimit at hi; omega
  exact ⟨finProdFinEquiv.symm ⟨i,hh⟩,congrArg Fin.val (finProdFinEquiv.apply_symm_apply ⟨i,hh⟩)⟩

private theorem code_remote {H : ℕ} {j : ℕ} (hj : j ≤ remoteLimit H) : j < 2^H := by
  have hp : 0 < (2 : ℕ)^H := Nat.pow_pos (by decide)
  unfold remoteLimit at hj
  omega

private theorem remoteAt_read {H : ℕ} (p : Site H → Point) {j : ℕ} (hj : j < 2^H) :
    remoteAt p j = p (.inl ⟨j,hj⟩) := dif_pos hj

def OrderedPlacement.toDenseFan {H : ℕ} {P : Input (4*2^H)} (T : OrderedPlacement H (P.pt ∘ siteName H)) :
    DenseFan H P := by
  let p := P.pt ∘ siteName H
  refine ⟨nearAt p,remoteAt p,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    have h := nearAt_read p (i,(0 : Fin 3))
    rw [nearKey_val] at h
    change nearAt p (3*i.val+0) = P.pt (siteName H (.inr (i,0))) at h
    simpa only [Nat.add_zero] using h
  · intro i
    have h := nearAt_read p (i,(1 : Fin 3))
    rw [nearKey_val] at h
    exact h
  · intro i
    have h := nearAt_read p (i,(2 : Fin 3))
    rw [nearKey_val] at h
    exact h
  · intro i
    exact remoteAt_read p i.isLt
  · intro i j hij hj
    obtain ⟨u,hu⟩ := code_near (hij.le.trans hj)
    obtain ⟨v,hv⟩ := code_near hj
    rw [← hu,← hv,nearAt_read,nearAt_read]
    exact T.nearX u v (show (nearKey u).val < (nearKey v).val by rwa [hu,hv])
  · intro i j hi hj
    obtain ⟨u,hu⟩ := code_near hi
    rw [← hu,nearAt_read,remoteAt_read p (code_remote hj)]
    exact T.separated u ⟨j,code_remote hj⟩
  · intro i j k hij hj hk
    obtain ⟨u,hu⟩ := code_near (hij.le.trans hj)
    obtain ⟨v,hv⟩ := code_near hj
    rw [← hu,← hv,nearAt_read,nearAt_read,remoteAt_read p (code_remote hk)]
    let w : TerrainVertex H := ⟨k,code_remote hk⟩
    have hOrder : nearKey u < nearKey v := show (nearKey u).val < (nearKey v).val by rwa [hu,hv]
    exact (Projection.orient_anchor_pos_iff (T.separated u w) (T.nearX u v hOrder)).mp
      (T.slopes u v w hOrder)
  · intro i j k hi hjk hk
    obtain ⟨u,hu⟩ := code_near hi
    rw [← hu,nearAt_read,remoteAt_read p (code_remote (hjk.le.trans hk)),remoteAt_read p (code_remote hk)]
    exact T.angular u ⟨j,code_remote (hjk.le.trans hk)⟩ ⟨k,code_remote hk⟩ hjk

theorem exists_dense_fan (H : ℕ) :
    ∃ P : Input (4*2^H), CrossAnchorModel H P ∧ Nonempty (DenseFan H P) := by
  obtain ⟨P,M,hP⟩ := exists_crossAnchorModel_with H (OrderedPlacement H) (eventual_dense_placement H)
  exact ⟨P,M,⟨hP.toDenseFan⟩⟩

theorem exists_dense_visibility_lower_bound (H : ℕ) (hH : 12 ≤ H) :
    ∃ P : Input (4*2^H), ∃ R : Set Point,
      Projection.GeneralPosition P ∧ Function.Injective (fun i => (P.pt i).1) ∧
      IsCompact R ∧ (∀ i, P.pt i ∈ frontier R) ∧ IsPreconnected Rᶜ ∧
      3*(2^H)^2 ≤ Fintype.card (Edges P R) ∧
      ∀ (N : Type) [Fintype N] (D : PathRepresentation.LabeledDAG N (Fin (4*2^H))),
        D.Represents (PolygonVisibility.CanonicalVisibilityWord P R) →
        (Fintype.card (Edges P R) : ℝ)*((4*2^H : ℕ).log2 : ℝ)/163840 ≤
          (Fintype.card {v : N // (D.label v).isSome} : ℝ) := by
  obtain ⟨P,M,⟨F⟩⟩ := exists_dense_fan H
  have h0 : 0 < H := by omega
  have hPow : 1 < (2 : ℕ)^H := one_lt_pow₀ (by decide) h0.ne'
  have hR : 0 < remoteLimit H := by unfold remoteLimit; omega
  refine ⟨P,F.region,M.generalPosition,M.distinctX,F.region_compact,F.frontier_sites hR,F.region_exterior hR,
    edges_lower (F.cross_edges h0),?_⟩
  intro N _ D hD
  exact (F.lower_bound M hH D hD).2

end ConvexLean.PolygonDenseLower
