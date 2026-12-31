import ConvexLean.PolygonDenseFan
import ConvexLean.PolygonDenseExterior

/-! Outward continuations of boundary rays certify frontier sites. -/

noncomputable section
namespace ConvexLean.PolygonDenseLower

open Projection (triangle mem_triangle_iff)
open scoped Topology

private def beyond (p v : Point) (t : ℝ) : Point := v+t • (v-p)

private theorem orient_beyond_start (p a v : Point) (t : ℝ) :
    orient p a (beyond p v t) = (1+t)*orient p a v := by
  simp only [orient,beyond,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

private theorem orient_beyond_end (a p v : Point) (t : ℝ) :
    orient a p (beyond p v t) = (1+t)*orient a p v := by
  rw [orient_swap a p,orient_beyond_start,orient_swap p a v]
  ring

private theorem beyond_corner (p a b : Point) (t : ℝ) :
    orient a b (beyond p a t) = -t*orient p a b ∧
    orient a b (beyond p b t) = -t*orient p a b := by
  constructor <;> simp only [orient,beyond,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

private theorem fan_beyond (p : Point) (V : ℕ → Point) {r i j : ℕ} (hi : i ≤ r) (hj : j < r)
    (hTurn : ∀ a b, a < b → b ≤ r → 0 < orient p (V a) (V b)) {t : ℝ} (ht : 0 < t) :
    beyond p (V i) t ∉ triangle p (V j) (V (j+1)) := by
  intro hMem
  have hPos := hTurn j (j+1) (Nat.lt_succ_self _) (Nat.succ_le_of_lt hj)
  obtain ⟨h₁,h₂,h₃⟩ := (mem_triangle_iff hPos).mp hMem
  rcases lt_trichotomy i j with h | he | h
  · have hNeg : orient p (V j) (V i) < 0 := by
      rw [orient_swap_last]
      exact neg_neg_of_pos (hTurn i j h hj.le)
    rw [orient_beyond_start] at h₁
    exact (mul_neg_of_pos_of_neg (by linarith) hNeg).not_ge h₁
  · subst i
    rw [(beyond_corner p (V j) (V (j+1)) t).1] at h₂
    exact (mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht) hPos).not_ge h₂
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with he | h'
    · rw [← he,(beyond_corner p (V j) (V (j+1)) t).2] at h₂
      exact (mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht) hPos).not_ge h₂
    · have hNeg : orient (V (j+1)) p (V i) < 0 := by
        rw [orient_swap]
        exact neg_neg_of_pos (hTurn (j+1) i h' hi)
      rw [orient_beyond_end] at h₃
      exact (mul_neg_of_pos_of_neg (by linarith) hNeg).not_ge h₃

private theorem frontier_of_beyond {R : Set Point} (p v : Point) (hIn : v ∈ R)
    (hOut : ∀ t > 0, beyond p v t ∉ R) : v ∈ frontier R := by
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure hIn,Metric.mem_closure_iff.mpr ?_⟩
  intro ε hε
  have hCont : ContinuousAt (fun t : ℝ => beyond p v t) 0 := by
    unfold beyond
    fun_prop
  have hE : ∀ᶠ t in 𝓝 (0 : ℝ), beyond p v t ∈ Metric.ball v ε := by
    apply hCont (show Metric.ball v ε ∈ 𝓝 (beyond p v 0) by
      simpa [beyond] using Metric.ball_mem_nhds v hε)
  obtain ⟨t,ht,hClose⟩ := exists_positive_of_eventually_zero hE
  exact ⟨beyond p v t,hOut t ht,by simpa [Metric.mem_ball,dist_comm] using hClose⟩

variable {H : ℕ} {Q : Input (4*2^H)}

private theorem DenseFan.sharp_near_side (F : DenseFan H Q) {i : ℕ}
    (hi₀ : 0 < i) (hi : i ≤ nearLimit H) :
    0 < orient (F.near 0) (F.remote (remoteLimit H)) (F.near i) := by
  have hX := F.nearOrder 0 i hi₀ hi
  have hY := F.separated 0 (remoteLimit H) (Nat.zero_le _) le_rfl
  have hS := F.slopeSeparation 0 i (remoteLimit H) hi₀ hi le_rfl
  rw [CrossingBound.orient_eq_slope_difference hY.ne' hX.ne']
  exact mul_pos (mul_pos (sub_pos.mpr hY) (sub_pos.mpr hX)) (sub_pos.mpr hS)

private theorem DenseFan.side_near (F : DenseFan H Q) {i : ℕ} (hi : i ≤ nearLimit H) :
    0 ≤ orient (F.near 0) (F.remote (remoteLimit H)) (F.near i) := by
  by_cases h : i = 0
  · simp [h,orient]
  · exact (F.sharp_near_side (Nat.pos_of_ne_zero h) hi).le

private theorem DenseFan.sharp_remote_side (F : DenseFan H Q) {j : ℕ} (hj : j < remoteLimit H) :
    orient (F.near 0) (F.remote (remoteLimit H)) (F.remote j) < 0 := by
  rw [orient_swap_last]
  exact neg_neg_of_pos (F.remotesAngular 0 j _ (Nat.zero_le _) hj le_rfl)

private theorem DenseFan.side_remote (F : DenseFan H Q) {j : ℕ} (hj : j ≤ remoteLimit H) :
    orient (F.near 0) (F.remote (remoteLimit H)) (F.remote j) ≤ 0 := by
  rcases lt_or_eq_of_le hj with h | rfl
  · exact (F.sharp_remote_side h).le
  · unfold orient
    ring_nf
    exact le_rfl

private theorem triangle_subset_set {a b c : Point} {U : Set Point} (hU : Convex ℝ U)
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) : triangle a b c ⊆ U := by
  apply convexHull_min _ hU
  intro z hz
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl <;> assumption

private theorem DenseFan.remote_piece_side (F : DenseFan H Q) (j : Fin (remoteLimit H)) :
    triangle (F.near 0) (F.remote j.val) (F.remote (j.val+1)) ⊆
      {z | orient (F.near 0) (F.remote (remoteLimit H)) z ≤ 0} := by
  let p := F.near 0
  let q := F.remote (remoteLimit H)
  have hSwap : {z : Point | orient p q z ≤ 0} = {z | 0 ≤ orient q p z} := by
    ext z
    change orient p q z ≤ 0 ↔ 0 ≤ orient q p z
    rw [orient_swap p q,neg_nonpos]
  have hConv : Convex ℝ {z : Point | orient p q z ≤ 0} := by
    rw [hSwap]
    exact convex_orient_halfplane q p
  apply triangle_subset_set hConv
  · simp [p,q,orient]
  · exact F.side_remote j.isLt.le
  · exact F.side_remote (Nat.succ_le_of_lt j.isLt)

private theorem DenseFan.near_piece_side (F : DenseFan H Q) (i : Fin (nearLimit H)) :
    triangle (F.remote (remoteLimit H)) (F.near (i.val+1)) (F.near i.val) ⊆
      {z | 0 ≤ orient (F.near 0) (F.remote (remoteLimit H)) z} := by
  apply triangle_subset_set (convex_orient_halfplane _ _)
  · change 0 ≤ orient (F.near 0) (F.remote (remoteLimit H)) (F.remote (remoteLimit H))
    unfold orient
    ring_nf
    exact le_rfl
  · exact F.side_near (Nat.succ_le_of_lt i.isLt)
  · exact F.side_near i.isLt.le

private theorem DenseFan.near_piece_left (F : DenseFan H Q) (i : Fin (nearLimit H)) :
    triangle (F.remote (remoteLimit H)) (F.near (i.val+1)) (F.near i.val) ⊆
      {z | z.1 ≤ (F.remote (remoteLimit H)).1} := by
  apply triangle_subset_set (convex_halfSpace_le (LinearMap.fst ℝ ℝ ℝ).isLinear _)
  · exact (show (F.remote (remoteLimit H)).1 ≤ _ from le_rfl)
  · exact (F.separated _ _ (Nat.succ_le_of_lt i.isLt) le_rfl).le
  · exact (F.separated _ _ i.isLt.le le_rfl).le

private theorem DenseFan.remote_piece_right (F : DenseFan H Q) (j : Fin (remoteLimit H)) :
    triangle (F.near 0) (F.remote j.val) (F.remote (j.val+1)) ⊆ {z | (F.near 0).1 ≤ z.1} := by
  apply triangle_subset_set (convex_halfSpace_ge (LinearMap.fst ℝ ℝ ℝ).isLinear _)
  · exact (show (F.near 0).1 ≤ _ from le_rfl)
  · exact (F.separated _ _ (Nat.zero_le _) j.isLt.le).le
  · exact (F.separated _ _ (Nat.zero_le _) (Nat.succ_le_of_lt j.isLt)).le

theorem DenseFan.remote_frontier (F : DenseFan H Q) (hR : 0 < remoteLimit H) {j : ℕ}
    (hj : j ≤ remoteLimit H) : F.remote j ∈ frontier F.region := by
  apply frontier_of_beyond (F.near 0)
  · exact cross_visible_of_rows F.near F.remote hR F.tiles.1 (Nat.zero_le _) hj
      (right_mem_segment ℝ _ _)
  · intro t ht hz
    rcases hz with hz | hz
    · obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hz
      exact fan_beyond (F.near 0) F.remote hj k.isLt
        (fun a b hab hb => F.remotesAngular 0 a b (Nat.zero_le _) hab hb) ht hk
    · obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hz
      rcases lt_or_eq_of_le hj with h | he
      · have hh := F.near_piece_side k hk
        change 0 ≤ orient (F.near 0) (F.remote (remoteLimit H)) (beyond (F.near 0) (F.remote j) t) at hh
        rw [orient_beyond_start] at hh
        exact (mul_neg_of_pos_of_neg (by linarith) (F.sharp_remote_side h)).not_ge hh
      · subst j
        have hh := F.near_piece_left k hk
        change (F.remote (remoteLimit H)).1 +
          t*((F.remote (remoteLimit H)).1-(F.near 0).1) ≤ _ at hh
        have hPos := mul_pos ht (sub_pos.mpr (F.separated 0 _ (Nat.zero_le _) le_rfl))
        linarith

theorem DenseFan.near_frontier (F : DenseFan H Q) (hR : 0 < remoteLimit H) {i : ℕ}
    (hi : i ≤ nearLimit H) : F.near i ∈ frontier F.region := by
  let r := nearLimit H
  let p := F.remote (remoteLimit H)
  let reverse (k : ℕ) := F.near (r-k)
  have hAng (j k : ℕ) (hjk : j < k) (hk : k ≤ r) : 0 < orient p (reverse j) (reverse k) := by
    have hJ : r-j ≤ nearLimit H := Nat.sub_le _ _
    have hK : r-k ≤ nearLimit H := Nat.sub_le _ _
    have hOrder : r-k < r-j := by omega
    have ht := F.slopeSeparation (r-k) (r-j) (remoteLimit H) hOrder hJ le_rfl
    have hx := F.nearOrder (r-k) (r-j) hOrder hJ
    have hy := F.separated (r-k) (remoteLimit H) hK le_rfl
    rw [← orient_cycle (reverse k) p (reverse j)]
    change 0 < orient (F.near (r-k)) (F.remote (remoteLimit H)) (F.near (r-j))
    rw [CrossingBound.orient_eq_slope_difference hy.ne' hx.ne']
    exact mul_pos (mul_pos (sub_pos.mpr hy) (sub_pos.mpr hx)) (sub_pos.mpr ht)
  apply frontier_of_beyond p
  · exact cross_visible_of_rows F.near F.remote hR F.tiles.1 hi (Nat.zero_le _)
      (left_mem_segment ℝ _ _)
  · intro t ht hz
    rcases hz with hz | hz
    · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hz
      by_cases h : i = 0
      · subst i
        have hh := F.remote_piece_right j hj
        change (F.near 0).1 ≤ (F.near 0).1+t*((F.near 0).1-p.1) at hh
        have hn := mul_neg_of_pos_of_neg ht (sub_neg.mpr (F.separated 0 _ (Nat.zero_le _) le_rfl))
        linarith
      · have hi0 : 0 < i := Nat.pos_of_ne_zero h
        have hh := F.remote_piece_side j hj
        change orient (F.near 0) p (beyond p (F.near i) t) ≤ 0 at hh
        rw [orient_beyond_end] at hh
        exact (mul_pos (by linarith) (F.sharp_near_side hi0 hi)).not_ge hh
    · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hz
      have hJ : r-(j.val+1) < r := by
        have h := j.isLt
        change j.val < r at h
        omega
      have hI : r-i ≤ r := Nat.sub_le _ _
      have hi' : reverse (r-i) = F.near i := by
        change i ≤ r at hi
        dsimp [reverse]
        rw [show r-(r-i)=i by omega]
      have hj' : reverse (r-(j.val+1)) = F.near (j.val+1) := by
        have h := j.isLt
        change j.val < r at h
        dsimp [reverse]
        rw [show r-(r-(j.val+1))=j.val+1 by omega]
      have hj'' : reverse (r-(j.val+1)+1) = F.near j.val := by
        have h := j.isLt
        change j.val < r at h
        dsimp [reverse]
        rw [show r-(r-(j.val+1)+1)=j.val by omega]
      apply fan_beyond p reverse hI hJ hAng ht
      simpa only [hi',hj',hj''] using hj

theorem DenseFan.frontier_sites (F : DenseFan H Q) (hR : 0 < remoteLimit H) :
    ∀ j, Q.pt j ∈ frontier F.region := by
  intro j
  obtain ⟨u,rfl⟩ := (AnchorArc.siteName H).surjective j
  cases u with
  | inl k =>
    rw [← F.remoteVertex k]
    apply F.remote_frontier hR
    unfold remoteLimit
    have := k.isLt
    omega
  | inr u =>
    obtain ⟨i,k⟩ := u
    have hI := i.isLt
    have hVal : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by have := k.isLt; omega
    rcases hVal with h0 | h1 | h2
    · obtain rfl : k = 0 := Fin.ext h0
      rw [← F.nearStart i]
      exact F.near_frontier hR (by unfold nearLimit; omega)
    · obtain rfl : k = 1 := Fin.ext h1
      rw [← F.nearEnd i]
      exact F.near_frontier hR (by unfold nearLimit; omega)
    · obtain rfl : k = 2 := Fin.ext h2
      rw [← F.nearMiddle i]
      exact F.near_frontier hR (by unfold nearLimit; omega)

theorem DenseFan.region_exterior (F : DenseFan H Q) (hR : 0 < remoteLimit H) :
    IsPreconnected F.regionᶜ := by
  let p := F.near 0
  let q := F.remote (remoteLimit H)
  let L := ⋃ j : Fin (remoteLimit H), triangle p (F.remote j.val) (F.remote (j.val+1))
  let U := ⋃ i : Fin (nearLimit H), triangle q (F.near (i.val+1)) (F.near i.val)
  have hN : 0 < nearLimit H := by
    have hPow : 0 < (2 : ℕ)^H := Nat.pow_pos (by decide)
    unfold nearLimit
    omega
  have hP (j : Fin (remoteLimit H)) : p ∈ triangle p (F.remote j.val) (F.remote (j.val+1)) :=
    subset_convexHull ℝ _ (by simp)
  have hQ (i : Fin (nearLimit H)) : q ∈ triangle q (F.near (i.val+1)) (F.near i.val) :=
    subset_convexHull ℝ _ (by simp)
  have hL : StarConvex ℝ p L := by
    intro z hz a b ha hb hab
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hz
    exact Set.mem_iUnion.mpr ⟨j,(convex_convexHull ℝ _) (hP j) hj ha hb hab⟩
  have hU : StarConvex ℝ q U := by
    intro z hz a b ha hb hab
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
    exact Set.mem_iUnion.mpr ⟨i,(convex_convexHull ℝ _) (hQ i) hi ha hb hab⟩
  have hSep : p ≠ q := fun he => (F.separated 0 (remoteLimit H) (Nat.zero_le _) le_rfl).ne
    (congrArg Prod.fst he)
  apply two_fan_exterior_connected hSep hL hU
    (Set.mem_iUnion.mpr ⟨⟨0,hR⟩,hP ⟨0,hR⟩⟩)
    (Set.mem_iUnion.mpr ⟨⟨0,hN⟩,hQ ⟨0,hN⟩⟩)
    F.region_compact.isClosed F.region_compact.isBounded
  · intro z hz
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hz
    exact F.remote_piece_side j hj
  · intro z hz
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
    exact F.near_piece_side i hi

theorem DenseFan.lower_bound (F : DenseFan H Q) (M : AnchorArc.CrossAnchorModel H Q) (hH : 12 ≤ H)
    {N : Type*} [Fintype N] (D : PathRepresentation.LabeledDAG N (Fin (4*2^H)))
    (hRep : D.Represents (PolygonVisibility.CanonicalVisibilityWord Q F.region)) :
    3*(2^H)^2 ≤ Fintype.card (Edges Q F.region) ∧
    (Fintype.card (Edges Q F.region) : ℝ)*((4*2^H : ℕ).log2 : ℝ)/163840 ≤
      (Fintype.card {v : N // (D.label v).isSome} : ℝ) := by
  have hPow : 1 < (2 : ℕ)^H := one_lt_pow₀ (by decide) (by omega)
  have hR : 0 < remoteLimit H := by unfold remoteLimit; omega
  exact F.representation_lower_bound M hH (F.frontier_sites hR) (F.region_exterior hR) D hRep

end ConvexLean.PolygonDenseLower
