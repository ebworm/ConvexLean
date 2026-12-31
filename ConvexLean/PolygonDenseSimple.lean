import ConvexLean.PolygonDenseBoundary
import ConvexLean.PolygonDensePlacement

/-! The connecting sides meet the two ordered chains only at their incident vertices. -/

noncomputable section
namespace ConvexLean.PolygonDenseLower

open PathRepresentation PolygonVisibility

variable {H : ℕ} {Q : Input (4*2^H)}

def DenseFan.lowerJoin (F : DenseFan H Q) : Set Point := segment ℝ (F.near 0) (F.remote 0)

def DenseFan.upperJoin (F : DenseFan H Q) : Set Point :=
  segment ℝ (F.remote (remoteLimit H)) (F.near (nearLimit H))

private theorem DenseFan.cross_turn (F : DenseFan H Q) {i j k : ℕ} (hi : i < j)
    (hj : j ≤ nearLimit H) (hk : k ≤ remoteLimit H) : 0 < orient (F.near i) (F.remote k) (F.near j) := by
  have hX := F.nearOrder i j hi hj
  have hY := F.separated i k (hi.le.trans hj) hk
  have hS := F.slopeSeparation i j k hi hj hk
  rw [CrossingBound.orient_eq_slope_difference hY.ne' hX.ne']
  exact mul_pos (mul_pos (sub_pos.mpr hY) (sub_pos.mpr hX)) (sub_pos.mpr hS)

private theorem lower_near (F : DenseFan H Q) {i : ℕ} (hi : i ≤ nearLimit H) :
    0 ≤ orient (F.near 0) (F.remote 0) (F.near i) := by
  rcases Nat.eq_zero_or_pos i with rfl | h
  · simp [orient]
  · exact (F.cross_turn h hi (Nat.zero_le _)).le

private theorem lower_remote (F : DenseFan H Q) {j : ℕ} (hj : j ≤ remoteLimit H) :
    0 ≤ orient (F.near 0) (F.remote 0) (F.remote j) := by
  rcases Nat.eq_zero_or_pos j with rfl | h
  · unfold orient
    ring_nf
    exact le_rfl
  · exact (F.remotesAngular 0 0 j (Nat.zero_le _) h hj).le

private theorem upper_near_strict (F : DenseFan H Q) {i : ℕ} (hi : i < nearLimit H) :
    0 < orient (F.remote (remoteLimit H)) (F.near (nearLimit H)) (F.near i) := by
  rw [← orient_cycle (F.near i)]
  exact F.cross_turn hi le_rfl le_rfl

private theorem upper_remote_strict (F : DenseFan H Q) {j : ℕ} (hj : j < remoteLimit H) :
    0 < orient (F.remote (remoteLimit H)) (F.near (nearLimit H)) (F.remote j) := by
  rw [orient_cycle]
  exact F.remotesAngular (nearLimit H) j (remoteLimit H) le_rfl hj le_rfl

private theorem upper_near (F : DenseFan H Q) {i : ℕ} (hi : i ≤ nearLimit H) :
    0 ≤ orient (F.remote (remoteLimit H)) (F.near (nearLimit H)) (F.near i) := by
  rcases lt_or_eq_of_le hi with h | rfl
  · exact (upper_near_strict F h).le
  · unfold orient
    ring_nf
    exact le_rfl

private theorem upper_remote (F : DenseFan H Q) {j : ℕ} (hj : j ≤ remoteLimit H) :
    0 ≤ orient (F.remote (remoteLimit H)) (F.near (nearLimit H)) (F.remote j) := by
  rcases lt_or_eq_of_le hj with h | rfl
  · exact (upper_remote_strict F h).le
  · simp [orient]

private theorem open_segment_on_left {a b u v z : Point} (hu : 0 ≤ orient a b u)
    (hv : 0 ≤ orient a b v) (h : 0 < orient a b u ∨ 0 < orient a b v) (hz : z ∈ openSegment ℝ u v) :
    0 < orient a b z := by
  obtain ⟨s,t,hs,ht,hSum,rfl⟩ := hz
  rw [orientation_combination a b u v hSum]
  rcases h with h | h
  · exact add_pos_of_pos_of_nonneg (mul_pos hs h) (mul_nonneg ht.le hv)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hs.le hu) (mul_pos ht h)

theorem DenseFan.joining_sides_disjoint (F : DenseFan H Q) (hR : 0 < remoteLimit H) :
    Disjoint F.lowerJoin F.upperJoin := by
  have hN : 0 < nearLimit H := by
    have hPow : 0 < (2 : ℕ)^H := Nat.pow_pos (by decide)
    unfold nearLimit
    omega
  apply Set.disjoint_left.mpr
  intro x hLower hUpper
  have hZero := segment_collinear hLower
  have hQ := F.remotesAngular 0 0 (remoteLimit H) (Nat.zero_le _) hR le_rfl
  have hA := F.cross_turn hN le_rfl (Nat.zero_le (remoteLimit H))
  obtain ⟨s,t,hs,ht,hSum,rfl⟩ := hUpper
  rw [orientation_combination _ _ _ _ hSum] at hZero
  rcases eq_or_lt_of_le hs with h | h
  · have hT : t=1 := by linarith
    exact hA.ne' (by simpa [← h,hT] using hZero)
  · exact (add_pos_of_pos_of_nonneg (mul_pos h hQ) (mul_nonneg ht hA.le)).ne' hZero

theorem DenseFan.joins_avoid_open_near_side (F : DenseFan H Q) {i : ℕ} (hi : i < nearLimit H)
    {z : Point} (hz : z ∈ openSegment ℝ (F.near i) (F.near (i+1))) :
    z ∉ F.lowerJoin ∪ F.upperJoin := by
  rintro (h | h)
  · exact (open_segment_on_left (lower_near F hi.le) (lower_near F (Nat.succ_le_of_lt hi))
      (Or.inr (F.cross_turn (Nat.succ_pos i) (Nat.succ_le_of_lt hi) (Nat.zero_le _))) hz).ne'
      (segment_collinear h)
  · exact (open_segment_on_left (upper_near F hi.le) (upper_near F (Nat.succ_le_of_lt hi))
      (Or.inl (upper_near_strict F hi)) hz).ne' (segment_collinear h)

theorem DenseFan.joins_avoid_open_remote_side (F : DenseFan H Q) {j : ℕ} (hj : j < remoteLimit H)
    {z : Point} (hz : z ∈ openSegment ℝ (F.remote j) (F.remote (j+1))) :
    z ∉ F.lowerJoin ∪ F.upperJoin := by
  rintro (h | h)
  · exact (open_segment_on_left (lower_remote F hj.le) (lower_remote F (Nat.succ_le_of_lt hj))
      (Or.inr (F.remotesAngular 0 0 (j+1) (Nat.zero_le _) (Nat.succ_pos j) (Nat.succ_le_of_lt hj))) hz).ne'
      (segment_collinear h)
  · exact (open_segment_on_left (upper_remote F hj.le) (upper_remote F (Nat.succ_le_of_lt hj))
      (Or.inl (upper_remote_strict F hj)) hz).ne' (segment_collinear h)

abbrev DenseSide (H : ℕ) := (Fin (remoteLimit H) ⊕ Fin (nearLimit H)) ⊕ Bool

def DenseFan.sidePoints (F : DenseFan H Q) : DenseSide H → Point × Point
  | .inl (.inl j) => (F.remote j.val,F.remote (j.val+1))
  | .inl (.inr i) => (F.near (i.val+1),F.near i.val)
  | .inr false => (F.near 0,F.remote 0)
  | .inr true => (F.remote (remoteLimit H),F.near (nearLimit H))

private theorem existing_near (F : DenseFan H Q) (i : ℕ) (hi : i ≤ nearLimit H) :
    ∃ v, Q.pt v = F.near i := by
  have hN : 0 < (2 : ℕ)^H := Nat.pow_pos (by decide)
  have hi' : i < 2^H*3 := by unfold nearLimit at hi; omega
  let pair : Near H := finProdFinEquiv.symm ⟨i,hi'⟩
  have hCode : (nearKey pair).val = i := congrArg Fin.val (finProdFinEquiv.apply_symm_apply ⟨i,hi'⟩)
  have hNum : 3*pair.1.val+pair.2.val=i := by
    change pair.2.val+3*pair.1.val=i at hCode
    omega
  have hRole := pair.2.isLt
  have hCases : pair.2.val=0 ∨ pair.2.val=1 ∨ pair.2.val=2 := by omega
  rcases hCases with h | h | h
  · rw [h,Nat.add_zero] at hNum
    exact ⟨_,(F.nearStart pair.1).symm.trans (congrArg F.near hNum)⟩
  · rw [h] at hNum
    exact ⟨_,(F.nearMiddle pair.1).symm.trans (congrArg F.near hNum)⟩
  · rw [h] at hNum
    exact ⟨_,(F.nearEnd pair.1).symm.trans (congrArg F.near hNum)⟩

private theorem existing_remote (F : DenseFan H Q) (j : ℕ) (hj : j ≤ remoteLimit H) :
    ∃ v, Q.pt v = F.remote j := by
  have hN : 0 < (2 : ℕ)^H := Nat.pow_pos (by decide)
  have hJ : j < 2^H := by unfold remoteLimit at hj; omega
  exact ⟨_,(F.remoteVertex ⟨j,hJ⟩).symm⟩

private theorem DenseFan.namedSide (F : DenseFan H Q) (s : DenseSide H) :
    ∃ e : Fin (4*2^H) × Fin (4*2^H),
      (Q.pt e.1,Q.pt e.2) = F.sidePoints s := by
  have hPair (a b : Point) (ha : ∃ v,Q.pt v = a) (hb : ∃ v,Q.pt v = b) :
      ∃ e : Fin (4*2^H) × Fin (4*2^H), (Q.pt e.1,Q.pt e.2) = (a,b) := by
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hb
    exact ⟨(i,j),Prod.ext hi hj⟩
  rcases s with (j | i) | b
  · exact hPair _ _ (existing_remote F j.val j.isLt.le) (existing_remote F (j.val+1) (Nat.succ_le_of_lt j.isLt))
  · exact hPair _ _ (existing_near F (i.val+1) (Nat.succ_le_of_lt i.isLt)) (existing_near F i.val i.isLt.le)
  · cases b
    · exact hPair _ _ (existing_near F 0 (Nat.zero_le _)) (existing_remote F 0 (Nat.zero_le _))
    · exact hPair _ _ (existing_remote F (remoteLimit H) le_rfl) (existing_near F (nearLimit H) le_rfl)

theorem DenseFan.outline_sidePoints (F : DenseFan H Q) : F.outline =
    ⋃ s : DenseSide H, segment ℝ (F.sidePoints s).1 (F.sidePoints s).2 := by
  ext z
  constructor
  · rintro ((h | h) | (h | h))
    · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
      exact Set.mem_iUnion.mpr ⟨.inl (.inl j),hj⟩
    · exact Set.mem_iUnion.mpr ⟨.inr false,h⟩
    · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
      let a := nearLimit H
      have hJ : j.val < a := j.isLt
      let i : Fin a := ⟨a-(j.val+1),by omega⟩
      refine Set.mem_iUnion.mpr ⟨.inl (.inr i),?_⟩
      change z ∈ segment ℝ (F.near (i.val+1)) (F.near i.val)
      have he : i.val+1=a-j.val := by dsimp [i]; omega
      rw [he]
      exact hj
    · exact Set.mem_iUnion.mpr ⟨.inr true,by simpa [DenseFan.sidePoints,Nat.sub_zero] using h⟩
  · intro h
    obtain ⟨s,hs⟩ := Set.mem_iUnion.mp h
    rcases s with (j | i) | b
    · exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨j,hs⟩))
    · let a := nearLimit H
      have hI : i.val < a := i.isLt
      let j : Fin a := ⟨a-(i.val+1),by omega⟩
      refine Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨j,?_⟩))
      change z ∈ segment ℝ (F.near (a-j.val)) (F.near (a-(j.val+1)))
      have he : a-j.val=i.val+1 := by dsimp [j]; omega
      have he' : a-(j.val+1)=i.val := by dsimp [j]; omega
      rwa [he,he']
    · cases b
      · exact Or.inl (Or.inr hs)
      · exact Or.inr (Or.inr (by simpa [DenseFan.sidePoints,Nat.sub_zero] using hs))

theorem DenseFan.sidePoints_unique (F : DenseFan H Q) (hR : 0 < remoteLimit H)
    {s t : DenseSide H} {z : Point} (hNo : ∀ v, z ≠ Q.pt v)
    (hzS : z ∈ segment ℝ (F.sidePoints s).1 (F.sidePoints s).2)
    (hzT : z ∈ segment ℝ (F.sidePoints t).1 (F.sidePoints t).2) : s=t := by
  have hN (i : ℕ) (hi : i ≤ nearLimit H) : F.near i ≠ z := by
    obtain ⟨v,hv⟩ := existing_near F i hi
    rw [← hv]
    exact (hNo v).symm
  have hY (j : ℕ) (hj : j ≤ remoteLimit H) : F.remote j ≠ z := by
    obtain ⟨v,hv⟩ := existing_remote F j hj
    rw [← hv]
    exact (hNo v).symm
  have join_mem (b : Bool) (h : z ∈ segment ℝ (F.sidePoints (.inr b)).1 (F.sidePoints (.inr b)).2) :
      z ∈ F.lowerJoin ∪ F.upperJoin := by
    cases b
    · exact Or.inl h
    · exact Or.inr h
  have noNear (i : Fin (nearLimit H)) (h : z ∈ segment ℝ (F.near (i.val+1)) (F.near i.val)) :
      z ∉ F.lowerJoin ∪ F.upperJoin := by
    apply F.joins_avoid_open_near_side i.isLt
    rw [segment_symm] at h
    exact mem_openSegment_of_ne_left_right (hN i.val i.isLt.le) (hN (i.val+1) (Nat.succ_le_of_lt i.isLt)) h
  have noRemote (j : Fin (remoteLimit H)) (h : z ∈ segment ℝ (F.remote j.val) (F.remote (j.val+1))) :
      z ∉ F.lowerJoin ∪ F.upperJoin :=
    F.joins_avoid_open_remote_side j.isLt (mem_openSegment_of_ne_left_right
      (hY j.val j.isLt.le) (hY (j.val+1) (Nat.succ_le_of_lt j.isLt)) h)
  rcases s with (j | i) | b <;> rcases t with (k | l) | c
  · rcases lt_trichotomy j k with h | rfl | h
    · exact (hY k.val k.isLt.le (F.remote_chain_simple h k.isLt hzS hzT).2.symm).elim
    · rfl
    · exact (hY j.val j.isLt.le (F.remote_chain_simple h j.isLt hzT hzS).2.symm).elim
  · have hT : z ∈ segment ℝ (F.near l.val) (F.near (l.val+1)) := by rw [segment_symm]; exact hzT
    exact (Set.disjoint_left.mp (F.chains_disjoint l.isLt j.isLt) hT hzS).elim
  · exact (noRemote j hzS (join_mem c hzT)).elim
  · have hS : z ∈ segment ℝ (F.near i.val) (F.near (i.val+1)) := by rw [segment_symm]; exact hzS
    exact (Set.disjoint_left.mp (F.chains_disjoint i.isLt k.isLt) hS hzT).elim
  · have hS : z ∈ segment ℝ (F.near i.val) (F.near (i.val+1)) := by rw [segment_symm]; exact hzS
    have hT : z ∈ segment ℝ (F.near l.val) (F.near (l.val+1)) := by rw [segment_symm]; exact hzT
    rcases lt_trichotomy i l with h | rfl | h
    · exact (hN l.val l.isLt.le (F.near_chain_simple h l.isLt hS hT).2.symm).elim
    · rfl
    · exact (hN i.val i.isLt.le (F.near_chain_simple h i.isLt hT hS).2.symm).elim
  · exact (noNear i hzS (join_mem c hzT)).elim
  · exact (noRemote k hzT (join_mem b hzS)).elim
  · exact (noNear l hzT (join_mem b hzS)).elim
  · cases b <;> cases c
    · rfl
    · exact (Set.disjoint_left.mp (F.joining_sides_disjoint hR) hzS hzT).elim
    · exact (Set.disjoint_left.mp (F.joining_sides_disjoint hR) hzT hzS).elim
    · rfl

private def DenseFan.sideNames (F : DenseFan H Q) (s : DenseSide H) : Fin (4*2^H) × Fin (4*2^H) :=
  Classical.choose (F.namedSide s)

private theorem DenseFan.sideNames_spec (F : DenseFan H Q) (s : DenseSide H) :
    (Q.pt (F.sideNames s).1,Q.pt (F.sideNames s).2) = F.sidePoints s := Classical.choose_spec (F.namedSide s)

def DenseFan.polygonSides (F : DenseFan H Q) (hR : 0 < remoteLimit H) : PolygonSides Q F.region := by
  let edges := Finset.univ.image F.sideNames
  have hEdgeSeg (s : DenseSide H) :
      segment ℝ (Q.pt (F.sideNames s).1) (Q.pt (F.sideNames s).2) =
        segment ℝ (F.sidePoints s).1 (F.sidePoints s).2 := by
    rw [← F.sideNames_spec s]
  refine ⟨edges,F.region_compact.isClosed,F.frontier_sites hR,?_,?_,?_,?_⟩
  · intro e he
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp he
    intro h
    have hPts : (F.sidePoints s).1 = (F.sidePoints s).2 := by rw [← F.sideNames_spec s,h]
    rcases s with (j | i) | b
    · have h := F.remotesAngular 0 j.val (j.val+1) (Nat.zero_le _) (Nat.lt_succ_self _) (Nat.succ_le_of_lt j.isLt)
      change F.remote j.val = F.remote (j.val+1) at hPts
      rw [← hPts] at h
      unfold orient at h
      nlinarith
    · exact (F.nearOrder i.val (i.val+1) (Nat.lt_succ_self _) (Nat.succ_le_of_lt i.isLt)).ne
        (congrArg Prod.fst hPts.symm)
    · cases b
      · exact (F.separated 0 0 (Nat.zero_le _) (Nat.zero_le _)).ne (congrArg Prod.fst hPts)
      · exact (F.separated (nearLimit H) (remoteLimit H) le_rfl le_rfl).ne (congrArg Prod.fst hPts.symm)
  · intro e he
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp he
    rw [hEdgeSeg,F.frontier_eq_outline hR,F.outline_sidePoints]
    intro q hq
    exact Set.mem_iUnion.mpr ⟨s, hq⟩
  · intro z hz
    have hz' := hz
    rw [F.frontier_eq_outline hR,F.outline_sidePoints] at hz'
    obtain ⟨s,hs⟩ := Set.mem_iUnion.mp hz'
    refine ⟨F.sideNames s,Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩,?_⟩
    rwa [hEdgeSeg]
  · intro e he f hf z hZ hzE hzF
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hf
    rw [hEdgeSeg] at hzE hzF
    exact congrArg F.sideNames (F.sidePoints_unique hR hZ hzE hzF)

theorem exists_dense_polygon_lower_bound (H : ℕ) (hH : 12 ≤ H) :
    ∃ (P : Input (4*2^H)) (F : DenseFan H P), Projection.GeneralPosition P ∧
      Function.Injective (fun i => (P.pt i).1) ∧ frontier F.region = F.outline ∧
      Nonempty (PolygonSides P F.region) ∧
      IsCompact F.region ∧ IsPreconnected F.regionᶜ ∧
      3*(2^H)^2 ≤ Fintype.card (Edges P F.region) ∧
      ∀ (N : Type) [Fintype N] (D : LabeledDAG N (Fin (4*2^H))),
        D.Represents (CanonicalVisibilityWord P F.region) →
        (Fintype.card (Edges P F.region) : ℝ)*((4*2^H : ℕ).log2 : ℝ)/163840 ≤
          (Fintype.card {v : N // (D.label v).isSome} : ℝ) := by
  obtain ⟨P,M,⟨F⟩⟩ := exists_dense_fan H
  have h0 : 0 < H := by omega
  have hPow : 1 < (2 : ℕ)^H := one_lt_pow₀ (by decide) h0.ne'
  have hR : 0 < remoteLimit H := by unfold remoteLimit; omega
  refine ⟨P,F,M.generalPosition,M.distinctX,F.frontier_eq_outline hR,⟨F.polygonSides hR⟩,
    F.region_compact,F.region_exterior hR,
    edges_lower (F.cross_edges h0),?_⟩
  intro N _ D hD
  exact (F.lower_bound M hH D hD).2

end ConvexLean.PolygonDenseLower
