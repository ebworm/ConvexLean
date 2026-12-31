import ConvexLean.PolygonDenseChords

/-! The separated base fan contains every edge of the selected witnesses. -/

noncomputable section

namespace ConvexLean.PolygonDenseLower

open AnchorArc DyadicWitnesses PathRepresentation PolygonVisibility
open Projection (triangle)

variable {H : ℕ} {Q : Input (4*2^H)}

def nearLimit (H : ℕ) : ℕ := 3*2^H-1
def remoteLimit (H : ℕ) : ℕ := 2^H-1

structure DenseFan (H : ℕ) (Q : Input (4*2^H)) where
  near : ℕ → Point
  remote : ℕ → Point
  nearStart : ∀ i : TerrainVertex H, near (3*i.val) = Q.pt (siteName H (.inr (i,0)))
  nearMiddle : ∀ i : TerrainVertex H, near (3*i.val+1) = Q.pt (siteName H (.inr (i,2)))
  nearEnd : ∀ i : TerrainVertex H, near (3*i.val+2) = Q.pt (siteName H (.inr (i,1)))
  remoteVertex : ∀ j : TerrainVertex H, remote j.val = Q.pt (siteName H (.inl j))
  nearOrder : ∀ i j, i < j → j ≤ nearLimit H → (near i).1 < (near j).1
  separated : ∀ i j, i ≤ nearLimit H → j ≤ remoteLimit H → (near i).1 < (remote j).1
  slopeSeparation : ∀ i j k, i < j → j ≤ nearLimit H → k ≤ remoteLimit H →
    slope (near i) (remote k) < slope (near i) (near j)
  remotesAngular : ∀ i j k, i ≤ nearLimit H → j < k → k ≤ remoteLimit H →
    0 < orient (near i) (remote j) (remote k)

def DenseFan.region (F : DenseFan H Q) : Set Point :=
  (⋃ j : Fin (remoteLimit H), triangle (F.near 0) (F.remote j.val) (F.remote (j.val+1))) ∪
    ⋃ i : Fin (nearLimit H), triangle (F.remote (remoteLimit H)) (F.near (i.val+1)) (F.near i.val)

theorem DenseFan.region_compact (F : DenseFan H Q) : IsCompact F.region := by
  have hT (a b c : Point) : IsCompact (triangle a b c) :=
    (show ({a,b,c} : Set Point).Finite by simp).isCompact_convexHull ℝ
  exact (isCompact_iUnion (fun _ => hT ..)).union (isCompact_iUnion (fun _ => hT ..))

theorem DenseFan.tiles (F : DenseFan H Q) :
    (∀ i ≤ nearLimit H, ∀ j < remoteLimit H, triangle (F.near i) (F.remote j) (F.remote (j+1)) ⊆ F.region) ∧
    ∀ i < nearLimit H, ∀ j ≤ remoteLimit H, triangle (F.remote j) (F.near (i+1)) (F.near i) ⊆ F.region := by
  apply all_rows_of_first F.near F.remote
  · intro i hi j hj
    have hI := Nat.succ_le_of_lt hi
    have hJ := Nat.succ_le_of_lt hj
    exact separated_cell_turns (F.nearOrder i (i+1) (Nat.lt_succ_self _) hI)
      (F.separated (i+1) j hI hj.le) (F.separated (i+1) (j+1) hI hJ)
      (F.slopeSeparation i (i+1) j (Nat.lt_succ_self _) hI hj.le)
      (F.slopeSeparation i (i+1) (j+1) (Nat.lt_succ_self _) hI hJ)
      (F.remotesAngular i j (j+1) hi.le (Nat.lt_succ_self _) hJ)
      (F.remotesAngular (i+1) j (j+1) hI (Nat.lt_succ_self _) hJ)
  · intro j hj z hz
    exact Or.inl (Set.mem_iUnion.mpr ⟨⟨j,hj⟩,hz⟩)
  · intro i hi z hz
    exact Or.inr (Set.mem_iUnion.mpr ⟨⟨i,hi⟩,hz⟩)

attribute [local irreducible] DenseFan.region siteName

private theorem hRemote (j : TerrainVertex H) : j.val ≤ remoteLimit H := by
  unfold remoteLimit
  have := j.isLt
  omega

private theorem hNear (i : TerrainVertex H) : 3*i.val+2 ≤ nearLimit H := by
  unfold nearLimit
  have := i.isLt
  omega

private theorem remoteLimit_pos (h : 0 < H) : 0 < remoteLimit H := by
  have hPow : 1 < (2 : ℕ)^H := one_lt_pow₀ (by decide) h.ne'
  unfold remoteLimit
  omega

theorem DenseFan.cross_edges (F : DenseFan H Q) (hH : 0 < H)
    (i : TerrainVertex H) (k : Fin 3) (j : TerrainVertex H) :
    (Q.pt (siteName H (.inr (i,k)))).1 < (Q.pt (siteName H (.inl j))).1 ∧
      Sees F.region (Q.pt (siteName H (.inr (i,k)))) (Q.pt (siteName H (.inl j))) := by
  have h (l : ℕ) (hl : l ≤ nearLimit H) :
      (F.near l).1 < (F.remote j.val).1 ∧ Sees F.region (F.near l) (F.remote j.val) :=
    ⟨F.separated l j.val hl (hRemote j),
      cross_visible_of_rows F.near F.remote (remoteLimit_pos hH) F.tiles.1 hl (hRemote j)⟩
  rw [← F.remoteVertex]
  have hVal : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by have := k.isLt; omega
  rcases hVal with h0 | h1 | h2
  · obtain rfl : k = 0 := Fin.ext h0
    rw [← F.nearStart]
    exact h (3*i.val) (by have := hNear i; omega)
  · obtain rfl : k = 1 := Fin.ext h1
    rw [← F.nearEnd]
    exact h (3*i.val+2) (hNear i)
  · obtain rfl : k = 2 := Fin.ext h2
    rw [← F.nearMiddle]
    exact h (3*i.val+1) (by have := hNear i; omega)

private theorem triangle_of_word {a b c : Fin (4*2^H)} {word : List (Fin (4*2^H))}
    (ha : a ∈ word) (hb : b ∈ word) (hc : c ∈ word) :
    triangle (Q.pt a) (Q.pt b) (Q.pt c) ⊆ convexHull ℝ (pts Q word.toFinset) := by
  apply convexHull_mono
  intro z hz
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨a,List.mem_toFinset.mpr ha,rfl⟩
  · exact ⟨b,List.mem_toFinset.mpr hb,rfl⟩
  · exact ⟨c,List.mem_toFinset.mpr hc,rfl⟩

theorem DenseFan.remote_witness_chord (F : DenseFan H Q) (M : CrossAnchorModel H Q)
    (i : TerrainVertex H) (w : Witness H) {u v : TerrainVertex H} (huv : u < v)
    (hu : siteName H (.inl u) ∈ witnessWord i w) (hv : siteName H (.inl v) ∈ witnessWord i w) :
    Sees F.region (Q.pt (siteName H (.inl u))) (Q.pt (siteName H (.inl v))) := by
  let a := 3*i.val
  have ha : a ≤ nearLimit H := by have := hNear i; dsimp [a]; omega
  have huN : u.val < v.val := huv
  have hvR := hRemote v
  have hA : F.near a = Q.pt (siteName H (.inr (i,0))) := F.nearStart i
  have hHull : triangle (F.near a) (F.remote u.val) (F.remote v.val) ⊆
      convexHull ℝ (pts Q (witnessWord i w).toFinset) := by
    rw [hA,F.remoteVertex u,F.remoteVertex v]
    apply triangle_of_word _ hu hv
    exact List.mem_map.mpr ⟨0,List.mem_finRange _,rfl⟩
  have hEmpty := (witnessWord_empty M i w).2.2
  have hR : ∀ j, u.val ≤ j → j ≤ v.val → (F.near a).1 < (F.remote j).1 :=
    fun j _ hj => F.separated a j ha (hj.trans hvR)
  have hAngle : ∀ j k, u.val ≤ j → j < k → k ≤ v.val → 0 < orient (F.near a) (F.remote j) (F.remote k) :=
    fun j k _ hj hk => F.remotesAngular a j k ha hj (hk.trans hvR)
  rw [← F.remoteVertex u,← F.remoteVertex v]
  apply remote_chord_of_fan (F.near a) F.remote u.val v.val huN hR
  · intro j k hJ hj hk
    exact (Projection.orient_anchor_pos_iff (hR j hJ (hj.le.trans hk))
      (hR k (hJ.trans hj.le) hk)).mp (hAngle j k hJ hj hk)
  · exact fun j _ hj => F.tiles.1 a ha j (hj.trans_le hvR)
  · apply empty_fan_chord_clear (hAngle u.val v.val le_rfl huN le_rfl)
    · exact fun j hj h' => hAngle u.val j le_rfl hj h'.le
    · exact fun j hj h' => hAngle j v.val hj.le h' le_rfl
    · intro j _ hj hz
      let k : TerrainVertex H := ⟨j,hj.trans v.isLt⟩
      apply hEmpty (siteName H (.inl k))
      rw [← F.remoteVertex k]
      exact interior_mono hHull hz

private theorem left_from_slopes {a b c : Point} (hb : a.1 < b.1) (hc : a.1 < c.1)
    (hs : slope a b < slope a c) : 0 < orient a b c := by
  rw [CrossingBound.orient_eq_slope_difference hb.ne' hc.ne']
  exact mul_pos (mul_pos (sub_pos.mpr hb) (sub_pos.mpr hc)) (sub_pos.mpr hs)

set_option maxHeartbeats 1600000 in
theorem DenseFan.near_witness_edges (F : DenseFan H Q) (M : CrossAnchorModel H Q)
    (i : TerrainVertex H) (w : Witness H) :
    let s := Q.pt (siteName H (.inr (i,0)))
    let t := Q.pt (siteName H (.inr (i,1)))
    let d := Q.pt (siteName H (.inr (i,2)))
    Sees F.region s d ∧ Sees F.region d t ∧ Sees F.region s t := by
  let a := 3*i.val
  let s := F.near a
  let t := F.near (a+2)
  let d := F.near (a+1)
  let y := F.remote 0
  have hA : a+2 ≤ nearLimit H := hNear i
  have hD : a+1 ≤ nearLimit H := by omega
  have hS : a ≤ nearLimit H := by omega
  have hY : 0 ≤ remoteLimit H := Nat.zero_le _
  have hSD : triangle y d s ⊆ F.region := F.tiles.2 a (by omega) 0 hY
  have hDT : triangle y t d ⊆ F.region := F.tiles.2 (a+1) (by omega) 0 hY
  have hxS : s.1 < y.1 := F.separated a 0 hS hY
  have hxD : d.1 < y.1 := F.separated (a+1) 0 hD hY
  have h₁ : 0 < orient s y t := left_from_slopes hxS (F.nearOrder a (a+2) (by omega) hA)
    (F.slopeSeparation a (a+2) 0 (by omega) hA hY)
  have h₂ : 0 < orient s y d := left_from_slopes hxS (F.nearOrder a (a+1) (by omega) hD)
    (F.slopeSeparation a (a+1) 0 (by omega) hD hY)
  have h₃ : 0 < orient s t d := by
    change 0 < orient (F.near a) (F.near (a+2)) (F.near (a+1))
    rw [F.nearStart i,F.nearEnd i,F.nearMiddle i]
    exact M.turns i w (show (0 : Fin 6) < 4 by decide) (show (4 : Fin 6) < 5 by decide)
  have h₄ : 0 < orient y t d := by
    rw [← orient_cycle d y t]
    exact left_from_slopes hxD (F.nearOrder (a+1) (a+2) (by omega) hA)
      (F.slopeSeparation (a+1) (a+2) 0 (by omega) hA hY)
  rw [← F.nearStart i,← F.nearEnd i,← F.nearMiddle i]
  change Sees F.region s d ∧ Sees F.region d t ∧ Sees F.region s t
  exact ⟨(segment_subset_convexHull (show s ∈ ({y,d,s} : Set Point) by simp)
    (show d ∈ ({y,d,s} : Set Point) by simp)).trans hSD,
    (segment_subset_convexHull (show d ∈ ({y,t,d} : Set Point) by simp)
      (show t ∈ ({y,t,d} : Set Point) by simp)).trans hDT,
    near_skip_visible h₁ h₂ h₃ h₄ hSD hDT⟩

set_option maxHeartbeats 1600000 in
theorem DenseFan.witness_clique (F : DenseFan H Q) (M : CrossAnchorModel H Q) (hH : 0 < H)
    (hFront : ∀ j, Q.pt j ∈ frontier F.region) (i : TerrainVertex H) (w : Witness H) :
    VisibleClique F.region Q (witnessWord i w).toFinset := by
  let s := siteName H (.inr (i,0))
  let t := siteName H (.inr (i,1))
  let d := siteName H (.inr (i,2))
  let p := siteName H (.inl w.left)
  let b := siteName H (.inl w.middle)
  let q := siteName H (.inl w.right)
  have hWord : witnessWord i w = [s,p,b,q,t,d] := rfl
  have hSymm {u v : Fin (4*2^H)} (h : Sees F.region (Q.pt u) (Q.pt v)) : Sees F.region (Q.pt v) (Q.pt u) := by
    rw [Sees,segment_symm]
    exact h
  have hSelf (u : Fin (4*2^H)) : Sees F.region (Q.pt u) (Q.pt u) := by
    rw [Sees,segment_same]
    exact Set.singleton_subset_iff.mpr (F.region_compact.isClosed.closure_eq ▸ frontier_subset_closure (hFront u))
  have hCross (j : Fin 3) (v : TerrainVertex H) := (F.cross_edges hH i j v).2
  obtain ⟨hSD,hDT,hST⟩ := F.near_witness_edges M i w
  have hP : p ∈ witnessWord i w := by rw [hWord]; simp
  have hB : b ∈ witnessWord i w := by rw [hWord]; simp
  have hQ : q ∈ witnessWord i w := by rw [hWord]; simp
  have hPB := F.remote_witness_chord M i w w.left_middle hP hB
  have hPQ := F.remote_witness_chord M i w (w.left_middle.trans w.middle_right) hP hQ
  have hBQ := F.remote_witness_chord M i w w.middle_right hB hQ
  intro u hu v hv
  rw [hWord,List.mem_toFinset] at hu hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu hv
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | apply hSelf
    | assumption
    | exact hCross _ _
    | apply hSymm; first | assumption | exact hCross _ _

theorem DenseFan.representation_lower_bound (F : DenseFan H Q) (M : CrossAnchorModel H Q) (hH : 12 ≤ H)
    (hFront : ∀ j, Q.pt j ∈ frontier F.region) (hExt : IsPreconnected F.regionᶜ)
    {N : Type*} [Fintype N] (D : LabeledDAG N (Fin (4*2^H)))
    (hRep : D.Represents (CanonicalVisibilityWord Q F.region)) :
    3*(2^H)^2 ≤ Fintype.card (Edges Q F.region) ∧
    (Fintype.card (Edges Q F.region) : ℝ)*((4*2^H : ℕ).log2 : ℝ)/163840 ≤
      (Fintype.card {v : N // (D.label v).isSome} : ℝ) := by
  have h0 : 0 < H := by omega
  refine ⟨edges_lower (F.cross_edges h0),?_⟩
  apply canonical_visibility_edge_log_lower_bound M hH hFront F.region_compact hExt _ D hRep
  intro i w
  exact ((compact_clique_iff_empty_convex_contained M.generalPosition hFront F.region_compact hExt).mp
    (F.witness_clique M h0 hFront i w)).2

end ConvexLean.PolygonDenseLower
