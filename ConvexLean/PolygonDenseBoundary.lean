import ConvexLean.PolygonDenseFrontier

/-! An interior spoke shared by two consecutive triangles disappears from the frontier. -/

noncomputable section
namespace ConvexLean.PolygonDenseLower

open Projection (triangle mem_triangle_iff)
open PolygonVisibility (orientation_combination closed_triangle frontier_triangle)
open scoped Topology

private theorem orient_open (a b : Point) : IsOpen {z : Point | 0 < orient a b z} := by
  have hCont : Continuous (orient a b) := by unfold orient; fun_prop
  exact isOpen_lt continuous_const hCont

theorem interior_shared_spoke {R : Set Point} {a b c d z : Point}
    (hC : 0 < orient a b c) (hD : 0 < orient b a d)
    (hTC : triangle a b c ⊆ R) (hTD : triangle b a d ⊆ R) (hz : z ∈ openSegment ℝ a b) :
    z ∈ interior R := by
  let G := ({x : Point | 0 < orient b c x} ∩ {x : Point | 0 < orient c a x}) ∩
    ({x : Point | 0 < orient a d x} ∩ {x : Point | 0 < orient d b x})
  have hOpen : IsOpen G := ((orient_open b c).inter (orient_open c a)).inter
    ((orient_open a d).inter (orient_open d b))
  have hzG : z ∈ G := by
    obtain ⟨s,t,hs,ht,hSum,rfl⟩ := hz
    have h₁ : 0 < orient b c (s • a+t • b) := by
      rw [orientation_combination b c a b hSum,← orient_cycle a b c]
      simpa [orient] using mul_pos hs hC
    have h₂ : 0 < orient c a (s • a+t • b) := by
      rw [orientation_combination c a a b hSum,orient_cycle c a b]
      have he : orient c a a = 0 := by unfold orient; ring
      rw [he,mul_zero,zero_add]
      exact mul_pos ht hC
    have h₃ : 0 < orient a d (s • a+t • b) := by
      rw [orientation_combination a d a b hSum,← orient_cycle b a d]
      simpa [orient] using mul_pos ht hD
    have h₄ : 0 < orient d b (s • a+t • b) := by
      rw [orientation_combination d b a b hSum,orient_cycle d b a]
      have he : orient d b b = 0 := by unfold orient; ring
      rw [he,mul_zero,add_zero]
      exact mul_pos hs hD
    exact ⟨⟨h₁,h₂⟩,h₃,h₄⟩
  have hSub : G ⊆ R := by
    rintro x ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    rcases le_total 0 (orient a b x) with h | h
    · exact hTC ((mem_triangle_iff hC).mpr ⟨h,h₁.le,h₂.le⟩)
    · have hh : 0 ≤ orient b a x := by rw [orient_swap]; exact neg_nonneg.mpr h
      exact hTD ((mem_triangle_iff hD).mpr ⟨hh,h₃.le,h₄.le⟩)
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hOpen.mem_nhds hzG) hSub)

def fanEdgeChain (V : ℕ → Point) (r : ℕ) : Set Point :=
  ⋃ j : Fin r, segment ℝ (V j.val) (V (j.val+1))

theorem fan_edges_separated (p : Point) (V : ℕ → Point) {r j k : ℕ} (hjk : j < k) (hk : k < r)
    (hAngular : ∀ i l, i < l → l ≤ r → 0 < orient p (V i) (V l)) {z : Point}
    (hzJ : z ∈ segment ℝ (V j) (V (j+1))) (hzK : z ∈ segment ℝ (V k) (V (k+1))) :
    j+1 = k ∧ z = V k := by
  have hK : 0 ≤ orient p (V k) z := by
    obtain ⟨a,b,ha,hb,hSum,rfl⟩ := hzK
    rw [orientation_combination p (V k) (V k) (V (k+1)) hSum]
    have hZero : orient p (V k) (V k) = 0 := by unfold orient; ring
    rw [hZero,mul_zero,zero_add]
    exact mul_nonneg hb (hAngular k (k+1) (Nat.lt_succ_self _) (Nat.succ_le_of_lt hk)).le
  have hJ : orient p (V k) (V j) < 0 := by
    rw [orient_swap_last]
    exact neg_neg_of_pos (hAngular j k hjk hk.le)
  have hNegOrEq : j+1 = k := by
    by_contra hne
    have hJ' : orient p (V k) (V (j+1)) < 0 := by
      rw [orient_swap_last]
      exact neg_neg_of_pos (hAngular (j+1) k (by omega) hk.le)
    obtain ⟨a,b,ha,hb,hSum,rfl⟩ := hzJ
    rw [orientation_combination p (V k) (V j) (V (j+1)) hSum] at hK
    have hMax := max_lt_iff.mpr ⟨hJ,hJ'⟩
    have hLe : a*orient p (V k) (V j)+b*orient p (V k) (V (j+1)) ≤
        (a+b)*max (orient p (V k) (V j)) (orient p (V k) (V (j+1))) := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
    rw [hSum,one_mul] at hLe
    exact hMax.not_ge (hK.trans hLe)
  refine ⟨hNegOrEq,?_⟩
  obtain ⟨a,b,ha,hb,hSum,rfl⟩ := hzJ
  rw [hNegOrEq,orientation_combination p (V k) (V j) (V k) hSum] at hK
  have hZero : orient p (V k) (V k) = 0 := by unfold orient; ring
  rw [hZero,mul_zero,add_zero] at hK
  have hA : a=0 := by
    by_contra a0
    exact (mul_neg_of_pos_of_neg (lt_of_le_of_ne ha (fun he => a0 he.symm)) hJ).not_ge hK
  have hB : b=1 := by linarith
  rw [hNegOrEq,hA,hB,zero_smul,one_smul,zero_add]

private def extension (p z : Point) (t : ℝ) : Point := z+t • (z-p)

private theorem orient_extension (a b p z : Point) (t : ℝ) :
    orient a b (extension p z t) = (1+t)*orient a b z - t*orient a b p := by
  simp only [orient,extension,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

private theorem frontier_of_extension {R : Set Point} {p z : Point} (hIn : z ∈ R)
    (hOut : ∀ t > 0, extension p z t ∉ R) : z ∈ frontier R := by
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure hIn,Metric.mem_closure_iff.mpr ?_⟩
  intro ε hε
  have hCont : ContinuousAt (fun t : ℝ => extension p z t) 0 := by unfold extension; fun_prop
  have hNear : Metric.ball z ε ∈ 𝓝 (extension p z 0) := by
    simpa [extension] using Metric.ball_mem_nhds z hε
  obtain ⟨t,ht,hh⟩ := exists_positive_of_eventually_zero (hCont hNear)
  exact ⟨extension p z t,hOut t ht,by simpa [Metric.mem_ball,dist_comm] using hh⟩

private theorem past_chain_edge (p : Point) (V : ℕ → Point) {r j : ℕ} (hj : j < r)
    (hTurn : ∀ i k, i < k → k ≤ r → 0 < orient p (V i) (V k))
    {z : Point} (hz : z ∈ openSegment ℝ (V j) (V (j+1))) {t : ℝ} (ht : 0 < t) :
    ∀ k < r, extension p z t ∉ triangle p (V k) (V (k+1)) := by
  have hP (k : ℕ) (hk : k < r) : 0 < orient p (V k) (V (k+1)) :=
    hTurn k (k+1) (Nat.lt_succ_self _) (Nat.succ_le_of_lt hk)
  have hAlong (k : ℕ) (hk : k ≤ j) : 0 < orient p (V k) z := by
    have h₁ : 0 ≤ orient p (V k) (V j) := by
      rcases lt_or_eq_of_le hk with h | rfl
      · exact (hTurn k j h hj.le).le
      · unfold orient
        ring_nf
        exact le_rfl
    have h₂ := hTurn k (j+1) (by omega) (Nat.succ_le_of_lt hj)
    obtain ⟨a,b,ha,hb,hSum,rfl⟩ := hz
    rw [orientation_combination p (V k) (V j) (V (j+1)) hSum]
    exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le h₁) (mul_pos hb h₂)
  have hBack (k : ℕ) (hjk : j < k) (hk : k ≤ r) : orient p (V k) z < 0 := by
    have h₁ : orient p (V k) (V j) < 0 := by rw [orient_swap_last]; exact neg_neg_of_pos (hTurn j k hjk hk)
    have h₂ : orient p (V k) (V (j+1)) ≤ 0 := by
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hjk) with h | he
      · rw [orient_swap_last]
        exact neg_nonpos.mpr (hTurn (j+1) k h hk).le
      · change j+1=k at he
        rw [he]
        unfold orient
        ring_nf
        exact le_rfl
    obtain ⟨a,b,ha,hb,hSum,rfl⟩ := hz
    rw [orientation_combination p (V k) (V j) (V (j+1)) hSum]
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ha h₁) (mul_nonpos_of_nonneg_of_nonpos hb.le h₂)
  intro k hk hzT
  obtain ⟨h₁,h₂,h₃⟩ := (mem_triangle_iff (hP k hk)).mp hzT
  rcases lt_trichotomy k j with h | he | h
  · have hNeg : orient (V (k+1)) p z < 0 := by
      rw [orient_swap]
      exact neg_neg_of_pos (hAlong (k+1) (by omega))
    rw [orient_extension] at h₃
    have hZero : orient (V (k+1)) p p = 0 := by unfold orient; ring
    rw [hZero,mul_zero,sub_zero] at h₃
    exact (mul_neg_of_pos_of_neg (by linarith) hNeg).not_ge h₃
  · subst k
    rw [orient_extension,PolygonVisibility.segment_collinear (openSegment_subset_segment ℝ _ _ hz),
      mul_zero,zero_sub,← orient_cycle p (V j) (V (j+1))] at h₂
    exact (neg_neg_of_pos (mul_pos ht (hP j hj))).not_ge h₂
  · have hNeg := hBack k h hk.le
    rw [orient_extension] at h₁
    have hZero : orient p (V k) p = 0 := by unfold orient; ring
    rw [hZero,mul_zero,sub_zero] at h₁
    exact (mul_neg_of_pos_of_neg (by linarith) hNeg).not_ge h₁

theorem fan_chain_on_frontier {R U : Set Point} (p q : Point) (V : ℕ → Point) (r : ℕ)
    (hAngular : ∀ i k, i < k → k ≤ r → 0 < orient p (V i) (V k))
    (hEnd : V r = q) (hSide : ∀ j < r, orient p q (V j) < 0)
    (hOutside : ∀ z ∈ U, 0 ≤ orient p q z)
    (hTiles : ∀ j < r, triangle p (V j) (V (j+1)) ⊆ R)
    (hCover : R ⊆ (⋃ j : Fin r, triangle p (V j.val) (V (j.val+1))) ∪ U) :
    fanEdgeChain V r ⊆ frontier R := by
  intro z hz
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hz
  have hInOpen : openSegment ℝ (V j.val) (V (j.val+1)) ⊆ frontier R := by
    intro x hx
    have hSegment : segment ℝ (V j.val) (V (j.val+1)) ⊆ triangle p (V j.val) (V (j.val+1)) :=
      segment_subset_convexHull (by simp) (by simp)
    have hIn := hTiles j.val j.isLt (hSegment (openSegment_subset_segment ℝ _ _ hx))
    apply frontier_of_extension (p := p) hIn
    intro t ht hFar
    rcases hCover hFar with hTile | hForeign
    · obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hTile
      exact past_chain_edge p V j.isLt hAngular hx ht k.val k.isLt hk
    · have hSideX : orient p q x < 0 := by
        have hSecond : orient p q (V (j.val+1)) ≤ 0 := by
          rcases lt_or_eq_of_le (Nat.succ_le_of_lt j.isLt) with h | he
          · exact (hSide _ h).le
          · change j.val+1=r at he
            rw [he,hEnd]
            unfold orient
            ring_nf
            exact le_rfl
        obtain ⟨a,b,ha,hb,hSum,rfl⟩ := hx
        rw [orientation_combination p q (V j.val) (V (j.val+1)) hSum]
        exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ha (hSide j.val j.isLt))
          (mul_nonpos_of_nonneg_of_nonpos hb.le hSecond)
      have hFar' := hOutside (extension p x t) hForeign
      have hZero : orient p q p = 0 := by simp [orient]
      rw [orient_extension,hZero,mul_zero,sub_zero] at hFar'
      exact (mul_neg_of_pos_of_neg (by linarith) hSideX).not_ge hFar'
  exact closure_minimal hInOpen isClosed_frontier (segment_subset_closure_openSegment hj)

theorem tile_frontier_coverage {R : Set Point} (p : Point) (V : ℕ → Point) (r : ℕ)
    (hTurn : ∀ j < r, 0 < orient p (V j) (V (j+1)))
    (hTiles : ∀ j < r, triangle p (V j) (V (j+1)) ⊆ R)
    {z : Point} (hz : z ∈ frontier R)
    (hTile : ∃ j < r, z ∈ triangle p (V j) (V (j+1))) :
    z ∈ fanEdgeChain V r ∪ segment ℝ p (V 0) ∪ segment ℝ p (V r) := by
  have notInt : z ∉ interior R := fun hi => ((mem_frontier_iff_notMem_interior (interior_subset hi)).mp hz) hi
  have onSpoke (k : ℕ) (hk : k ≤ r) (hSpoke : z ∈ segment ℝ p (V k)) :
      z ∈ fanEdgeChain V r ∪ segment ℝ p (V 0) ∪ segment ℝ p (V r) := by
    by_cases h0 : k = 0
    · subst k
      exact Or.inl (Or.inr hSpoke)
    · rcases lt_or_eq_of_le hk with h | he
      · by_cases hP : z = p
        · rw [hP]
          exact Or.inl (Or.inr (left_mem_segment ℝ _ _))
        by_cases hV : z = V k
        · rw [hV]
          exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨⟨k,h⟩,left_mem_segment ℝ _ _⟩))
        have hPrev : k-1+1=k := by omega
        have hPos := hTurn k h
        have hPr := hTurn (k-1) (by omega)
        have hPrT := hTiles (k-1) (by omega)
        rw [hPrev] at hPr
        rw [hPrev,Projection.triangle_rotate p (V (k-1)) (V k),Projection.triangle_rotate (V (k-1)) (V k) p] at hPrT
        have hPrO : 0 < orient (V k) p (V (k-1)) := by
          rw [orient_cycle (V k) p (V (k-1))]
          exact hPr
        exact (notInt (interior_shared_spoke hPos hPrO (hTiles k h) hPrT
          (mem_openSegment_of_ne_left_right (fun he => hP he.symm) (fun he => hV he.symm) hSpoke))).elim
      · subst k
        exact Or.inr hSpoke
  obtain ⟨j,hj,hzT⟩ := hTile
  have hFront : z ∈ frontier (triangle p (V j) (V (j+1))) :=
    (mem_frontier_iff_notMem_interior hzT).mpr fun h => notInt (interior_mono (hTiles j hj) h)
  rcases frontier_triangle (hTurn j hj) hFront with (h | h) | h
  · exact onSpoke j hj.le h
  · exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨⟨j,hj⟩,h⟩))
  · rw [segment_symm] at h
    exact onSpoke (j+1) (Nat.succ_le_of_lt hj) h

theorem glued_fans_frontier_coverage {R : Set Point} (hClosed : IsClosed R) (p q : Point)
    (V W : ℕ → Point) {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (hrEnd : V r = q) (hsEnd : W s = p)
    (hV : ∀ j < r, 0 < orient p (V j) (V (j+1))) (hW : ∀ j < s, 0 < orient q (W j) (W (j+1)))
    (hTilesV : ∀ j < r, triangle p (V j) (V (j+1)) ⊆ R)
    (hTilesW : ∀ j < s, triangle q (W j) (W (j+1)) ⊆ R)
    (hCover : R ⊆ (⋃ j : Fin r, triangle p (V j.val) (V (j.val+1))) ∪
      ⋃ j : Fin s, triangle q (W j.val) (W (j.val+1))) :
    frontier R ⊆ (fanEdgeChain V r ∪ segment ℝ p (V 0)) ∪
      (fanEdgeChain W s ∪ segment ℝ q (W 0)) := by
  let OUT := (fanEdgeChain V r ∪ segment ℝ p (V 0)) ∪ (fanEdgeChain W s ∪ segment ℝ q (W 0))
  intro z hz
  have hIn : z ∈ R := hClosed.closure_eq ▸ frontier_subset_closure hz
  have hDiag (h : z ∈ segment ℝ p q) : z ∈ OUT := by
    by_cases hp : z = p
    · rw [hp]
      exact Or.inl (Or.inr (left_mem_segment ℝ _ _))
    by_cases hq : z = q
    · rw [hq]
      exact Or.inr (Or.inr (left_mem_segment ℝ _ _))
    have hR : r-1+1=r := by omega
    have hS : s-1+1=s := by omega
    have hTP := hTilesV (r-1) (by omega)
    have hTQ := hTilesW (s-1) (by omega)
    have hSP := hV (r-1) (by omega)
    have hSQ := hW (s-1) (by omega)
    rw [hR,hrEnd] at hTP hSP
    rw [hS,hsEnd] at hTQ hSQ
    rw [Projection.triangle_rotate p (V (r-1)) q,Projection.triangle_rotate (V (r-1)) q p] at hTP
    rw [Projection.triangle_rotate q (W (s-1)) p,Projection.triangle_rotate (W (s-1)) p q] at hTQ
    have hSP' : 0 < orient q p (V (r-1)) := by rw [orient_cycle q p]; exact hSP
    have hSQ' : 0 < orient p q (W (s-1)) := by rw [orient_cycle p q]; exact hSQ
    have hint := interior_shared_spoke hSQ' hSP' hTQ hTP
      (mem_openSegment_of_ne_left_right (fun he => hp he.symm) (fun he => hq he.symm) h)
    exact (((mem_frontier_iff_notMem_interior hIn).mp hz) hint).elim
  rcases hCover hIn with hp | hq
  · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hp
    rcases tile_frontier_coverage p V r hV hTilesV hz ⟨j.val,j.isLt,hj⟩ with h | h
    · exact Or.inl h
    · rw [hrEnd] at h
      exact hDiag h
  · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hq
    rcases tile_frontier_coverage q W s hW hTilesW hz ⟨j.val,j.isLt,hj⟩ with h | h
    · exact Or.inr h
    · rw [hsEnd,segment_symm] at h
      exact hDiag h

private theorem triangle_in_side {a b u v w : Point} (hu : 0 ≤ orient a b u)
    (hv : 0 ≤ orient a b v) (hw : 0 ≤ orient a b w) :
    triangle u v w ⊆ {z | 0 ≤ orient a b z} := by
  apply convexHull_min _ (convex_orient_halfplane _ _)
  intro z hz
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl <;> assumption

private theorem segment_frontier_of_supported {R : Set Point} {a b c : Point}
    (hPos : 0 < orient a b c) (hSeg : segment ℝ a b ⊆ R) (hSide : R ⊆ {z | 0 ≤ orient a b z}) :
    segment ℝ a b ⊆ frontier R := by
  intro z hz
  apply (mem_frontier_iff_notMem_interior (hSeg hz)).mpr
  intro h
  exact (Projection.interior_side_pos hPos (interior_mono hSide h)).ne'
    (PolygonVisibility.segment_collinear hz)

theorem glued_outline_on_frontier {R : Set Point} (p q : Point) (V W : ℕ → Point) {r s : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hrEnd : V r = q) (hsEnd : W s = p)
    (hV : ∀ i j, i < j → j ≤ r → 0 < orient p (V i) (V j))
    (hW : ∀ i j, i < j → j ≤ s → 0 < orient q (W i) (W j))
    (hBelow : ∀ j < r, orient p q (V j) < 0)
    (hAbove : ∀ j < s, 0 < orient p q (W j))
    (hJoinP : R ⊆ {z | 0 ≤ orient p (V 0) z})
    (hJoinQ : R ⊆ {z | 0 ≤ orient q (W 0) z})
    (hTilesV : ∀ j < r, triangle p (V j) (V (j+1)) ⊆ R)
    (hTilesW : ∀ j < s, triangle q (W j) (W (j+1)) ⊆ R)
    (hCover : R ⊆ (⋃ j : Fin r, triangle p (V j.val) (V (j.val+1))) ∪
      ⋃ j : Fin s, triangle q (W j.val) (W (j.val+1))) :
    (fanEdgeChain V r ∪ segment ℝ p (V 0)) ∪
      (fanEdgeChain W s ∪ segment ℝ q (W 0)) ⊆ frontier R := by
  have hQ0 : orient p q q = 0 := by unfold orient; ring
  have hP0 : orient q p p = 0 := by unfold orient; ring
  have hV' (j : ℕ) (hj : j ≤ r) : 0 ≤ orient q p (V j) := by
    rcases lt_or_eq_of_le hj with hj | he
    · rw [orient_swap]
      exact neg_nonneg.mpr (hBelow j hj).le
    · rw [he,hrEnd]
      simp [orient]
  have hW' (j : ℕ) (hj : j ≤ s) : 0 ≤ orient p q (W j) := by
    rcases lt_or_eq_of_le hj with hj | he
    · exact (hAbove j hj).le
    · rw [he,hsEnd]
      simp [orient]
  have hBelowW (j : ℕ) (hj : j < s) : orient q p (W j) < 0 := by
    rw [orient_swap]
    exact neg_neg_of_pos (hAbove j hj)
  have hWside : ∀ z ∈ (⋃ j : Fin s, triangle q (W j.val) (W (j.val+1))), 0 ≤ orient p q z := by
    intro z hz
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hz
    exact triangle_in_side hQ0.ge (hW' j.val j.isLt.le) (hW' (j.val+1) (Nat.succ_le_of_lt j.isLt)) hj
  have hVside : ∀ z ∈ (⋃ j : Fin r, triangle p (V j.val) (V (j.val+1))), 0 ≤ orient q p z := by
    intro z hz
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hz
    exact triangle_in_side hP0.ge (hV' j.val j.isLt.le) (hV' (j.val+1) (Nat.succ_le_of_lt j.isLt)) hj
  have hPV : segment ℝ p (V 0) ⊆ triangle p (V 0) (V 1) := segment_subset_convexHull (by simp) (by simp)
  have hQW : segment ℝ q (W 0) ⊆ triangle q (W 0) (W 1) := segment_subset_convexHull (by simp) (by simp)
  refine Set.union_subset (Set.union_subset ?_ ?_) (Set.union_subset ?_ ?_)
  · exact fan_chain_on_frontier p q V r hV hrEnd hBelow hWside hTilesV hCover
  · exact segment_frontier_of_supported (hV 0 1 (by decide) (by omega)) (hPV.trans (hTilesV 0 hr)) hJoinP
  · exact fan_chain_on_frontier q p W s hW hsEnd hBelowW hVside hTilesW
      (fun z hz => show z ∈ _ from (hCover hz).elim Or.inr Or.inl)
  · exact segment_frontier_of_supported (hW 0 1 (by decide) (by omega)) (hQW.trans (hTilesW 0 hs)) hJoinQ

variable {H : ℕ} {Q : Input (4*2^H)}

def DenseFan.outline (F : DenseFan H Q) : Set Point :=
  (fanEdgeChain F.remote (remoteLimit H) ∪ segment ℝ (F.near 0) (F.remote 0)) ∪
    (fanEdgeChain (fun i => F.near (nearLimit H-i)) (nearLimit H) ∪
      segment ℝ (F.remote (remoteLimit H)) (F.near (nearLimit H)))

theorem DenseFan.frontier_outline (F : DenseFan H Q) (hR : 0 < remoteLimit H) :
    frontier F.region ⊆ F.outline := by
  let r := remoteLimit H
  let s := nearLimit H
  let W (j : ℕ) := F.near (s-j)
  have hs : 0 < s := by
    have hp : 0 < (2 : ℕ)^H := Nat.pow_pos (by decide)
    dsimp [s,nearLimit]
    omega
  have wLast : W s = F.near 0 := by simp [W]
  have hTurn (j : ℕ) (hj : j < s) : 0 < orient (F.remote r) (W j) (W (j+1)) := by
    have hLe : s-j ≤ s := Nat.sub_le _ _
    have hLt : s-(j+1) < s-j := by omega
    have hs' := F.slopeSeparation (s-(j+1)) (s-j) r hLt hLe le_rfl
    have hX := F.nearOrder (s-(j+1)) (s-j) hLt hLe
    have hY := F.separated (s-(j+1)) r (by omega) le_rfl
    rw [← orient_cycle (W (j+1)) (F.remote r) (W j)]
    change 0 < orient (F.near (s-(j+1))) (F.remote r) (F.near (s-j))
    rw [CrossingBound.orient_eq_slope_difference hY.ne' hX.ne']
    exact mul_pos (mul_pos (sub_pos.mpr hY) (sub_pos.mpr hX)) (sub_pos.mpr hs')
  have hTiles (j : ℕ) (hj : j < s) : triangle (F.remote r) (W j) (W (j+1)) ⊆ F.region := by
    have hj' : s-(j+1) < s := by omega
    have he : s-(j+1)+1=s-j := by omega
    have ht := F.tiles.2 (s-(j+1)) hj' r le_rfl
    rw [he] at ht
    exact ht
  have hCov : F.region ⊆ (⋃ j : Fin r, triangle (F.near 0) (F.remote j.val) (F.remote (j.val+1))) ∪
      ⋃ j : Fin s, triangle (F.remote r) (W j.val) (W (j.val+1)) := by
    intro z hz
    rcases hz with hz | hz
    · exact Or.inl hz
    · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hz
      have hJs := j.isLt
      change j.val < s at hJs
      let k : Fin s := ⟨s-(j.val+1),by omega⟩
      have hk₁ : s-k.val=j.val+1 := by dsimp [k]; omega
      have hk₂ : s-(k.val+1)=j.val := by dsimp [k]; omega
      refine Or.inr (Set.mem_iUnion.mpr ⟨k,?_⟩)
      change z ∈ triangle (F.remote r) (F.near (s-k.val)) (F.near (s-(k.val+1)))
      rwa [hk₁,hk₂]
  exact glued_fans_frontier_coverage F.region_compact.isClosed (F.near 0) (F.remote r) F.remote W hR hs
    rfl wLast (fun j hj => F.remotesAngular 0 j (j+1) (Nat.zero_le _) (Nat.lt_succ_self _) (Nat.succ_le_of_lt hj))
    hTurn (F.tiles.1 0 (Nat.zero_le _)) hTiles hCov

private theorem DenseFan.nears_cross_turn (F : DenseFan H Q) {i j k : ℕ} (hi : i < j)
    (hj : j ≤ nearLimit H) (hk : k ≤ remoteLimit H) : 0 < orient (F.near i) (F.remote k) (F.near j) := by
  have hX := F.nearOrder i j hi hj
  have hY := F.separated i k (hi.le.trans hj) hk
  have hS := F.slopeSeparation i j k hi hj hk
  rw [CrossingBound.orient_eq_slope_difference hY.ne' hX.ne']
  exact mul_pos (mul_pos (sub_pos.mpr hY) (sub_pos.mpr hX)) (sub_pos.mpr hS)

private theorem DenseFan.region_support (F : DenseFan H Q) (p q : Point)
    (hN : ∀ i ≤ nearLimit H, 0 ≤ orient p q (F.near i))
    (hR : ∀ j ≤ remoteLimit H, 0 ≤ orient p q (F.remote j)) : F.region ⊆ {z | 0 ≤ orient p q z} := by
  intro z hz
  rcases hz with h | h
  · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
    exact triangle_in_side (hN 0 (Nat.zero_le _)) (hR j j.isLt.le)
      (hR (j.val+1) (Nat.succ_le_of_lt j.isLt)) hj
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    exact triangle_in_side (hR (remoteLimit H) le_rfl) (hN (i.val+1) (Nat.succ_le_of_lt i.isLt))
      (hN i i.isLt.le) hi

theorem DenseFan.outline_frontier (F : DenseFan H Q) (hR : 0 < remoteLimit H) :
    F.outline ⊆ frontier F.region := by
  let r := remoteLimit H
  let s := nearLimit H
  let p := F.near 0
  let q := F.remote r
  let W (j : ℕ) := F.near (s-j)
  have hs : 0 < s := by
    have hp : 0 < (2 : ℕ)^H := Nat.pow_pos (by decide)
    dsimp [s,nearLimit]
    omega
  have wLast : W s = p := by simp [W,p]
  have hTurn (i j : ℕ) (hij : i < j) (hj : j ≤ s) : 0 < orient q (W i) (W j) := by
    have hLt : s-j < s-i := by omega
    rw [← orient_cycle (W j) q (W i)]
    exact F.nears_cross_turn hLt (Nat.sub_le _ _) le_rfl
  have hBelow (j : ℕ) (hj : j < r) : orient p q (F.remote j) < 0 := by
    rw [orient_swap_last]
    exact neg_neg_of_pos (F.remotesAngular 0 j r (Nat.zero_le _) hj le_rfl)
  have hAbove (j : ℕ) (hj : j < s) : 0 < orient p q (W j) :=
    F.nears_cross_turn (by omega : 0 < s-j) (Nat.sub_le _ _) le_rfl
  have hJoinP : F.region ⊆ {z | 0 ≤ orient p (F.remote 0) z} := by
    apply F.region_support
    · intro i hi
      by_cases h : i=0
      · simp [h,p,orient]
      · exact (F.nears_cross_turn (Nat.pos_of_ne_zero h) hi (Nat.zero_le _)).le
    · intro j hj
      by_cases h : j=0
      · rw [h]
        unfold orient
        ring_nf
        exact le_rfl
      · exact (F.remotesAngular 0 0 j (Nat.zero_le _) (Nat.pos_of_ne_zero h) hj).le
  have hJoinQ : F.region ⊆ {z | 0 ≤ orient q (W 0) z} := by
    apply F.region_support
    · intro i hi
      rcases lt_or_eq_of_le hi with h | he
      · change 0 ≤ orient q (F.near s) (F.near i)
        rw [← orient_cycle (F.near i) q (F.near s)]
        exact (F.nears_cross_turn h le_rfl le_rfl).le
      · rw [he]
        change 0 ≤ orient q (F.near (s-0)) (F.near s)
        rw [Nat.sub_zero]
        unfold orient
        ring_nf
        exact le_rfl
    · intro j hj
      rcases lt_or_eq_of_le hj with h | he
      · rw [orient_cycle q (W 0) (F.remote j)]
        exact (F.remotesAngular s j r le_rfl h le_rfl).le
      · change j=r at he
        rw [he]
        simp [q,orient]
  have hTiles (j : ℕ) (hj : j < s) : triangle q (W j) (W (j+1)) ⊆ F.region := by
    have hj' : s-(j+1) < s := by omega
    have he : s-(j+1)+1=s-j := by omega
    have ht := F.tiles.2 (s-(j+1)) hj' r le_rfl
    rw [he] at ht
    exact ht
  have hCov : F.region ⊆ (⋃ j : Fin r, triangle p (F.remote j.val) (F.remote (j.val+1))) ∪
      ⋃ j : Fin s, triangle q (W j.val) (W (j.val+1)) := by
    intro z hz
    rcases hz with hz | hz
    · exact Or.inl hz
    · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hz
      have hJs := j.isLt
      change j.val < s at hJs
      let k : Fin s := ⟨s-(j.val+1),by omega⟩
      have hk₁ : s-k.val=j.val+1 := by dsimp [k]; omega
      have hk₂ : s-(k.val+1)=j.val := by dsimp [k]; omega
      refine Or.inr (Set.mem_iUnion.mpr ⟨k,?_⟩)
      change z ∈ triangle q (F.near (s-k.val)) (F.near (s-(k.val+1)))
      rwa [hk₁,hk₂]
  exact glued_outline_on_frontier p q F.remote W hR hs rfl wLast
    (fun i j hij hj => F.remotesAngular 0 i j (Nat.zero_le _) hij hj) hTurn hBelow hAbove
    hJoinP hJoinQ (F.tiles.1 0 (Nat.zero_le _)) hTiles hCov

theorem DenseFan.frontier_eq_outline (F : DenseFan H Q) (hR : 0 < remoteLimit H) :
    frontier F.region = F.outline := Set.Subset.antisymm (F.frontier_outline hR) (F.outline_frontier hR)

theorem DenseFan.remote_chain_simple (F : DenseFan H Q) {j k : ℕ} (hjk : j < k) (hk : k < remoteLimit H)
    {z : Point} (hzJ : z ∈ segment ℝ (F.remote j) (F.remote (j+1)))
    (hzK : z ∈ segment ℝ (F.remote k) (F.remote (k+1))) : j+1=k ∧ z=F.remote k :=
  fan_edges_separated (F.near 0) F.remote hjk hk
    (fun a b hab hb => F.remotesAngular 0 a b (Nat.zero_le _) hab hb) hzJ hzK

theorem DenseFan.near_chain_simple (F : DenseFan H Q) {j k : ℕ} (hjk : j < k) (hk : k < nearLimit H)
    {z : Point} (hzJ : z ∈ segment ℝ (F.near j) (F.near (j+1)))
    (hzK : z ∈ segment ℝ (F.near k) (F.near (k+1))) : j+1=k ∧ z=F.near k := by
  have hJ : j+1 ≤ nearLimit H := by omega
  have hOrdJ := F.nearOrder j (j+1) (Nat.lt_succ_self _) hJ
  have hOrdK := F.nearOrder k (k+1) (Nat.lt_succ_self _) (Nat.succ_le_of_lt hk)
  have hZJ : z.1 ≤ (F.near (j+1)).1 := (convex_halfSpace_le (LinearMap.fst ℝ ℝ ℝ).isLinear _).segment_subset
    hOrdJ.le (show (F.near (j+1)).1 ≤ _ from le_rfl) hzJ
  have hZK : (F.near k).1 ≤ z.1 := (convex_halfSpace_ge (LinearMap.fst ℝ ℝ ℝ).isLinear _).segment_subset
    (show (F.near k).1 ≤ _ from le_rfl) hOrdK.le hzK
  have hEq : j+1=k := by
    by_contra he
    exact (F.nearOrder (j+1) k (by omega) hk.le).not_ge (hZK.trans hZJ)
  have hZ : z.1 = (F.near k).1 := le_antisymm (hEq ▸ hZJ) hZK
  refine ⟨hEq,?_⟩
  obtain ⟨a,b,ha,hb,hSum,rfl⟩ := hzJ
  rw [← hEq] at hZ
  change a*(F.near j).1+b*(F.near (j+1)).1=(F.near (j+1)).1 at hZ
  have ha0 : a=0 := by
    by_contra hne
    have hPos := mul_pos (lt_of_le_of_ne ha (fun he => hne he.symm)) (sub_pos.mpr hOrdJ)
    have hZero : a*((F.near (j+1)).1-(F.near j).1)=0 := by
      linear_combination (F.near (j+1)).1*hSum - hZ
    exact hPos.ne' hZero
  have hb1 : b=1 := by linarith
  rw [ha0,hb1,zero_smul,one_smul,zero_add,hEq]

theorem DenseFan.chains_disjoint (F : DenseFan H Q) {i j : ℕ} (hi : i < nearLimit H)
    (hj : j < remoteLimit H) :
    Disjoint (segment ℝ (F.near i) (F.near (i+1))) (segment ℝ (F.remote j) (F.remote (j+1))) := by
  apply Set.disjoint_left.mpr
  intro z hzN hzR
  have hi' := Nat.succ_le_of_lt hi
  have hNZ : z.1 ≤ (F.near (i+1)).1 := (convex_halfSpace_le (LinearMap.fst ℝ ℝ ℝ).isLinear _).segment_subset
    (F.nearOrder i (i+1) (Nat.lt_succ_self _) hi').le (show (F.near (i+1)).1 ≤ _ from le_rfl) hzN
  have hZR : (F.near (i+1)).1 < z.1 := (convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear _).segment_subset
    (F.separated (i+1) j hi' hj.le) (F.separated (i+1) (j+1) hi' (Nat.succ_le_of_lt hj)) hzR
  exact hZR.not_ge hNZ

end ConvexLean.PolygonDenseLower
