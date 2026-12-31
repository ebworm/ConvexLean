import ConvexLean.VisibleOffsetGroupCosts

/-! Local coordinate orders for the eight traces of a cut. -/
namespace ConvexLean.CutSchedule.CutMarkGeometry

open OrderedGraph OccupiedCells VisibleGroupCosts

def F (A : Arrays) (x : ℕ) : ℕ := (A.f x).getD A.side
def R (A : Arrays) (x : ℕ) : ℕ := (A.r x).getD x
def G' (A : Arrays) (y : ℕ) : ℕ := (A.g y).getD A.side
def L (A : Arrays) (y : ℕ) : ℕ := (A.l y).getD y

def right (A : Arrays) : Finset ℕ := rightActive A (fun _ => 0)

theorem side_le (A : Arrays) : A.side ≤ 2 ^ VisibleSweep.height A :=
  (by omega : A.side ≤ 6*A.side).trans (OfflineTimeTree.padHeight_fits A.side)

theorem left_order {G : OrderedGraph ℕ} {base : ℕ} {A : Arrays} (hX : G.Capped)
    (hM : Offset.Models G base A) (hR : ∀ x r, x < A.side → A.r x = some r → r < A.side)
    {h j x z : ℕ} (hx : x ∈ group A (leftActive A) (leftReach A) h j)
    (hz : z ∈ group A (leftActive A) (leftReach A) h j) (hLt : x < z) :
    F A x ≤ F A z ∧ R A z ≤ R A x := by
  have hPX := leftPair_valid (group_active hx)
  have hPZ := leftPair_valid (group_active hz)
  have hRx : R A x < A.side := by
    cases e : A.r x with
    | none => simpa [R,e,leftPair] using hPX.2.1
    | some k => simpa [R,e] using hR x k hPX.2.1 e
  have hRz : R A z < A.side := by
    cases e : A.r z with
    | none => simpa [R,e,leftPair] using hPZ.2.1
    | some k => simpa [R,e] using hR z k hPZ.2.1 e
  have hShare : x / blockWidth (VisibleSweep.height A) h = z / blockWidth (VisibleSweep.height A) h :=
    ((Finset.mem_filter.mp hx).2).trans ((Finset.mem_filter.mp hz).2).symm
  have hClass : spanClass (VisibleSweep.height A) (leftReach A x) = h :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
  have hReach : leftReach A x ≤ 2 ^ VisibleSweep.height A := by
    have hSide := side_le A
    change max 1 (R A x-x) ≤ _
    omega
  have hSmall := blockWidth_spanClass_le (H := VisibleSweep.height A) (by simp [leftReach]) hReach
  rw [hClass] at hSmall
  have hzR : z < R A x := same_dyadic_block_lt_reach hLt (Nat.pow_pos (by decide)) hShare hSmall
  have hSome (u : ℕ) (hu : u < R A u) : A.r u = some (R A u) := by
    cases e : A.r u with
    | none => simp [R,e] at hu
    | some k => simp [R,e]
  let cut := Offset.cut base A.side
  have hFX : G.firstAcross cut (base+x) = ((base+A.side+F A x : ℕ) : WithTop ℕ) :=
    (hM.first hPX.2.1 hPX.1).mp hPX.2.2
  have hFZ : G.firstAcross cut (base+z) = ((base+A.side+F A z : ℕ) : WithTop ℕ) :=
    (hM.first hPZ.2.1 hPZ.1).mp hPZ.2.2
  have hInt : G.lastInsideLeft cut (base+x) = ((base+R A x : ℕ) : WithBot ℕ) :=
    (hM.internalLeft hRx hPX.2.1).mp (hSome x (hLt.trans hzR))
  obtain ⟨hF,hR'⟩ := G.left_group_order hX (Nat.add_lt_add_left hLt base)
    (Nat.add_lt_add_left hzR base) hInt hFZ
  rw [hFX,hFZ] at hF
  refine ⟨Nat.le_of_add_le_add_left (WithTop.coe_le_coe.mp hF),?_⟩
  by_cases he : z < R A z
  · have hInt' : G.lastInsideLeft cut (base+z) = ((base+R A z : ℕ) : WithBot ℕ) :=
      (hM.internalLeft hRz hPZ.2.1).mp (hSome z he)
    rw [hInt,hInt'] at hR'
    exact Nat.le_of_add_le_add_left (WithBot.coe_le_coe.mp hR')
  · omega

theorem right_order {G : OrderedGraph ℕ} {A : Arrays} {base : ℕ} (hX : G.Capped)
    (hM : Offset.Models G base A) {h j x z : ℕ}
    (hx : x ∈ group A (right A) (rightReach A) h j)
    (hz : z ∈ group A (right A) (rightReach A) h j) (hLt : x < z) :
    G' A x ≤ G' A z ∧ L A z ≤ L A x := by
  have hPX := rightPair_valid (group_active hx)
  have hPZ := rightPair_valid (group_active hz)
  have hShare : x / blockWidth (VisibleSweep.height A) h = z / blockWidth (VisibleSweep.height A) h :=
    ((Finset.mem_filter.mp hx).2).trans ((Finset.mem_filter.mp hz).2).symm
  have hClass : spanClass (VisibleSweep.height A) (rightReach A z) = h :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
  have hReach : rightReach A z ≤ 2 ^ VisibleSweep.height A := by
    have hZ : z < A.side := hPZ.1
    have hSide := side_le A
    change max 1 (z-L A z) ≤ _
    omega
  have hSmall := blockWidth_spanClass_le (H := VisibleSweep.height A) (by simp [rightReach]) hReach
  rw [hClass] at hSmall
  have hlx : L A z < x := same_dyadic_block_gt_reach hLt (Nat.pow_pos (by decide)) hShare hSmall
  have hSome (u : ℕ) (hu : L A u < u) : A.l u = some (L A u) := by
    cases e : A.l u with
    | none => simp [L,e] at hu
    | some k => simp [L,e]
  let cut := Offset.cut base A.side
  have hGX : G.lastAcross cut (base+A.side+x) = ((base+G' A x : ℕ) : WithBot ℕ) :=
    (hM.last hPX.2.2.2 hPX.1).mp hPX.2.1
  have hGZ : G.lastAcross cut (base+A.side+z) = ((base+G' A z : ℕ) : WithBot ℕ) :=
    (hM.last hPZ.2.2.2 hPZ.1).mp hPZ.2.1
  have hInt : G.firstInsideRight cut (base+A.side+z) = ((base+A.side+L A z : ℕ) : WithTop ℕ) :=
    (hM.internalRight (hlx.trans hPX.1) hPZ.1).mp (hSome z (hlx.trans hLt))
  obtain ⟨hG,hL⟩ := G.right_group_order_original hX (Nat.add_lt_add_left hLt _)
    (Nat.add_lt_add_left hlx _) hInt hGX
  rw [hGX,hGZ] at hG
  refine ⟨Nat.le_of_add_le_add_left (WithBot.coe_le_coe.mp hG),?_⟩
  by_cases he : L A x < x
  · have hInt' : G.firstInsideRight cut (base+A.side+x) = ((base+A.side+L A x : ℕ) : WithTop ℕ) :=
      (hM.internalRight (he.trans hPX.1) hPX.1).mp (hSome x he)
    rw [hInt,hInt'] at hL
    exact Nat.le_of_add_le_add_left (WithTop.coe_le_coe.mp hL)
  · omega

def c2Sources (A : Arrays) : Finset ℕ :=
  (Finset.range A.side).filter fun y => (A.a y).getD A.side < A.side

def s2Sources (A : Arrays) : Finset ℕ :=
  (Finset.range A.side).filter fun x => (A.b x).getD A.side < A.side

theorem c2_order {G : OrderedGraph ℕ} {A : Arrays} {base : ℕ}
    (hM : Offset.Models G base A) {y z : ℕ} (hy : y ∈ c2Sources A) (hz : z ∈ c2Sources A)
    (hle : y ≤ z) : (A.a z).getD A.side ≤ (A.a y).getD A.side := by
  obtain ⟨hy',hYA⟩ := Finset.mem_filter.mp hy
  obtain ⟨hz',hZA⟩ := Finset.mem_filter.mp hz
  have hAV (u : ℕ) (hu : (A.a u).getD A.side < A.side) :
      A.a u = some ((A.a u).getD A.side) := by
    cases he : A.a u with
    | none => simp [he] at hu
    | some x => simp
  have hA := (hM.firstLeft hYA (Finset.mem_range.mp hy')).mp (hAV y hYA)
  have hB := (hM.firstLeft hZA (Finset.mem_range.mp hz')).mp (hAV z hZA)
  have h := G.qualifyingLeft_min_antitone (cut := Offset.cut base A.side) (Nat.add_le_add_left hle (base+A.side))
  rw [hA,hB] at h
  exact Nat.le_of_add_le_add_left (WithTop.coe_le_coe.mp h)

theorem s2_order {G : OrderedGraph ℕ} {A : Arrays} {base : ℕ}
    (hM : Offset.Models G base A) {x z : ℕ} (hx : x ∈ s2Sources A) (hz : z ∈ s2Sources A)
    (hle : x ≤ z) : (A.b z).getD A.side ≤ (A.b x).getD A.side := by
  obtain ⟨hx',hXB⟩ := Finset.mem_filter.mp hx
  obtain ⟨hz',hZB⟩ := Finset.mem_filter.mp hz
  have hBV (u : ℕ) (hu : (A.b u).getD A.side < A.side) :
      A.b u = some ((A.b u).getD A.side) := by
    cases he : A.b u with
    | none => simp [he] at hu
    | some y => simp
  have hA := (hM.lastRight (Finset.mem_range.mp hx') hXB).mp (hBV x hXB)
  have hB := (hM.lastRight (Finset.mem_range.mp hz') hZB).mp (hBV z hZB)
  have h := G.qualifyingRight_max_antitone (cut := Offset.cut base A.side) (Nat.add_le_add_left hle base)
  rw [hA,hB] at h
  exact Nat.le_of_add_le_add_left (WithBot.coe_le_coe.mp h)

end ConvexLean.CutSchedule.CutMarkGeometry
