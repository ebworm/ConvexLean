import ConvexLean.RayDyadicCut

/-! The reflected cut supplies the opposite first crossing records. -/

namespace ConvexLean.RaySearch

variable {V : Type*} [LinearOrder V]

theorem Terrain.reverse_graph (T : Terrain V) : T.reverse.visibilityGraph = T.visibilityGraph.reverse := by
  unfold Terrain.visibilityGraph OrderedGraph.reverse
  congr 1
  funext u v
  exact propext (Terrain.reverse_visible_iff T (a := OrderDual.ofDual v) (b := OrderDual.ofDual u))

theorem reverse_firstAcross_iff (G : OrderedGraph V) (cut : OrderedGraph.Cut V) {p v : V} :
    G.reverse.firstAcross cut.reverse (OrderDual.toDual p) = ((OrderDual.toDual v : Vᵒᵈ) : WithTop Vᵒᵈ) ↔
      G.lastAcross cut p = (v : WithBot V) := by
  classical
  constructor
  · intro h
    obtain ⟨hv, he⟩ := G.reverse.firstAcross_mem h
    refine le_antisymm ?_ (G.le_lastAcross hv he)
    apply Finset.max_le
    intro w hw
    obtain ⟨hwL, hwE⟩ := G.mem_leftNeighbors.mp hw
    have hwle := G.reverse.firstAcross_le (cut := cut.reverse) (x := OrderDual.toDual p)
      (y := OrderDual.toDual w) hwL hwE
    rw [h] at hwle
    have hd : (OrderDual.toDual v : Vᵒᵈ) ≤ (OrderDual.toDual w : Vᵒᵈ) := WithTop.coe_le_coe.mp hwle
    exact WithBot.coe_le_coe.mpr hd
  · intro h
    obtain ⟨hv, he⟩ := G.lastAcross_mem h
    refine le_antisymm (G.reverse.firstAcross_le hv he) ?_
    apply Finset.le_min
    intro w hw
    obtain ⟨hwR, hwE⟩ := G.reverse.mem_rightNeighbors.mp hw
    have hwle := G.le_lastAcross (cut := cut) hwR hwE
    change ((OrderDual.ofDual w : V) : WithBot V) ≤ G.lastAcross cut p at hwle
    rw [h] at hwle
    have hd : (OrderDual.ofDual w : V) ≤ v := WithBot.coe_le_coe.mp hwle
    exact WithTop.coe_le_coe.mpr (show (OrderDual.toDual v : Vᵒᵈ) ≤ w from hd)

end ConvexLean.RaySearch

namespace ConvexLean.DyadicCuts

open RaySearch RayLayout OrderDual
open scoped BigOperators

def atMirror (n edge j : ℕ) : Option (Fin n)ᵒᵈ :=
  if j < edge then (atSlot n (edge - 1 - j)).map toDual else none

theorem atMirror_some {n edge j : ℕ} {v : (Fin n)ᵒᵈ} :
    atMirror n edge j = some v ↔ j < edge ∧ j + (ofDual v).val + 1 = edge := by
  by_cases hj : j < edge
  · simp only [atMirror, hj, if_true, true_and]
    have hMap : (atSlot n (edge - 1 - j)).map toDual = some v ↔
        atSlot n (edge - 1 - j) = some (ofDual v) := by
      cases atSlot n (edge - 1 - j) with
      | none => simp
      | some u =>
        simp only [Option.map_some, Option.some.injEq]
        exact ⟨congrArg ofDual, congrArg toDual⟩
    rw [hMap, atSlot_some]
    omega
  · simp [atMirror, hj]

theorem atMirror_ordered {n edge i j : ℕ} {u v : (Fin n)ᵒᵈ} (h : i < j)
    (hu : atMirror n edge i = some u) (hv : atMirror n edge j = some v) : u < v := by
  have hU := (atMirror_some.mp hu).2
  have hV := (atMirror_some.mp hv).2
  change (ofDual v).val < (ofDual u).val
  omega

theorem block_end {H : ℕ} (i : CutIndex H) : base i + side i + side i ≤ 2 ^ H := by
  have hi : i.1.val + 1 ≤ H := i.1.isLt
  have hPow : (2 : ℕ) ^ H = 2 ^ (H - (i.1.val + 1)) * (2 * side i) := by
    rw [side, ← Nat.pow_succ', ← Nat.pow_add, Nat.sub_add_cancel hi]
  rw [hPow]
  calc
    base i + side i + side i = (i.2.val + 1) * (2 * side i) := by unfold base; ring
    _ ≤ _ := Nat.mul_le_mul_right _ i.2.isLt

def mirrorBase {H : ℕ} (i : CutIndex H) : ℕ := 2 ^ H - (base i + side i + side i)

theorem mirror_left_slots {n H : ℕ} (i : CutIndex H) :
    (slotRange (atMirror n (2 ^ H)) (mirrorBase i) (side i)).toFinset = (cut (n := n) i).reverse.left := by
  ext p
  rw [List.mem_toFinset, slotRange_mem]
  change (∃ j, mirrorBase i ≤ j ∧ j < mirrorBase i + side i ∧ atMirror n (2 ^ H) j = some p) ↔
    ofDual p ∈ (cut i).right
  simp only [atMirror_some, right_bounds, mirrorBase]
  have hEnd := block_end i
  constructor
  · rintro ⟨j, hJ, hEndJ, _, hEq⟩
    omega
  · rintro ⟨hLow, hHigh⟩
    exact ⟨2 ^ H - 1 - (ofDual p).val, by omega, by omega, by omega, by omega⟩

theorem mirror_right_slots {n H : ℕ} (i : CutIndex H) :
    (slotRange (atMirror n (2 ^ H)) (mirrorBase i + side i) (side i)).toFinset = (cut (n := n) i).reverse.right := by
  ext p
  rw [List.mem_toFinset, slotRange_mem]
  change (∃ j, mirrorBase i + side i ≤ j ∧ j < mirrorBase i + side i + side i ∧ atMirror n (2 ^ H) j = some p) ↔
    ofDual p ∈ (cut i).left
  simp only [atMirror_some, left_bounds, mirrorBase]
  have hEnd := block_end i
  constructor
  · rintro ⟨j, hJ, hEndJ, _, hEq⟩
    omega
  · rintro ⟨hLow, hHigh⟩
    exact ⟨2 ^ H - 1 - (ofDual p).val, by omega, by omega, by omega, by omega⟩

theorem mirror_right_layout {n H : ℕ} (i : CutIndex H) :
    (padded (atMirror n (2 ^ H)) (mirrorBase i + side i) i.1.val).vertices = (cut (n := n) i).reverse.right := by
  rw [← mirror_right_slots i]
  ext p
  simp [mem_padded_vertices, slotRange_mem, side]

theorem reverseRayCut {n H : ℕ} (i : CutIndex H) {p : (Fin n)ᵒᵈ}
    (hp : p ∈ (cut i).reverse.left) : RaySearch.Cut p (cut i).reverse.left (cut i).reverse.right := by
  refine ⟨(cut i).reverse.separated p hp, (cut i).reverse.separated, ?_⟩
  intro z hz w hpw hwz
  have hEnd := ((right_bounds i (ofDual p)).mp hp).2
  have hLow := ((left_bounds i (ofDual z)).mp hz).1
  change (ofDual w).val < (ofDual p).val at hpw
  change (ofDual z).val < (ofDual w).val at hwz
  change (ofDual w) ∈ (cut i).right ∨ (ofDual w) ∈ (cut i).left
  rw [right_bounds, left_bounds]
  omega

def mirrorPos {n H : ℕ} (i : CutIndex H) (p : (Fin n)ᵒᵈ) : ℕ :=
  base i + side i + side i - 1 - (ofDual p).val

theorem mirrorCoords {n H : ℕ} (i : CutIndex H) :
    LeftCoordinates (cut (n := n) i).reverse (mirrorPos i) i.1.val := by
  constructor
  · intro a b v ha hb hav hvb
    have ha := (right_bounds i (ofDual a)).mp ha
    have hb := (right_bounds i (ofDual b)).mp hb
    change (ofDual v).val ≤ (ofDual a).val at hav
    change (ofDual b).val ≤ (ofDual v).val at hvb
    exact (right_bounds i (ofDual v)).mpr ⟨by omega, by omega⟩
  · intro a ha
    have ha := (right_bounds i (ofDual a)).mp ha
    change mirrorPos i a < side i
    unfold mirrorPos
    omega
  · intro a ha b hb hab
    have ha := (right_bounds i (ofDual a)).mp ha
    have hb := (right_bounds i (ofDual b)).mp hb
    change (ofDual b).val < (ofDual a).val at hab
    unfold mirrorPos
    omega

def mirrorTest {n H : ℕ} (i : CutIndex H) (p : (Fin n)ᵒᵈ) : Bool :=
  decide (base i ≤ (ofDual p).val ∧ (ofDual p).val < base i + side i)

noncomputable def backwardCut {n H : ℕ} {T : Terrain (Fin n)} (i : CutIndex H)
    (dir : RayPreprocess.Directory T.reverse (padded (atMirror n (2 ^ H)) (mirrorBase i + side i) i.1.val)) :
    Cost.Counted (List ((Fin n)ᵒᵈ × (Fin n)ᵒᵈ)) :=
  runForward (atMirror n (2 ^ H)) (mirrorBase i + side i) i.1.val dir (mirrorPos i)
    (slotRange (atMirror n (2 ^ H)) (mirrorBase i) (side i))
    (slotRange (atMirror n (2 ^ H)) (mirrorBase i + side i) (side i)) (mirrorTest i)

noncomputable def backwardPlan {n H : ℕ} (T : Terrain (Fin n)) (i : CutIndex H) :=
  (planLists T.reverse (slotRange (atMirror n (2 ^ H)) (mirrorBase i) (side i))
    (slotRange (atMirror n (2 ^ H)) (mirrorBase i + side i) (side i)) (mirrorTest i)).out

theorem backwardCut_properties {n H : ℕ} {T : Terrain (Fin n)} (hX : T.visibilityGraph.Capped) (i : CutIndex H)
    (dir : RayPreprocess.Directory T.reverse (padded (atMirror n (2 ^ H)) (mirrorBase i + side i) i.1.val))
    : (∀ p v : Fin n, (toDual p, toDual v) ∈ (backwardCut i dir).out ↔
        p ∈ (cut i).right ∧ T.visibilityGraph.lastAcross (cut i) p = (v : WithBot _)) ∧
      ((backwardCut i dir).steps ≤ 400 * side i +
        ∑ j : Fin (2 * side i), 260 * OccupiedCells.allowance i.1.val
          (jobsIn i.1.val (mirrorPos i) ((backwardPlan T i).filterMap activeJob) j).length) ∧
      (backwardCut i dir).out.length ≤ 2 * side i := by
  let left := slotRange (atMirror n (2 ^ H)) (mirrorBase i) (side i)
  let right := slotRange (atMirror n (2 ^ H)) (mirrorBase i + side i) (side i)
  have hOrd : (left ++ right).Pairwise (· < ·) := by
    apply List.pairwise_append.mpr
    refine ⟨slotRange_ordered _ atMirror_ordered _ _, slotRange_ordered _ atMirror_ordered _ _, ?_⟩
    intro a ha b hb
    exact (cut i).reverse.separated a (mirror_left_slots i ▸ List.mem_toFinset.mpr ha)
      b (mirror_right_slots i ▸ List.mem_toFinset.mpr hb)
  have hCap : T.reverse.visibilityGraph.Capped := by rw [T.reverse_graph]; exact T.visibilityGraph.reverse_capped hX
  obtain ⟨hMem, hSteps, hLen⟩ := runForward_verified (atMirror n (2 ^ H)) atMirror_ordered _ _ dir (cut i).reverse
    (mirror_right_layout i) hCap _ (mirrorCoords i) left right (mirror_left_slots i) (mirror_right_slots i) hOrd
    (slotRange_length _ _ _) (slotRange_length _ _ _) (fun _ hp => reverseRayCut i hp) (mirrorTest i)
    (fun a => by change (mirrorTest i a = true ↔ ofDual a ∈ (cut i).left); simp [mirrorTest, left_bounds])
  refine ⟨?_, hSteps, hLen.trans (Nat.mul_le_mul_left _ (slotRange_length _ _ _))⟩
  intro p v
  have hRun := hMem (toDual p) (toDual v)
  rw [T.reverse_graph, reverse_firstAcross_iff] at hRun
  change (toDual p, toDual v) ∈
    (runForward (atMirror n (2 ^ H)) (mirrorBase i + side i) i.1.val dir (mirrorPos i) left right (mirrorTest i)).out ↔
    toDual p ∈ (cut i).reverse.left ∧ T.visibilityGraph.lastAcross (cut i) p = (v : WithBot _)
  exact hRun

theorem backwardCut_verified {n H : ℕ} {T : Terrain (Fin n)} (hX : T.visibilityGraph.Capped) (i : CutIndex H)
    (dir : RayPreprocess.Directory T.reverse (padded (atMirror n (2 ^ H)) (mirrorBase i + side i) i.1.val))
    {p v : Fin n} : (toDual p, toDual v) ∈ (backwardCut i dir).out ↔
    p ∈ (cut i).right ∧ T.visibilityGraph.lastAcross (cut i) p = (v : WithBot _) :=
  (backwardCut_properties hX i dir).1 p v

end ConvexLean.DyadicCuts
