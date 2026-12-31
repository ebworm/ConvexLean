import ConvexLean.RayCutForward
import ConvexLean.CutCoordinates

/-! Real siblings are obtained by scanning consecutive padded slots. -/

namespace ConvexLean.DyadicCuts

open RaySearch RayLayout
open scoped BigOperators

def atSlot (n j : ℕ) : Option (Fin n) := if h : j < n then some ⟨j, h⟩ else none

theorem atSlot_some {n j : ℕ} {v : Fin n} : atSlot n j = some v ↔ j = v.val := by
  unfold atSlot
  split
  · rw [Option.some.injEq, Fin.ext_iff]
  · exact ⟨by simp, fun he => False.elim (by omega)⟩

theorem atSlot_ordered {n i j : ℕ} {u v : Fin n} (h : i < j)
    (hu : atSlot n i = some u) (hv : atSlot n j = some v) : u < v := by
  change u.val < v.val
  simpa only [atSlot_some.mp hu, atSlot_some.mp hv] using h

def slotRange {V : Type*} (slot : ℕ → Option V) (start width : ℕ) : List V :=
  (List.range' start width).filterMap slot

theorem slotRange_mem {V : Type*} (slot : ℕ → Option V) (start width : ℕ) (v : V) :
    v ∈ slotRange slot start width ↔ ∃ j, start ≤ j ∧ j < start + width ∧ slot j = some v := by
  unfold slotRange
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨j, hj, he⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_range'.mp hj
    exact ⟨_, by omega, by omega, he⟩
  · rintro ⟨j, hLow, hHigh, hSlot⟩
    refine ⟨j, List.mem_range'.mpr ⟨j - start, by omega, ?_⟩, hSlot⟩
    omega

theorem slotRange_length {V : Type*} (slot : ℕ → Option V) (start width : ℕ) :
    (slotRange slot start width).length ≤ width := by
  unfold slotRange
  exact Nat.le_trans (List.length_filterMap_le _ _) (by simp)

theorem slotRange_ordered {V : Type*} [LinearOrder V] (slot : ℕ → Option V)
    (hSlot : ∀ {i j u v}, i < j → slot i = some u → slot j = some v → u < v) (start width : ℕ) :
    (slotRange slot start width).Pairwise (· < ·) := by
  rw [slotRange, List.pairwise_filterMap]
  apply (List.pairwise_lt_range' _ (by decide : 0 < 1)).imp
  exact fun h _ hu _ hv => hSlot h hu hv

theorem left_bounds {n H : ℕ} (i : CutIndex H) (p : Fin n) :
    p ∈ (cut i).left ↔ base i ≤ p.val ∧ p.val < base i + side i :=
  (padded_left_iff i p).symm.trans Finset.mem_Ico

theorem right_bounds {n H : ℕ} (i : CutIndex H) (p : Fin n) :
    p ∈ (cut i).right ↔ base i + side i ≤ p.val ∧ p.val < base i + side i + side i :=
  (padded_right_iff i p).symm.trans Finset.mem_Ico

theorem left_slots {n H : ℕ} (i : CutIndex H) :
    (slotRange (atSlot n) (base i) (side i)).toFinset = (cut i).left := by
  ext p
  simp only [List.mem_toFinset, slotRange_mem, atSlot_some, left_bounds]
  exact ⟨fun ⟨_, hL, hR, he⟩ => ⟨he ▸ hL, he ▸ hR⟩, fun ⟨hL, hR⟩ => ⟨p.val, hL, hR, rfl⟩⟩

theorem right_slots {n H : ℕ} (i : CutIndex H) :
    (slotRange (atSlot n) (base i + side i) (side i)).toFinset = (cut i).right := by
  ext p
  simp only [List.mem_toFinset, slotRange_mem, atSlot_some, right_bounds]
  exact ⟨fun ⟨_, hL, hR, he⟩ => ⟨he ▸ hL, he ▸ hR⟩, fun ⟨hL, hR⟩ => ⟨p.val, hL, hR, rfl⟩⟩

theorem right_layout {n H : ℕ} (i : CutIndex H) :
    (padded (atSlot n) (base i + side i) i.1.val).vertices = (cut i).right := by
  rw [← right_slots i]
  ext p
  simp [mem_padded_vertices, slotRange_mem, side]

theorem isRayCut {n H : ℕ} (i : CutIndex H) {p : Fin n} (hp : p ∈ (cut i).left) :
    RaySearch.Cut p (cut i).left (cut i).right := by
  refine ⟨(cut i).separated p hp, (cut i).separated, ?_⟩
  intro z hz w hpw hwz
  have hBase := ((left_bounds i p).mp hp).1
  have hEnd := ((right_bounds i z).mp hz).2
  have hLow : p.val < w.val := hpw
  have hHigh : w.val < z.val := hwz
  by_cases h : w.val < base i + side i
  · exact Or.inl ((left_bounds i w).mpr ⟨by omega, h⟩)
  · exact Or.inr ((right_bounds i w).mpr ⟨by omega, by omega⟩)

theorem leftCoords {n H : ℕ} (i : CutIndex H) :
    LeftCoordinates (cut (n := n) i) (fun p => p.val - base i) i.1.val := by
  constructor
  · intro a b v ha hb hav hvb
    exact (left_bounds i v).mpr ⟨((left_bounds i a).mp ha).1.trans (show a.val ≤ v.val from hav),
      (show v.val ≤ b.val from hvb).trans_lt ((left_bounds i b).mp hb).2⟩
  · intro a ha
    have h := (left_bounds i a).mp ha
    change a.val - base i < side i
    omega
  · intro a ha b hb hab
    have h := ((left_bounds i a).mp ha).1
    change a.val < b.val at hab
    omega

def rightTest {n H : ℕ} (i : CutIndex H) (v : Fin n) : Bool :=
  decide (base i + side i ≤ v.val ∧ v.val < base i + side i + side i)

noncomputable def forwardCut {n H : ℕ} {T : Terrain (Fin n)} (i : CutIndex H)
    (dir : RayPreprocess.Directory T (padded (atSlot n) (base i + side i) i.1.val)) :
    Cost.Counted (List (Fin n × Fin n)) :=
  runForward (atSlot n) (base i + side i) i.1.val dir (fun p => p.val - base i)
    (slotRange (atSlot n) (base i) (side i)) (slotRange (atSlot n) (base i + side i) (side i)) (rightTest i)

noncomputable def forwardPlan {n H : ℕ} (T : Terrain (Fin n)) (i : CutIndex H) :=
  (planLists T (slotRange (atSlot n) (base i) (side i))
    (slotRange (atSlot n) (base i + side i) (side i)) (rightTest i)).out

theorem forwardCut_properties {n H : ℕ} {T : Terrain (Fin n)} (hX : T.visibilityGraph.Capped) (i : CutIndex H)
    (dir : RayPreprocess.Directory T (padded (atSlot n) (base i + side i) i.1.val)) :
    (∀ p v, (p, v) ∈ (forwardCut i dir).out ↔ p ∈ (cut i).left ∧ T.visibilityGraph.firstAcross (cut i) p = (v : WithTop _)) ∧
    ((forwardCut i dir).steps ≤ 400 * side i +
      ∑ j : Fin (2 * side i), 260 * OccupiedCells.allowance i.1.val
        (jobsIn i.1.val (fun p => p.val - base i) ((forwardPlan T i).filterMap activeJob) j).length) ∧
    (forwardCut i dir).out.length ≤ 2 * side i := by
  let left := slotRange (atSlot n) (base i) (side i)
  let right := slotRange (atSlot n) (base i + side i) (side i)
  have hOrd : (left ++ right).Pairwise (· < ·) := by
    apply List.pairwise_append.mpr
    refine ⟨slotRange_ordered (atSlot n) atSlot_ordered _ _, slotRange_ordered (atSlot n) atSlot_ordered _ _, ?_⟩
    intro a ha b hb
    exact (cut i).separated a (left_slots i ▸ List.mem_toFinset.mpr ha)
      b (right_slots i ▸ List.mem_toFinset.mpr hb)
  obtain ⟨hMem, hSteps, hLen⟩ := runForward_verified (atSlot n) atSlot_ordered _ _ dir (cut i) (right_layout i) hX
    _ (leftCoords i) left right (left_slots i) (right_slots i) hOrd (slotRange_length _ _ _)
    (slotRange_length _ _ _) (fun _ hp => isRayCut i hp) (rightTest i) (fun a => by simp [rightTest, right_bounds])
  exact ⟨hMem, hSteps, hLen.trans (Nat.mul_le_mul_left _ (slotRange_length _ _ _))⟩

theorem forwardCut_verified {n H : ℕ} {T : Terrain (Fin n)} (hX : T.visibilityGraph.Capped) (i : CutIndex H)
    (dir : RayPreprocess.Directory T (padded (atSlot n) (base i + side i) i.1.val)) {p v : Fin n} :
    (p, v) ∈ (forwardCut i dir).out ↔ p ∈ (cut i).left ∧ T.visibilityGraph.firstAcross (cut i) p = (v : WithTop _) :=
  (forwardCut_properties hX i dir).1 p v

end ConvexLean.DyadicCuts
