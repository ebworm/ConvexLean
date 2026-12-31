import ConvexLean.AreaSupport
import ConvexLean.RayHull

/-! A linear scan produces a common upper support of the two spatial hull
halves at any prescribed vertical coordinate in the query plane. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)
open RaySearch (Terrain intercept)
open scoped Classical

variable {V : Type*} [LinearOrder V]

def bridgeTerrain (lift : V → Lift) (hX : StrictMono fun v => (lift v).1.1) (y : ℝ) : Terrain V where
  pt v := ((lift v).1.1, (lift v).2 + (lift v).1.2 * y)
  x_strict := hX

theorem bridgeTerrain_intercept (lift : V → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (y lam : ℝ) (v : V) : intercept lam ((bridgeTerrain lift hX y).pt v) = value (-lam, y) (lift v) := by
  unfold intercept bridgeTerrain value
  dsimp only
  ring

structure SpatialBridge (V : Type*) where
  left : V
  right : V
  abscissa : ℝ

def prepareSpatialBridge (lift : V → Lift) (hX : StrictMono fun v => (lift v).1.1) (y : ℝ)
    (isLeft : V → Bool) (sites : List V) : Counted (Option (SpatialBridge V)) :=
  let T := bridgeTerrain lift hX y
  let hull := RayHull.build T sites
  let edge := RayHull.crossing isLeft hull.out
  ⟨edge.out.map (fun e => ⟨e.1, e.2, -slope (T.pt e.1) (T.pt e.2)⟩),
    4 * hull.steps + edge.steps + 24⟩

theorem prepareSpatialBridge_steps (lift : V → Lift) (hX : StrictMono fun v => (lift v).1.1) (y : ℝ)
    (isLeft : V → Bool) (sites : List V) :
    (prepareSpatialBridge lift hX y isLeft sites).steps ≤ 152 * sites.length + 44 := by
  let T := bridgeTerrain lift hX y
  have hBuild := RayHull.build_steps_amortized T sites
  have hCross := RayHull.crossing_steps isLeft (RayHull.build T sites).out
  have hLen := (RayHull.build_sublist T sites).length_le
  change 4 * (RayHull.build T sites).steps + (RayHull.crossing isLeft (RayHull.build T sites).out).steps + 24 ≤ _
  omega

def SpatialBridge.Valid (lift : V → Lift) (y : ℝ) (sites : List V) (L R : Finset V) :
    Option (SpatialBridge V) → Prop
  | none => L = ∅ ∨ R = ∅
  | some bridge =>
    bridge.left ∈ L ∧ bridge.right ∈ R ∧
      value (bridge.abscissa, y) (lift bridge.left) = value (bridge.abscissa, y) (lift bridge.right) ∧
      ∀ w ∈ sites, value (bridge.abscissa, y) (lift w) ≤ value (bridge.abscissa, y) (lift bridge.left)

set_option maxHeartbeats 500000 in
theorem prepareSpatialBridge_correct (lift : V → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (y : ℝ) (isLeft : V → Bool) (sites : List V) (L R : Finset V)
    (hSorted : sites.Pairwise (· < ·)) (hSet : sites.toFinset = L ∪ R)
    (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r) (hSelect : ∀ v ∈ sites, isLeft v = true ↔ v ∈ L) :
    SpatialBridge.Valid lift y sites L R (prepareSpatialBridge lift hX y isLeft sites).out := by
  let T := bridgeTerrain lift hX y
  let hull := (RayHull.build T sites).out
  let edge := (RayHull.crossing isLeft hull).out
  change SpatialBridge.Valid lift y sites L R (edge.map (fun e => ⟨e.1, e.2, -slope (T.pt e.1) (T.pt e.2)⟩))
  cases he : edge with
  | none =>
    have hRay := RayHull.computeBridgeBy_correct T L R sites isLeft hSorted hSet hSep hSelect
    change RayOracle.BridgeOK T L R (edge.map (fun uv => slope (T.pt uv.1) (T.pt uv.2))) at hRay
    rw [he] at hRay
    exact hRay
  | some pair =>
    obtain ⟨u, v⟩ := pair
    obtain ⟨hu, hv, pre, post, hHull⟩ := RayHull.crossing_sound isLeft he
    have hSub : hull.Sublist sites := RayHull.build_sublist T sites
    have hu' : u ∈ sites := hSub.subset (by rw [hHull]; simp)
    have hv' : v ∈ sites := hSub.subset (by rw [hHull]; simp)
    have hL := (hSelect u hu').mp hu
    have hR : v ∈ R := by
      have hUV : v ∈ L ∪ R := hSet ▸ List.mem_toFinset.mpr hv'
      exact (Finset.mem_union.mp hUV).resolve_left (fun h => Bool.noConfusion (hv.symm.trans ((hSelect v hv').mpr h)))
    let lam := slope (T.pt u) (T.pt v)
    have hEq : intercept lam (T.pt u) = intercept lam (T.pt v) := by
      have h := slope_mul_dx (a := T.pt u) (b := T.pt v) (T.x_strict (hSep u hL v hR)).ne'
      change lam * ((T.pt v).1 - (T.pt u).1) = (T.pt v).2 - (T.pt u).2 at h
      unfold intercept
      linear_combination h
    obtain ⟨hDown, hDom⟩ := RayHull.build_correct T hSorted
    have hOrd := hSorted.sublist hSub
    have hHullMax := RayHull.adjacent_supports T pre u v post (hHull ▸ hOrd) (hHull ▸ hDown)
    have hMax (w : V) (hw : w ∈ sites) : intercept lam (T.pt w) ≤ intercept lam (T.pt u) := by
      obtain ⟨z, hz, hLe⟩ := hDom w hw lam
      exact hLe.trans (hHullMax z (hHull ▸ hz))
    change u ∈ L ∧ v ∈ R ∧ value (-lam, y) (lift u) = value (-lam, y) (lift v) ∧ _
    refine ⟨hL, hR, ?_, fun w hw => ?_⟩
    · simpa only [T, bridgeTerrain_intercept] using hEq
    · simpa only [T, bridgeTerrain_intercept] using hMax w hw

theorem spatialBridge_partition (lift : V → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (y : ℝ) {L R : Finset V} (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r)
    (bridge : SpatialBridge V) (hL : bridge.left ∈ L) (hR : bridge.right ∈ R)
    (hTie : value (bridge.abscissa, y) (lift bridge.left) = value (bridge.abscissa, y) (lift bridge.right))
    (hMax : ∀ w ∈ L ∪ R, value (bridge.abscissa, y) (lift w) ≤ value (bridge.abscissa, y) (lift bridge.left)) :
    (∀ x < bridge.abscissa, ∀ r ∈ R, value (x, y) (lift r) < value (x, y) (lift bridge.left)) ∧
      ∀ x > bridge.abscissa, ∀ l ∈ L, value (x, y) (lift l) < value (x, y) (lift bridge.right) := by
  constructor
  · intro x hx r hr
    have hAt := hMax r (Finset.mem_union.mpr (Or.inr hr))
    have hPositive := mul_pos (sub_pos.mpr hx) (sub_pos.mpr (hX (hSep bridge.left hL r hr)))
    simp only [value] at hAt ⊢
    nlinarith only [hAt, hPositive]
  · intro x hx l hl
    have hAt := (hMax l (Finset.mem_union.mpr (Or.inl hl))).trans_eq hTie
    have hPositive := mul_pos (sub_pos.mpr hx) (sub_pos.mpr (hX (hSep l hl bridge.right hR)))
    simp only [value] at hAt ⊢
    nlinarith only [hAt, hPositive]

theorem spatialBridge_abscissa_unique (lift : V → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (y : ℝ) {L R : Finset V} (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r)
    (first second : SpatialBridge V)
    (h₁ : first.left ∈ L ∧ first.right ∈ R ∧
      value (first.abscissa, y) (lift first.left) = value (first.abscissa, y) (lift first.right) ∧
      ∀ w ∈ L ∪ R, value (first.abscissa, y) (lift w) ≤ value (first.abscissa, y) (lift first.left))
    (h₂ : second.left ∈ L ∧ second.right ∈ R ∧
      value (second.abscissa, y) (lift second.left) = value (second.abscissa, y) (lift second.right) ∧
      ∀ w ∈ L ∪ R, value (second.abscissa, y) (lift w) ≤ value (second.abscissa, y) (lift second.left)) :
    first.abscissa = second.abscissa := by
  obtain ⟨hL, hR, hEq, hMax⟩ := h₁
  obtain ⟨hL', hR', hEq', hMax'⟩ := h₂
  have hSides := spatialBridge_partition lift hX y hSep first hL hR hEq hMax
  apply le_antisymm
  · by_contra! hx
    have hStrict := hSides.1 second.abscissa hx second.right hR'
    rw [← hEq'] at hStrict
    exact hStrict.not_ge (hMax' first.left (Finset.mem_union.mpr (Or.inl hL)))
  · by_contra! hx
    have hStrict := hSides.2 second.abscissa hx second.left hL'
    exact hStrict.not_ge (hMax' first.right (Finset.mem_union.mpr (Or.inr hR)))

end ConvexLean.AreaEnvelope
