import ConvexLean.RayCutArrays
import ConvexLean.RayDirectoryAt

/-! Reuse one forward and one reflected directory for all crossing arrays. -/

namespace ConvexLean.DyadicCuts

open RaySearch RayLayout RayPreprocess CutSchedule OrderedGraph
open Cost (Counted)

structure CutValuesBounded (A : Arrays) : Prop where
  first : ∀ {x y}, x < A.side → A.f x = some y → y < A.side
  last : ∀ {x y}, y < A.side → A.g y = some x → x < A.side
  internalLeft : ∀ {x r}, x < A.side → A.r x = some r → r < A.side
  internalRight : ∀ {y l}, y < A.side → A.l y = some l → l < A.side
  lastSize : A.lastAcross.size = A.side

theorem CutValuesBounded.lastTotal {A : Arrays} (hA : CutValuesBounded A) {y x : ℕ}
    (h : A.g y = some x) : x < A.side := by
  have hy : y < A.lastAcross.size := by
    by_contra! hLarge
    simp [Arrays.g, Array.getD, hLarge] at h
  exact hA.last (hA.lastSize ▸ hy) h

inductive BoundedTree : Hierarchy.Prepared → Prop
  | singleton : BoundedTree .singleton
  | fork {A L R} : CutValuesBounded A → BoundedTree L → BoundedTree R → BoundedTree (.fork A L R)

theorem bounded_lookup {T : Hierarchy.Prepared} (hT : BoundedTree T) (height depth index : ℕ) {A : Arrays}
    (hA : (Hierarchy.lookup height T depth index).out = some A) : CutValuesBounded A := by
  induction hT generalizing height depth index with
  | singleton => cases height <;> simp [Hierarchy.lookup] at hA
  | @fork root L R hRoot _ _ ihL ihR =>
    cases height with
    | zero => simp [Hierarchy.lookup] at hA
    | succ h =>
      by_cases hd : depth = h
      · have he : root = A := Option.some.inj (by simpa only [Hierarchy.lookup, ite_eq_left hd] using hA)
        exact he ▸ hRoot
      · by_cases hi : index < 2 ^ (h - (depth + 1))
        · exact ihL h depth index (by simpa [Hierarchy.lookup, hd, hi] using hA)
        · exact ihR h depth (index - 2 ^ (h - (depth + 1))) (by simpa [Hierarchy.lookup, hd, hi] using hA)

private theorem count_halves {H : ℕ} (i : CutIndex H) :
    2 ^ (H - i.1.val) = 2 * 2 ^ (H - (i.1.val + 1)) := by
  have he : H - i.1.val = H - (i.1.val + 1) + 1 := by have := i.1.isLt; omega
  rw [he, Nat.pow_succ']

def forwardBlock {H : ℕ} (i : CutIndex H) : Fin (2 ^ (H - i.1.val)) :=
  ⟨2 * i.2.val + 1, by rw [count_halves i]; have := i.2.isLt; omega⟩

def backwardBlock {H : ℕ} (i : CutIndex H) : Fin (2 ^ (H - i.1.val)) :=
  ⟨2 ^ (H - i.1.val) - (2 * i.2.val + 1), by
    have hp : 0 < (2 : ℕ) ^ (H - i.1.val) := Nat.pow_pos (by decide)
    omega⟩

private theorem mirror_block_base {H : ℕ} (i : CutIndex H) :
    (backwardBlock i).val * 2 ^ i.1.val = mirrorBase i + side i := by
  have hH : i.1.val ≤ H := i.1.isLt.le
  have hPow : 2 ^ (H - i.1.val) * 2 ^ i.1.val = (2 : ℕ) ^ H := by rw [← Nat.pow_add, Nat.sub_add_cancel hH]
  change (2 ^ (H - i.1.val) - (2 * i.2.val + 1)) * side i = _
  rw [Nat.sub_mul, show 2 ^ (H - i.1.val) * side i = 2 ^ H from hPow, Nat.add_mul, Nat.one_mul]
  have hEnd := block_end i
  unfold mirrorBase base at *
  omega

structure CutDirectories {n H : ℕ} (T : Terrain (Fin n)) (i : CutIndex H) where
  forward : Directory T (padded (atSlot n) (base i + side i) i.1.val)
  backward : Directory T.reverse (padded (atMirror n (2 ^ H)) (mirrorBase i + side i) i.1.val)

noncomputable def pickDirectories {n H : ℕ} {T : Terrain (Fin n)}
    (dir : Directory T (padded (atSlot n) 0 H))
    (rev : Directory T.reverse (padded (atMirror n (2 ^ H)) 0 H)) (i : CutIndex H) : Counted (CutDirectories T i) :=
  let d := i.1.val
  let k := H - d
  have he : d + k = H := Nat.add_sub_of_le i.1.isLt.le
  let f := descend (atSlot n) d k 0 (he.symm ▸ dir) (forwardBlock i)
  let mirrored := atMirror n (2 ^ H)
  let reflDir : Directory T.reverse (padded mirrored 0 (d + k)) :=
    (congrArg (padded mirrored 0) he).symm ▸ rev
  let g := descend mirrored d k 0 reflDir (backwardBlock i)
  have hF : 0 + (forwardBlock i).val * 2 ^ d = base i + side i := by
    simp only [Nat.zero_add, forwardBlock, d, Nat.add_mul, Nat.one_mul, base, side]
  have hG : 0 + (backwardBlock i).val * 2 ^ d = mirrorBase i + side i := by simpa only [Nat.zero_add] using mirror_block_base i
  ⟨⟨hF ▸ f.out, hG ▸ g.out⟩, f.steps + g.steps + 12⟩

theorem pickDirectories_steps {n H : ℕ} {T : Terrain (Fin n)}
    (dir : Directory T (padded (atSlot n) 0 H)) (rev : Directory T.reverse (padded (atMirror n (2 ^ H)) 0 H))
    (i : CutIndex H) : (pickDirectories dir rev i).steps ≤ 24 * (H + 1) := by
  simp only [pickDirectories, descend_steps]
  omega

noncomputable def readCrossing {n H : ℕ} {T : Terrain (Fin n)}
    (dir : Directory T (padded (atSlot n) 0 H))
    (rev : Directory T.reverse (padded (atMirror n (2 ^ H)) 0 H)) (i : CutIndex H) : Counted Arrays :=
  let localDirs := pickDirectories dir rev i
  let result := crossingArrays i localDirs.out.forward localDirs.out.backward
  ⟨result.out, result.steps + localDirs.steps⟩

theorem readCrossing_side {n H : ℕ} {T : Terrain (Fin n)}
    (dir : Directory T (padded (atSlot n) 0 H)) (rev : Directory T.reverse (padded (atMirror n (2 ^ H)) 0 H))
    (i : CutIndex H) : (readCrossing dir rev i).out.side = side i := rfl

theorem readCrossing_lastSize {n H : ℕ} {T : Terrain (Fin n)}
    (dir : Directory T (padded (atSlot n) 0 H)) (rev : Directory T.reverse (padded (atMirror n (2 ^ H)) 0 H))
    (i : CutIndex H) : (readCrossing dir rev i).out.lastAcross.size = (readCrossing dir rev i).out.side := by
  let pair := (pickDirectories dir rev i).out
  exact crossingArrays_lastSize i pair.forward pair.backward

theorem readCrossing_spec {n H : ℕ} {T : Terrain (Fin n)} (hX : T.visibilityGraph.Capped)
    (dir : Directory T (padded (atSlot n) 0 H)) (rev : Directory T.reverse (padded (atMirror n (2 ^ H)) 0 H))
    (i : CutIndex H) : Inside.Crossing T.visibilityGraph.padNat (base i) (readCrossing dir rev i).out := by
  let pair := (pickDirectories dir rev i).out
  exact crossingArrays_spec hX i pair.forward pair.backward

def childBlock {H height : ℕ} (hHeight : height + 1 ≤ H) (i : Fin (2 ^ (H - (height + 1))))
    (right : Bool) : Fin (2 ^ (H - height)) :=
  ⟨2 * i.val + (if right then 1 else 0), by
    have he : H - height = H - (height + 1) + 1 := by omega
    rw [he, Nat.pow_succ']
    have hi := i.isLt
    split <;> omega⟩

theorem childBase {H height : ℕ} (hHeight : height + 1 ≤ H) (i : Fin (2 ^ (H - (height + 1))))
    (right : Bool) : (childBlock hHeight i right).val * 2 ^ height =
      i.val * 2 ^ (height + 1) + if right then 2 ^ height else 0 := by
  cases right <;> simp [childBlock, Nat.pow_succ] <;> ring

noncomputable def buildCrossing {H : ℕ} (read : CutIndex H → Counted Arrays) :
    (height : ℕ) → (hHeight : height ≤ H) → Fin (2 ^ (H - height)) → Counted Hierarchy.Result
  | 0, _, _ => ⟨⟨Inside.singleton, .singleton⟩, 4⟩
  | height + 1, hHeight, i =>
    let left := buildCrossing read height (by omega) (childBlock hHeight i false)
    let right := buildCrossing read height (by omega) (childBlock hHeight i true)
    let raw := read ⟨⟨height, hHeight⟩, i⟩
    let cut := Extremes.install (Inside.install raw.out left.out.inner right.out.inner)
    let updated := Inside.join cut.out left.out.inner right.out.inner
    ⟨⟨updated.out, .fork cut.out left.out.cuts right.out.cuts⟩,
      left.steps + right.steps + raw.steps + cut.steps + updated.steps + 20⟩

theorem buildCrossing_certified {n H : ℕ} {G : OrderedGraph (Fin n)} (hX : G.Capped)
    (read : CutIndex H → Counted Arrays) (hSize : ∀ i, (read i).out.side = side i)
    (hLastSize : ∀ i, (read i).out.lastAcross.size = (read i).out.side)
    (hRead : ∀ i, Inside.Crossing G.padNat (base i) (read i).out) (height : ℕ) (hHeight : height ≤ H)
    (j : Fin (2 ^ (H - height))) :
    let res := (buildCrossing read height hHeight j).out
    Inside.Models G.padNat (j.val * 2 ^ height) (2 ^ height) res.inner ∧
      Hierarchy.Certified G.padNat (j.val * 2 ^ height) height res.cuts ∧ BoundedTree res.cuts := by
  induction height with
  | zero => exact ⟨Inside.singleton_models _ _, .singleton _, .singleton⟩
  | succ h ih =>
    let i : CutIndex H := ⟨⟨h, hHeight⟩, j⟩
    let b := j.val * 2 ^ (h + 1)
    let left := (buildCrossing read h (by omega) (childBlock hHeight j false)).out
    let right := (buildCrossing read h (by omega) (childBlock hHeight j true)).out
    have hBase : base i = b := by simp [base, side, b, i, Nat.pow_succ]; ring
    obtain ⟨hL, hLC, hLB⟩ := ih (by omega : h ≤ H) (childBlock hHeight j false)
    obtain ⟨hR, hRC, hRB⟩ := ih (by omega : h ≤ H) (childBlock hHeight j true)
    simp only [childBase, Bool.false_eq_true, ite_false, ite_true, Nat.add_zero] at hL hLC hR hRC
    have hS : (read i).out.side = 2 ^ h := hSize i
    have hCross : Inside.Crossing G.padNat b (read i).out := hBase ▸ hRead i
    let input := Inside.install (read i).out left.inner right.inner
    let cut := (Extremes.install input).out
    have hModels : Offset.Models G.padNat b cut := Extremes.install_models (Inside.install_known hCross
      (by simpa only [hS] using hL) (by simpa only [hS] using hR))
    have hCross' : Inside.Crossing G.padNat b cut := ⟨hCross.first, hCross.last, hCross.first_bound, hCross.last_bound⟩
    have hCutSide : cut.side = 2 ^ h := hS
    have hL' : Inside.Models G.padNat b cut.side left.inner := by rw [hCutSide]; exact hL
    have hR' : Inside.Models G.padNat (b + cut.side) cut.side right.inner := by rw [hCutSide]; exact hR
    have hInner := Inside.join_models (padNat_capped hX) hCross' hModels hL' hR'
    have hBounds : CutValuesBounded cut := by
      refine ⟨hCross'.first_bound, hCross'.last_bound, ?_, ?_, hLastSize i⟩
      · intro x r hx hr
        change left.inner.last x = some r at hr
        exact hS.symm ▸ hL.last_bound (hS ▸ hx) hr
      · intro y l hy hl
        change right.inner.first y = some l at hl
        exact hS.symm ▸ hR.first_bound (hS ▸ hy) hl
    refine ⟨?_, Hierarchy.Certified.fork hS hModels hLC hRC, .fork hBounds hLB hRB⟩
    change Inside.Models G.padNat b (2 ^ (h + 1)) (Inside.join cut left.inner right.inner).out
    rw [Nat.pow_succ, Nat.mul_two, ← hCutSide]
    exact hInner

def rootBlock (H : ℕ) : Fin (2 ^ (H - H)) := ⟨0, by simp⟩

noncomputable def prepareCrossing {n : ℕ} (T : Terrain (Fin n)) (H : ℕ) : Counted Hierarchy.Prepared :=
  let dir := RayPreprocess.prepare T (atSlot n) atSlot_ordered 0 H
  let rev := RayPreprocess.prepare T.reverse (atMirror n (2 ^ H)) atMirror_ordered 0 H
  let packed := buildCrossing (readCrossing dir.out.directory rev.out.directory) H le_rfl (rootBlock H)
  ⟨packed.out.cuts, dir.steps + rev.steps + packed.steps + 16⟩

theorem prepareCrossing_certified {n : ℕ} (T : Terrain (Fin n)) (hX : T.visibilityGraph.Capped) (H : ℕ) :
    Hierarchy.Certified T.visibilityGraph.padNat 0 H (prepareCrossing T H).out := by
  let dir := (RayPreprocess.prepare T (atSlot n) atSlot_ordered 0 H).out.directory
  let rev := (RayPreprocess.prepare T.reverse (atMirror n (2 ^ H)) atMirror_ordered 0 H).out.directory
  have h := (buildCrossing_certified hX (readCrossing dir rev) (readCrossing_side dir rev) (readCrossing_lastSize dir rev)
    (readCrossing_spec hX dir rev) H le_rfl (rootBlock H)).2.1
  change Hierarchy.Certified T.visibilityGraph.padNat 0 H
    (buildCrossing (readCrossing dir rev) H le_rfl (rootBlock H)).out.cuts
  simpa only [rootBlock, Nat.zero_mul] using h

theorem prepareCrossing_bounded {n : ℕ} (T : Terrain (Fin n)) (hX : T.visibilityGraph.Capped) (H : ℕ) :
    BoundedTree (prepareCrossing T H).out := by
  let dir := (RayPreprocess.prepare T (atSlot n) atSlot_ordered 0 H).out.directory
  let rev := (RayPreprocess.prepare T.reverse (atMirror n (2 ^ H)) atMirror_ordered 0 H).out.directory
  exact (buildCrossing_certified hX (readCrossing dir rev) (readCrossing_side dir rev) (readCrossing_lastSize dir rev)
    (readCrossing_spec hX dir rev) H le_rfl (rootBlock H)).2.2

noncomputable def crossingFamily {n : ℕ} (T : Terrain (Fin n)) (hX : T.visibilityGraph.Capped) (H : ℕ) :
    CutFamily T.visibilityGraph H := Hierarchy.CutFamily.ofCertified (prepareCrossing_certified T hX H)

end ConvexLean.DyadicCuts
