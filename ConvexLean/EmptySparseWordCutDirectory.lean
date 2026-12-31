import ConvexLean.EmptySparseWordDirectory
import ConvexLean.RayCrossHierarchy

/-! Select the two dyadic subtrees used by one crossing computation.
The word implementation follows the same integer tree indices as the
real directory, without revisiting its already built subtrees. -/
namespace ConvexLean.EmptySparseWords

open Cost (Counted)
open RaySearch RayPreprocess RayLayout DyadicCuts

variable {V : Type*}

def descendWordDirectoryRaw (slot : ℕ → Option V) (d : ℕ) :
    (k base : ℕ) → WordRayDirectory (padded slot base (d + k)) →
    (i : Fin (2 ^ k)) → WordRayDirectory (padded slot (base + i.val * 2 ^ d) d)
  | 0, base, dir, i => by
    have h : base + i.val * 2 ^ d = base := by
      have hi : i.val < 1 := i.isLt
      have he : i.val = 0 := by omega
      simp
    exact h.symm ▸ dir
  | k + 1, base, .fork _ l r, i =>
    if hLeft : i.val < 2 ^ k then
      descendWordDirectoryRaw slot d k base l ⟨i.val, hLeft⟩
    else
      have he : i.val - 2 ^ k < 2 ^ k := by
        have hi : i.val < 2 ^ k + 2 ^ k := by simpa only [Nat.pow_succ, Nat.mul_two] using i.isLt
        omega
      let a := descendWordDirectoryRaw slot d k (base + 2 ^ (d + k)) r ⟨i.val - 2 ^ k, he⟩
      have hBase : base + 2 ^ (d + k) + (i.val - 2 ^ k) * 2 ^ d = base + i.val * 2 ^ d := by
        rw [Nat.pow_add, Nat.mul_comm (2 ^ d) (2 ^ k), Nat.add_assoc, ← Nat.add_mul,
          Nat.add_sub_cancel' (Nat.le_of_not_gt hLeft)]
      hBase ▸ a

def descendWordDirectory (slot : ℕ → Option V) (d k base : ℕ)
    (dir : WordRayDirectory (padded slot base (d + k))) (i : Fin (2 ^ k)) :
    Counted (WordRayDirectory (padded slot (base + i.val * 2 ^ d) d)) :=
  ⟨descendWordDirectoryRaw slot d k base dir i, 12 * k + 6⟩

theorem descendWordDirectory_steps (slot : ℕ → Option V) (d k base : ℕ)
    (dir : WordRayDirectory (padded slot base (d + k))) (i : Fin (2 ^ k)) :
    (descendWordDirectory slot d k base dir i).steps = 12 * k + 6 := rfl

section Realization

variable [LinearOrder V] {T : Terrain V}

private theorem wordMatches_layout_cast {s t : Layout V} (e : s = t)
    {word : WordRayDirectory s} {real : Directory T s} (hm : word.Matches T real) :
    (e ▸ word).Matches T (e ▸ real) := by
  subst t
  exact hm

private theorem wordMatches_height_cast (slot : ℕ → Option V) (base : ℕ) {a b : ℕ} (e : a = b)
    {word : WordRayDirectory (padded slot base a)} {real : Directory T (padded slot base a)}
    (hm : word.Matches T real) : (e ▸ word).Matches T (e ▸ real) := by
  subst b
  exact hm

private theorem wordMatches_base_cast (slot : ℕ → Option V) (height : ℕ) {a b : ℕ} (e : a = b)
    {word : WordRayDirectory (padded slot a height)} {real : Directory T (padded slot a height)}
    (hm : word.Matches T real) : (e ▸ word).Matches T (e ▸ real) := by
  subst b
  exact hm

theorem descendWordDirectory_matches (slot : ℕ → Option V) (d k base : ℕ)
    {word : WordRayDirectory (padded slot base (d + k))}
    {real : Directory T (padded slot base (d + k))} (hm : word.Matches T real) (i : Fin (2 ^ k)) :
    (descendWordDirectory slot d k base word i).out.Matches T
      (RayPreprocess.descend slot d k base real i).out := by
  induction k generalizing base with
  | zero =>
    exact wordMatches_base_cast slot d _ hm
  | succ k ih =>
    cases word with
    | fork w wl wr =>
      cases hm with
      | fork hm hl hr =>
        rename_i realLeft realRight realRoot
        have hi : i.val < 2 ^ k + 2 ^ k := by simpa only [Nat.pow_succ, Nat.mul_two] using i.isLt
        let ri : Fin (2 ^ k) := ⟨i.val - 2 ^ k, by omega⟩
        have baseEq (hn : ¬ i.val < 2 ^ k) :
            base + 2 ^ (d+k) + ri.val * 2 ^ d = base + i.val * 2 ^ d := by
          change base + 2 ^ (d+k) + (i.val - 2 ^ k) * 2 ^ d = base + i.val * 2 ^ d
          rw [Nat.pow_add, Nat.mul_comm (2 ^ d) (2 ^ k), Nat.add_assoc, ← Nat.add_mul,
            Nat.add_sub_cancel' (Nat.le_of_not_gt hn)]
        change (if hLeft : i.val < 2 ^ k then
            descendWordDirectoryRaw slot d k base wl ⟨i.val,hLeft⟩ else
              baseEq hLeft ▸ descendWordDirectoryRaw slot d k (base + 2 ^ (d+k)) wr ri).Matches T
          (if hLeft : i.val < 2 ^ k then
            RayPreprocess.descendRaw slot d k base realLeft ⟨i.val,hLeft⟩ else
              baseEq hLeft ▸ RayPreprocess.descendRaw slot d k (base + 2 ^ (d+k)) realRight ri)
        by_cases hLeft : i.val < 2 ^ k
        · rw [dite_eq_left hLeft, dite_eq_left hLeft]
          exact ih base hl ⟨i.val, hLeft⟩
        · rw [dite_eq_right hLeft, dite_eq_right hLeft]
          exact wordMatches_base_cast slot d _ (ih (base + 2 ^ (d+k)) hr ri)

theorem gatherWordDirectory_steps_eq (atSlot : ℕ → Option V) (d k base : ℕ)
    {word : WordRayDirectory (padded atSlot base (d+k))}
    {real : Directory T (padded atSlot base (d+k))} (hm : word.Matches T real)
    (wacc : List (WordRayReady V)) (racc : List (LevelEntry T d)) :
    (gatherWordDirectory atSlot d k base word wacc).steps =
      (gather atSlot d k base real racc).steps := by
  induction k generalizing base wacc racc with
  | zero => rfl
  | succ k ih =>
    cases word with
    | fork root left right =>
      cases hm with
      | fork hRoot hL hR =>
        rename_i realLeft realRight realRoot
        let wRight := gatherWordDirectory atSlot d k (base + 2 ^ (d+k)) right wacc
        let rRight := gather atSlot d k (base + 2 ^ (d+k)) realRight racc
        change (gatherWordDirectory atSlot d k base left wRight.out).steps + wRight.steps + 12 =
          (gather atSlot d k base realLeft rRight.out).steps + rRight.steps + 12
        rw [ih base hL wRight.out rRight.out, ih (base + 2 ^ (d+k)) hR wacc racc]

end Realization

private theorem word_mirror_block_base {H : ℕ} (i : CutIndex H) :
    (backwardBlock i).val * 2 ^ i.1.val = mirrorBase i + side i := by
  have hH : i.1.val ≤ H := i.1.isLt.le
  have hPow : 2 ^ (H - i.1.val) * 2 ^ i.1.val = (2 : ℕ) ^ H := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hH]
  change (2 ^ (H - i.1.val) - (2 * i.2.val + 1)) * side i = _
  rw [Nat.sub_mul, show 2 ^ (H - i.1.val) * side i = 2 ^ H from hPow, Nat.add_mul, Nat.one_mul]
  have hEnd := block_end i
  unfold mirrorBase base at *
  omega

structure WordCutDirectories {n H : ℕ} (i : CutIndex H) where
  forward : WordRayDirectory (padded (atSlot n) (base i + side i) i.1.val)
  backward : WordRayDirectory (padded (atMirror n (2 ^ H)) (mirrorBase i + side i) i.1.val)

def pickWordDirectories {n H : ℕ}
    (dir : WordRayDirectory (padded (atSlot n) 0 H))
    (rev : WordRayDirectory (padded (atMirror n (2 ^ H)) 0 H)) (i : CutIndex H) :
    Counted (WordCutDirectories (n := n) i) :=
  let d := i.1.val
  let k := H - d
  have he : d + k = H := Nat.add_sub_of_le i.1.isLt.le
  let f := descendWordDirectory (atSlot n) d k 0 (he.symm ▸ dir) (forwardBlock i)
  let mirrored := atMirror n (2 ^ H)
  let reflDir : WordRayDirectory (padded mirrored 0 (d + k)) :=
    (congrArg (padded mirrored 0) he).symm ▸ rev
  let g := descendWordDirectory mirrored d k 0 reflDir (backwardBlock i)
  have hF : 0 + (forwardBlock i).val * 2 ^ d = base i + side i := by
    simp only [Nat.zero_add, forwardBlock, d, Nat.add_mul, Nat.one_mul, base, side]
  have hG : 0 + (backwardBlock i).val * 2 ^ d = mirrorBase i + side i := by
    simpa only [Nat.zero_add] using word_mirror_block_base i
  ⟨⟨hF ▸ f.out, hG ▸ g.out⟩, f.steps + g.steps + 12⟩

theorem pickWordDirectories_steps {n H : ℕ}
    (dir : WordRayDirectory (padded (atSlot n) 0 H))
    (rev : WordRayDirectory (padded (atMirror n (2 ^ H)) 0 H)) (i : CutIndex H) :
    (pickWordDirectories dir rev i).steps ≤ 24 * (H + 1) := by
  simp only [pickWordDirectories, descendWordDirectory_steps]
  omega

theorem pickWordDirectories_steps_eq {n H : ℕ} {T : Terrain (Fin n)}
    (dir : WordRayDirectory (padded (atSlot n) 0 H))
    (rev : WordRayDirectory (padded (atMirror n (2 ^ H)) 0 H))
    (real : Directory T (padded (atSlot n) 0 H))
    (realRev : Directory T.reverse (padded (atMirror n (2 ^ H)) 0 H)) (i : CutIndex H) :
    (pickWordDirectories dir rev i).steps = (pickDirectories real realRev i).steps := rfl

theorem pickWordDirectories_matches {n H : ℕ} {T : Terrain (Fin n)}
    {word : WordRayDirectory (padded (atSlot n) 0 H)}
    {wordRev : WordRayDirectory (padded (atMirror n (2 ^ H)) 0 H)}
    {real : Directory T (padded (atSlot n) 0 H)}
    {realRev : Directory T.reverse (padded (atMirror n (2 ^ H)) 0 H)}
    (hDir : word.Matches T real) (hRev : wordRev.Matches T.reverse realRev) (i : CutIndex H) :
    let picked := (pickWordDirectories word wordRev i).out
    let pickedReal := (pickDirectories real realRev i).out
    picked.forward.Matches T pickedReal.forward ∧ picked.backward.Matches T.reverse pickedReal.backward := by
  intro picked pickedReal
  let d := i.1.val
  let k := H - d
  have he : d + k = H := Nat.add_sub_of_le i.1.isLt.le
  let mirrored := atMirror n (2 ^ H)
  have hf := descendWordDirectory_matches (atSlot n) d k 0
    (wordMatches_height_cast (atSlot n) 0 he.symm hDir) (forwardBlock i)
  have hr := descendWordDirectory_matches mirrored d k 0
    (wordMatches_layout_cast (congrArg (padded mirrored 0) he).symm hRev) (backwardBlock i)
  exact ⟨wordMatches_base_cast (atSlot n) d _ hf,wordMatches_base_cast mirrored d _ hr⟩

end ConvexLean.EmptySparseWords
