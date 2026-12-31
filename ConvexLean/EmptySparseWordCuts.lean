import ConvexLean.EmptySparseWordCutDirectory
import ConvexLean.EmptySparseWordForward
import ConvexLean.RayCutArrays

/-! Execute both directional scans of a cut using the word directory,
then assemble the two crossing arrays. -/

namespace ConvexLean.EmptySparseWords

open Cost (Counted)
open GeometricWordSize RaySearch RayLayout DyadicCuts CutSchedule

variable {n : ℕ} {V : Type*} [LinearOrder V]
variable {T : Terrain V} {d : Coordinates n} {rev : Bool} {p : Fin n} {id : V → Fin n}

def cutBatchWord (d : Coordinates n) (rev : Bool) (p : Fin n) (id : V → Fin n)
    (atSlot : ℕ → Option V) (depth k base : ℕ) (dir : WordRayDirectory (padded atSlot base (depth + k)))
    (jobs : List (Job V)) : Counted (Option (List V)) :=
  let blocks := gatherWordDirectory atSlot depth k base dir []
  let result := batchWord d rev p id jobs blocks.out
  ⟨result.out, blocks.steps + 4 * blocks.out.length + result.steps + 28 * jobs.length + 4⟩

theorem cutBatchWord_refines (h : TerrainRealizes T d rev p id)
    (atSlot : ℕ → Option V) (depth k base : ℕ)
    {word : WordRayDirectory (padded atSlot base (depth + k))}
    {real : RayPreprocess.Directory T (padded atSlot base (depth + k))}
    (hDir : word.Matches T real) (jobs : List (Job V)) :
    (cutBatchWord d rev p id atSlot depth k base word jobs).out =
      (runCutBatch atSlot depth k base real jobs).out ∧
    (cutBatchWord d rev p id atSlot depth k base word jobs).steps ≤
      1179664 * (runCutBatch atSlot depth k base real jobs).steps := by
  let W := gatherWordDirectory atSlot depth k base word []
  let R := RayPreprocess.gather atSlot depth k base real []
  have hr : List.Forall₂ (WordBlockMatches T depth) W.out R.out := by
    apply (gatherWordDirectory_matches atSlot depth k base hDir List.Forall₂.nil).imp
    intro w e he
    exact ⟨he.table, he.keys⟩
  have ho := (batchWord_verified h depth jobs hr).1
  have hc := batchWord_steps_ref h depth jobs hr
  have hGather : W.steps = R.steps :=
    gatherWordDirectory_steps_eq atSlot depth k base hDir [] []
  have hLength : W.out.length = R.out.length := hr.length_eq
  let wordBatch := batchWord d rev p id jobs W.out
  let realBatch := RayBatch.charged (RayRank.queuedProbe T) (jobs.map (fun job => job.ray T))
    (R.out.map RayPreprocess.LevelEntry.block)
  change wordBatch.steps ≤ 1179664 * realBatch.steps at hc
  change wordBatch.out = realBatch.out ∧
    W.steps + 4 * W.out.length + wordBatch.steps + 28 * jobs.length + 4 ≤
      1179664 * (R.steps + 4 * R.out.length + realBatch.steps + 28 * jobs.length + 4)
  rw [hGather, hLength]
  exact ⟨ho, by simp only [Nat.mul_add]; omega⟩

theorem runForwardWord_onDirectory (h : TerrainRealizes T d rev p id)
    (atSlot : ℕ → Option V) (base height : ℕ)
    {word : WordRayDirectory (padded atSlot base height)}
    {real : RayPreprocess.Directory T (padded atSlot base height)}
    (hDir : word.Matches T real) (pos : V → ℕ) (left right : List V) (inRight : V → Bool) :
    let run dep k jobs := if he : dep + k = height then
      cutBatchWord d rev p id atSlot dep k base (he.symm ▸ word) jobs else ⟨none, 4⟩
    (runForwardWord d rev p id run height pos left right inRight).out =
      (runForward atSlot base height real pos left right inRight).out ∧
    (runForwardWord d rev p id run height pos left right inRight).steps ≤
      1179664 * ((runForward atSlot base height real pos left right inRight).steps + right.length) := by
  dsimp only
  apply runForwardWord_refines h _ atSlot base height real 1179664 (by decide) _ pos left right inRight
  intro dep k he jobs
  simp only [he, dite_eq_left]
  apply cutBatchWord_refines h
  cases he
  exact hDir

def forwardCutWord {m H : ℕ} (d : Coordinates n) (p : Fin n) (id : Fin m → Fin n)
    (i : CutIndex H) (dir : WordRayDirectory (padded (atSlot m) (base i + side i) i.1.val)) :
    Counted (List (Fin m × Fin m)) :=
  let run dep k jobs := if he : dep + k = i.1.val then
    cutBatchWord d false p id (atSlot m) dep k (base i + side i) (he.symm ▸ dir) jobs else ⟨none, 4⟩
  runForwardWord d false p id run i.1.val (fun v => v.val - base i)
    (slotRange (atSlot m) (base i) (side i)) (slotRange (atSlot m) (base i + side i) (side i)) (rightTest i)

def backwardCutWord {m H : ℕ} (d : Coordinates n) (p : Fin n) (id : Fin m → Fin n)
    (i : CutIndex H)
    (dir : WordRayDirectory (padded (atMirror m (2 ^ H)) (mirrorBase i + side i) i.1.val)) :
    Counted (List ((Fin m)ᵒᵈ × (Fin m)ᵒᵈ)) :=
  let run dep k jobs := if he : dep + k = i.1.val then
    cutBatchWord d true p (id ∘ OrderDual.ofDual) (atMirror m (2 ^ H)) dep k
      (mirrorBase i + side i) (he.symm ▸ dir) jobs else ⟨none, 4⟩
  runForwardWord d true p (id ∘ OrderDual.ofDual) run i.1.val (mirrorPos i)
    (slotRange (atMirror m (2 ^ H)) (mirrorBase i) (side i))
    (slotRange (atMirror m (2 ^ H)) (mirrorBase i + side i) (side i)) (mirrorTest i)

def crossingArraysWord {m H : ℕ} (d : Coordinates n) (p : Fin n) (id : Fin m → Fin n)
    (i : CutIndex H)
    (fd : WordRayDirectory (padded (atSlot m) (base i + side i) i.1.val))
    (gd : WordRayDirectory (padded (atMirror m (2 ^ H)) (mirrorBase i + side i) i.1.val)) :
    Counted Arrays :=
  let f := forwardCutWord d p id i fd
  let g := backwardCutWord d p id i gd
  let forward := recordTable (side i) (localRecords (base i) (base i + side i) f.out)
  let backward := recordTable (side i)
    (localRecords (base i + side i) (base i) (g.out.map fun a => (OrderDual.ofDual a.1, OrderDual.ofDual a.2)))
  ⟨⟨side i, forward.out, backward.out, #[], #[], #[], #[]⟩,
    f.steps + g.steps + forward.steps + backward.steps + 12 * f.out.length + 12 * g.out.length + 16⟩

theorem crossingArraysWord_refines {m H : ℕ} {T : Terrain (Fin m)} {id : Fin m → Fin n}
    (h : TerrainRealizes T d false p id) (i : CutIndex H)
    {fd : WordRayDirectory (padded (atSlot m) (base i + side i) i.1.val)}
    {gd : WordRayDirectory (padded (atMirror m (2 ^ H)) (mirrorBase i + side i) i.1.val)}
    {rf : RayPreprocess.Directory T (padded (atSlot m) (base i + side i) i.1.val)}
    {rg : RayPreprocess.Directory T.reverse (padded (atMirror m (2 ^ H)) (mirrorBase i + side i) i.1.val)}
    (hf : fd.Matches T rf) (hg : gd.Matches T.reverse rg) :
    (crossingArraysWord d p id i fd gd).out = (crossingArrays i rf rg).out ∧
    (crossingArraysWord d p id i fd gd).steps ≤
      1179664 * ((crossingArrays i rf rg).steps + 2 * side i) := by
  have hF := runForwardWord_onDirectory h _ _ _ hf (fun v => v.val - base i)
    (slotRange (atSlot m) (base i) (side i))
    (slotRange (atSlot m) (base i + side i) (side i)) (rightTest i)
  have hG := runForwardWord_onDirectory (reverse_realizes h) _ _ _ hg (mirrorPos i)
    (slotRange (atMirror m (2 ^ H)) (mirrorBase i) (side i))
    (slotRange (atMirror m (2 ^ H)) (mirrorBase i + side i) (side i)) (mirrorTest i)
  let wf := forwardCutWord d p id i fd
  let wg := backwardCutWord d p id i gd
  let f := forwardCut i rf
  let g := backwardCut i rg
  obtain ⟨hFO, hFS⟩ : wf.out = f.out ∧
      wf.steps ≤ 1179664 * (f.steps + (slotRange (atSlot m) (base i + side i) (side i)).length) := hF
  obtain ⟨hGO, hGS⟩ : wg.out = g.out ∧
      wg.steps ≤ 1179664 *
        (g.steps + (slotRange (atMirror m (2 ^ H)) (mirrorBase i + side i) (side i)).length) := hG
  have hWF := hFS.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (slotRange_length _ _ _) f.steps))
  have hWG := hGS.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (slotRange_length _ _ _) g.steps))
  let fr := recordTable (side i) (localRecords (base i) (base i + side i) f.out)
  let gr := recordTable (side i)
    (localRecords (base i + side i) (base i) (g.out.map fun a => (OrderDual.ofDual a.1, OrderDual.ofDual a.2)))
  let extra := fr.steps + gr.steps + 12 * f.out.length + 12 * g.out.length + 16
  have he : extra ≤ 1179664 * extra := Nat.le_mul_of_pos_left _ (by decide)
  simp only [crossingArraysWord, crossingArrays, ← show wf = forwardCutWord d p id i fd from rfl,
    ← show wg = backwardCutWord d p id i gd from rfl, hFO, hGO]
  constructor
  · rfl
  · change wf.steps + wg.steps + fr.steps + gr.steps + 12 * f.out.length + 12 * g.out.length + 16 ≤
      1179664 * (f.steps + g.steps + fr.steps + gr.steps + 12 * f.out.length + 12 * g.out.length + 16 + 2 * side i)
    simp only [extra, Nat.mul_add] at he hWF hWG ⊢
    omega

end ConvexLean.EmptySparseWords
