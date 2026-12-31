import ConvexLean.EmptySparseWordCuts
import ConvexLean.RayHierarchyCosts

/-! Construct the flat cut family by joining integer-computed crossing arrays.
The geometric invariants are transported from the equal reference arrays. -/

namespace ConvexLean.EmptySparseWords

open Cost (Counted)
open GeometricWordSize RaySearch RayLayout DyadicCuts CutSchedule

variable {n m H : ℕ}

def readCrossingWord (d : Coordinates n) (p : Fin n) (id : Fin m → Fin n)
    (f : WordRayDirectory (padded (atSlot m) 0 H))
    (g : WordRayDirectory (padded (atMirror m (2 ^ H)) 0 H))
    (i : CutIndex H) : Counted Arrays :=
  let dirs := pickWordDirectories f g i
  let cut := crossingArraysWord d p id i dirs.out.forward dirs.out.backward
  ⟨cut.out, cut.steps + dirs.steps⟩

theorem readCrossingWord_refines {T : Terrain (Fin m)} {d : Coordinates n} {p : Fin n}
    {id : Fin m → Fin n} (h : TerrainRealizes T d false p id)
    {f : WordRayDirectory (padded (atSlot m) 0 H)}
    {g : WordRayDirectory (padded (atMirror m (2 ^ H)) 0 H)}
    {rf : RayPreprocess.Directory T (padded (atSlot m) 0 H)}
    {rg : RayPreprocess.Directory T.reverse (padded (atMirror m (2 ^ H)) 0 H)}
    (hf : f.Matches T rf) (hg : g.Matches T.reverse rg) (i : CutIndex H) :
    (readCrossingWord d p id f g i).out = (readCrossing rf rg i).out ∧
    (readCrossingWord d p id f g i).steps ≤
      1179664 * ((readCrossing rf rg i).steps + 2 * side i) := by
  obtain ⟨hF, hG⟩ := pickWordDirectories_matches hf hg i
  obtain ⟨ho, hc⟩ := crossingArraysWord_refines h i hF hG
  have hSteps := pickWordDirectories_steps_eq f g rf rg i
  have hBudget := Nat.le_mul_of_pos_left (pickDirectories rf rg i).steps (by decide : 0 < 1179664)
  simp only [readCrossingWord, readCrossing, hSteps]
  exact ⟨ho, by simp only [Nat.mul_add] at hc ⊢; omega⟩

def buildWordHierarchy (read : CutIndex H → Counted Arrays) :
    (height : ℕ) → (hHeight : height ≤ H) → Fin (2 ^ (H - height)) → Counted Hierarchy.Result
  | 0, _, _ => ⟨⟨Inside.singleton, .singleton⟩, 4⟩
  | height + 1, hHeight, i =>
    let l := buildWordHierarchy read height (by omega) (childBlock hHeight i false)
    let r := buildWordHierarchy read height (by omega) (childBlock hHeight i true)
    let raw := read ⟨⟨height, hHeight⟩, i⟩
    let cut := Extremes.install (Inside.install raw.out l.out.inner r.out.inner)
    let updated := Inside.join cut.out l.out.inner r.out.inner
    ⟨⟨updated.out, .fork cut.out l.out.cuts r.out.cuts⟩, l.steps + r.steps + raw.steps + cut.steps + updated.steps + 20⟩

theorem buildWordHierarchy_refines (word real : CutIndex H → Counted Arrays)
    (hOut : ∀ i, (word i).out = (real i).out)
    (hSteps : ∀ i, (word i).steps ≤ 1179664 * ((real i).steps + 2 * side i))
    (height : ℕ) (hh : height ≤ H) (j : Fin (2 ^ (H - height))) :
    (buildWordHierarchy word height hh j).out = (buildCrossing real height hh j).out ∧
      (buildWordHierarchy word height hh j).steps ≤
        1179664 * ((buildCrossing real height hh j).steps + 2 ^ height * height) := by
  induction height with
  | zero => simp [buildWordHierarchy, buildCrossing]
  | succ height ih =>
    let i : CutIndex H := ⟨⟨height, hh⟩, j⟩
    let lj := childBlock hh j false
    let rj := childBlock hh j true
    let wl := buildWordHierarchy word height (by omega) lj
    let wr := buildWordHierarchy word height (by omega) rj
    let rl := buildCrossing real height (by omega) lj
    let rr := buildCrossing real height (by omega) rj
    obtain ⟨hl, hlSteps⟩ : wl.out = rl.out ∧ wl.steps ≤ 1179664 * (rl.steps + 2 ^ height * height) := ih _ _
    obtain ⟨hr, hrSteps⟩ : wr.out = rr.out ∧ wr.steps ≤ 1179664 * (rr.steps + 2 ^ height * height) := ih _ _
    let cut := Extremes.install (Inside.install (real i).out rl.out.inner rr.out.inner)
    let joined := Inside.join cut.out rl.out.inner rr.out.inner
    have hl' : (buildWordHierarchy word height (by omega) (childBlock hh j false)).out =
        (buildCrossing real height (by omega) (childBlock hh j false)).out := hl
    have hr' : (buildWordHierarchy word height (by omega) (childBlock hh j true)).out =
        (buildCrossing real height (by omega) (childBlock hh j true)).out := hr
    simp only [buildWordHierarchy, buildCrossing, hl', hr', hOut]
    refine ⟨trivial, ?_⟩
    change wl.steps + wr.steps + (word i).steps + cut.steps + joined.steps + 20 ≤
      1179664 * (rl.steps + rr.steps + (real i).steps + cut.steps + joined.steps + 20 +
        2 ^ (height + 1) * (height + 1))
    have hs : (word i).steps ≤ 1179664 * ((real i).steps + 2 * 2 ^ height) := hSteps i
    have hOther : cut.steps + joined.steps + 20 ≤ 1179664 * (cut.steps + joined.steps + 20) :=
      Nat.le_mul_of_pos_left _ (by decide)
    have he : 2 ^ (height + 1) * (height + 1) = 2 * (2 ^ height * height) + 2 * 2 ^ height := by
      rw [Nat.pow_succ]
      ring
    rw [he]
    simp only [Nat.mul_add, Nat.mul_left_comm 1179664 2] at hlSteps hrSteps hs hOther ⊢
    omega

def prepareWordCrossing (d : Coordinates n) (p : Fin n) (id : Fin m → Fin n)
    (H : ℕ) : Counted Hierarchy.Prepared :=
  let dir := prepareWordDirectory d false p id (atSlot m) 0 H
  let rev := prepareWordDirectory d true p (id ∘ OrderDual.ofDual) (atMirror m (2 ^ H)) 0 H
  let built := buildWordHierarchy (readCrossingWord d p id dir.out rev.out) H le_rfl (rootBlock H)
  ⟨built.out.cuts, dir.steps + rev.steps + built.steps + 16⟩

theorem prepareWordCrossing_refines {T : Terrain (Fin m)} {d : Coordinates n} {p : Fin n}
    {id : Fin m → Fin n} (h : TerrainRealizes T d false p id) (hX : T.visibilityGraph.Capped)
    (H : ℕ) (hPad : m ≤ 2 ^ H) :
    (prepareWordCrossing d p id H).out = (prepareCrossing T H).out ∧
      (prepareWordCrossing d p id H).steps ≤ 13001000000 * ((H + 1) * 2 ^ H) := by
  let dir := prepareWordDirectory d false p id (atSlot m) 0 H
  let rev := prepareWordDirectory d true p (id ∘ OrderDual.ofDual) (atMirror m (2 ^ H)) 0 H
  let rf := RayPreprocess.prepare T (atSlot m) atSlot_ordered 0 H
  let rg := RayPreprocess.prepare T.reverse (atMirror m (2 ^ H)) atMirror_ordered 0 H
  let word := readCrossingWord d p id dir.out rev.out
  let real := readCrossing rf.out.directory rg.out.directory
  have hDir := prepareWordDirectory_matches h (atSlot m) atSlot_ordered 0 H
  have hRev := prepareWordDirectory_matches (reverse_realizes h) (atMirror m (2 ^ H)) atMirror_ordered 0 H
  have hRead (i : CutIndex H) := readCrossingWord_refines h hDir hRev i
  obtain ⟨ho, hs⟩ := buildWordHierarchy_refines word real (fun i => (hRead i).1)
    (fun i => (hRead i).2) H le_rfl (rootBlock H)
  have hc := prepareCrossing_steps T hX H hPad
  have hds := prepareWordDirectory_steps h (atSlot m) 0 H
  have hrs := prepareWordDirectory_steps (reverse_realizes h) (atMirror m (2 ^ H)) 0 H
  let mass := (H + 1) * 2 ^ H
  have hMass : 0 < mass := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide))
  have hArea : 2 ^ H * H ≤ mass := by
    rw [Nat.mul_comm (2 ^ H)]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hBound : (buildCrossing real H le_rfl (rootBlock H)).steps ≤ 11000 * mass := by
    change rf.steps + rg.steps + (buildCrossing real H le_rfl (rootBlock H)).steps + 16 ≤ _ at hc
    omega
  have hBuild := hs.trans (Nat.mul_le_mul_left _ (Nat.add_le_add hBound hArea))
  have hm : 2 ^ H * (H + 1) = mass := Nat.mul_comm _ _
  rw [hm] at hds hrs
  change dir.steps ≤ 11000024 * mass at hds
  change rev.steps ≤ 11000024 * mass at hrs
  exact ⟨congrArg Hierarchy.Result.cuts ho, by
    change dir.steps + rev.steps + (buildWordHierarchy word H le_rfl (rootBlock H)).steps + 16 ≤ _
    omega⟩

def prepareFlatWordCrossing {T : Terrain (Fin m)} {d : Coordinates n} {p : Fin n}
    {id : Fin m → Fin n} (h : TerrainRealizes T d false p id) (hX : T.visibilityGraph.Capped)
    (H : ℕ) (hPad : m ≤ 2 ^ H) : Counted (CutFamily T.visibilityGraph H) :=
  let prepared := prepareWordCrossing d p id H
  let flat := Hierarchy.flatten H prepared.out
  let spec := Hierarchy.flatCutFamily
    ((prepareWordCrossing_refines h hX H hPad).1.symm ▸ prepareCrossing_certified T hX H)
  ⟨⟨Hierarchy.flatAt flat.out, spec.side_eq, spec.models⟩, prepared.steps + flat.steps + 8⟩

theorem prepareFlatWordCrossing_refines {T : Terrain (Fin m)} {d : Coordinates n} {p : Fin n}
    {id : Fin m → Fin n} (h : TerrainRealizes T d false p id) (hX : T.visibilityGraph.Capped)
    (H : ℕ) (hPad : m ≤ 2 ^ H) :
    (prepareFlatWordCrossing h hX H hPad).out = (prepareFlatCrossing T hX H).out ∧
      (prepareFlatWordCrossing h hX H hPad).steps ≤ 13001000100 * ((H + 1) * 2 ^ H) := by
  obtain ⟨ho, hs⟩ := prepareWordCrossing_refines h hX H hPad
  have hFlat := Hierarchy.flatten_steps H (prepareWordCrossing d p id H).out
  have hp : 0 < (H + 1) * (2 : ℕ) ^ H := Nat.mul_pos (Nat.succ_pos H) (Nat.pow_pos (by decide))
  constructor
  · unfold prepareFlatWordCrossing prepareFlatCrossing
    dsimp only
    congr 1
    rw [ho]
  · change (prepareWordCrossing d p id H).steps +
      (Hierarchy.flatten H (prepareWordCrossing d p id H).out).steps + 8 ≤ _
    rw [Nat.mul_assoc] at hFlat
    omega

end ConvexLean.EmptySparseWords
