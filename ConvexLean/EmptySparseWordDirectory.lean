import ConvexLean.EmptySparseWordHull
import ConvexLean.EmptySparseWordAssembly
import ConvexLean.EmptySparseWordRay

/-! Build a complete ray directory while retaining integer-backed keys and
winner IDs. Materializing a level only traverses the directory to the requested
depth. Neither pass constructs or stores real coordinates or real slopes. -/
namespace ConvexLean.EmptySparseWords

open Cost (Counted)
open GeometricWordSize RaySearch RayOracle RayLayout

variable {n : ℕ} {V : Type*}

inductive WordRayDirectory : Layout V → Type _
  | empty : WordRayDirectory .empty
  | leaf (v : V) : WordRayDirectory (.leaf v)
  | fork {l r : Layout V} (ready : WordRayReady V) :
      WordRayDirectory l → WordRayDirectory r → WordRayDirectory (.fork l r)

def WordRayDirectory.ready {shape : Layout V} : WordRayDirectory shape → WordRayReady V
  | .empty => ⟨#[], .empty⟩
  | .leaf v => ⟨#[], .leaf v⟩
  | .fork ready _ _ => ready

structure WordRayBuilt (shape : Layout V) where
  points : List V
  keys : List (V × V)
  directory : WordRayDirectory shape

variable [LinearOrder V]

private def leftOfLast (last : Option V) (x : V) : Bool :=
  match last with
  | none => false
  | some p => decide (x ≤ p)

private def buildWordFork (d : Coordinates n) (rev : Bool) (p : Fin n) (id : V → Fin n)
    {l r : Layout V} (left : WordRayBuilt l) (right : WordRayBuilt r) :
    Counted (WordRayBuilt (.fork l r)) :=
  let points := left.points ++ right.points
  let bridge := bridgeWord d rev p id (leftOfLast left.points.getLast?) points
  let L := left.directory.ready.table
  let R := right.directory.ready.table
  let ass := assembleWordRows d rev p id L.lookup R.lookup bridge.out left.keys right.keys
  let ready : WordRayReady V := ⟨ass.out.1.toArray, .branch ass.out.2 L R⟩
  ⟨⟨points, ass.out.1, .fork ready left.directory right.directory⟩,
    bridge.steps + ass.steps + 24 * left.points.length + 8 * ass.out.1.length + 24⟩

def buildWordDirectory (d : Coordinates n) (rev : Bool) (p : Fin n) (id : V → Fin n) :
    (shape : Layout V) → Counted (WordRayBuilt shape)
  | .empty => ⟨⟨[], [], .empty⟩, 16⟩
  | .leaf v => ⟨⟨[v], [], .leaf v⟩, 16⟩
  | .fork l r =>
    let left := buildWordDirectory d rev p id l
    let right := buildWordDirectory d rev p id r
    let root := buildWordFork d rev p id left.out right.out
    ⟨root.out, left.steps + right.steps + root.steps⟩

private theorem buildWordDirectory_lengths (d : Coordinates n) (rev : Bool) (p : Fin n)
    (id : V → Fin n) (shape : Layout V) :
    let result := (buildWordDirectory d rev p id shape).out
    result.points.length ≤ shape.slots ∧ result.keys.length < shape.slots := by
  induction shape with
  | empty => simp [buildWordDirectory, Layout.slots]
  | leaf v => simp [buildWordDirectory, Layout.slots]
  | fork l r ihL ihR =>
    let left := (buildWordDirectory d rev p id l).out
    let right := (buildWordDirectory d rev p id r).out
    let bridge := bridgeWord d rev p id (leftOfLast left.points.getLast?) (left.points ++ right.points)
    have hKeys := (mergeWordKeys_bounds d rev p id left.keys right.keys bridge.out).1
    obtain ⟨hPL,hKL⟩ := ihL
    obtain ⟨hPR,hKR⟩ := ihR
    change left.points.length ≤ l.slots at hPL
    change left.keys.length < l.slots at hKL
    change right.points.length ≤ r.slots at hPR
    change right.keys.length < r.slots at hKR
    refine ⟨?_,?_⟩
    · change (left.points ++ right.points).length ≤ l.slots + r.slots
      rw [List.length_append]
      omega
    · change (mergeWordKeys d rev p id left.keys right.keys bridge.out).out.length < l.slots + r.slots
      omega

section Realization

variable {T : Terrain V} {d : Coordinates n} {rev : Bool} {p : Fin n} {id : V → Fin n}

theorem buildWordDirectory_steps (hCoords : TerrainRealizes T d rev p id) (shape : Layout V) :
    (buildWordDirectory d rev p id shape).steps ≤ 11000000 * (shape.slots * (shape.depth + 1)) := by
  induction shape with
  | empty => simp [buildWordDirectory, Layout.slots, Layout.depth]
  | leaf v => simp [buildWordDirectory, Layout.slots, Layout.depth]
  | fork l r ihL ihR =>
    let left := buildWordDirectory d rev p id l
    let right := buildWordDirectory d rev p id r
    let bridge := bridgeWord d rev p id (leftOfLast left.out.points.getLast?)
      (left.out.points ++ right.out.points)
    let ass := assembleWordRows d rev p id left.out.directory.ready.table.lookup
      right.out.directory.ready.table.lookup bridge.out left.out.keys right.out.keys
    obtain ⟨hPL,hKL⟩ := buildWordDirectory_lengths d rev p id l
    obtain ⟨hPR,hKR⟩ := buildWordDirectory_lengths d rev p id r
    change left.out.points.length ≤ l.slots at hPL
    change left.out.keys.length < l.slots at hKL
    change right.out.points.length ≤ r.slots at hPR
    change right.out.keys.length < r.slots at hKR
    have hBridge := bridgeWord_steps hCoords (leftOfLast left.out.points.getLast?)
      (left.out.points ++ right.out.points)
    change bridge.steps ≤ _ at hBridge
    rw [List.length_append] at hBridge
    have hAssembly := assembleWordRows_steps d rev p id left.out.directory.ready.table.lookup
      right.out.directory.ready.table.lookup bridge.out left.out.keys right.out.keys
    have hKeys := (mergeWordKeys_bounds d rev p id left.out.keys right.out.keys bridge.out).1
    change ass.steps ≤ _ at hAssembly
    change ass.out.1.length ≤ _ at hKeys
    have hStep : (buildWordFork d rev p id left.out right.out).steps ≤ 11000000 * (l.slots+r.slots) := by
      change bridge.steps + ass.steps + 24 * left.out.points.length + 8 * ass.out.1.length + 24 ≤ _
      omega
    let dep := max l.depth r.depth
    have hLeft : left.steps ≤ 11000000 * (l.slots * (dep+1)) :=
      ihL.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ (le_max_left ..))))
    have hRight : right.steps ≤ 11000000 * (r.slots * (dep+1)) :=
      ihR.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ (le_max_right ..))))
    change left.steps + right.steps + (buildWordFork d rev p id left.out right.out).steps ≤
      11000000 * ((l.slots + r.slots) * (dep+1+1))
    calc
      _ ≤ 11000000 * (l.slots * (dep+1)) + 11000000 * (r.slots * (dep+1)) +
          11000000 * (l.slots+r.slots) := Nat.add_le_add (Nat.add_le_add hLeft hRight) hStep
      _ = _ := by ring

structure WordReadyMatches (word : WordRayReady V) {J : Finset V} (real : RayRank.Prepared T J) : Prop where
  table : word.table.Matches real.table
  keys : word.keys.map (fun key => slope (T.pt key.1) (T.pt key.2)) = real.rootMarks

inductive WordRayDirectory.Matches (T : Terrain V) :
    {shape : Layout V} → WordRayDirectory shape → RayPreprocess.Directory T shape → Prop
  | empty {real : RayPreprocess.Ready T .empty} :
      WordReadyMatches WordRayDirectory.empty.ready real.prepared → Matches T .empty (.empty real)
  | leaf {v : V} {real : RayPreprocess.Ready T (.leaf v)} :
      WordReadyMatches (WordRayDirectory.leaf v).ready real.prepared → Matches T (.leaf v) (.leaf v real)
  | fork {l r : Layout V} {word : WordRayReady V} {real : RayPreprocess.Ready T (.fork l r)}
      {wl : WordRayDirectory l} {wr : WordRayDirectory r}
      {rl : RayPreprocess.Directory T l} {rr : RayPreprocess.Directory T r} :
      WordReadyMatches word real.prepared → Matches T wl rl → Matches T wr rr →
      Matches T (.fork word wl wr) (.fork real rl rr)

theorem WordRayDirectory.Matches.ready {shape : Layout V} {word : WordRayDirectory shape}
    {real : RayPreprocess.Directory T shape} (h : word.Matches T real) :
    WordReadyMatches word.ready real.ready.prepared := by
  cases h with
  | empty h => exact h
  | leaf h => exact h
  | fork h _ _ => exact h

private theorem realDirectory_products (T : Terrain V) (shape : Layout V) (h : shape.Ordered) :
    let real := (RayPreprocess.build T shape h).out
    real.directory.ready.prepared.table = real.table ∧
      real.directory.ready.prepared.rootMarks = real.marks.toArray := by
  cases shape <;> exact ⟨rfl, rfl⟩

omit [LinearOrder V] in
private theorem assemble_congr (left right : Table V) {b b' : Option ℝ}
    {lk rk lk' rk' : List ℝ} (hb : b = b') (hl : lk = lk') (hr : rk = rk')
    (hL : lk.Pairwise (· < ·)) (hR : rk.Pairwise (· < ·))
    (hL' : lk'.Pairwise (· < ·)) (hR' : rk'.Pairwise (· < ·)) :
    RayAssembly.assembleLinear left right b lk rk hL hR =
      RayAssembly.assembleLinear left right b' lk' rk' hL' hR' := by
  subst b'
  subst lk'
  subst rk'
  rfl

theorem buildWordDirectory_matches (hCoords : TerrainRealizes T d rev p id)
    (shape : Layout V) (hOrder : shape.Ordered) :
    let word := (buildWordDirectory d rev p id shape).out
    let real := (RayPreprocess.build T shape hOrder).out
    word.points = real.points ∧ word.keys.map (keyValue d rev p id) = real.marks ∧
      word.directory.Matches T real.directory := by
  induction shape with
  | empty => exact ⟨rfl,rfl,.empty ⟨.empty, by simp [WordRayDirectory.ready]⟩⟩
  | leaf v => exact ⟨rfl,rfl,.leaf ⟨.leaf v, by simp [WordRayDirectory.ready]⟩⟩
  | fork l r ihL ihR =>
    let value := keyValue d rev p id
    let leftWord := (buildWordDirectory d rev p id l).out
    let rightWord := (buildWordDirectory d rev p id r).out
    let leftReal := (RayPreprocess.build T l hOrder.1).out
    let rightReal := (RayPreprocess.build T r hOrder.2.1).out
    let word := (buildWordDirectory d rev p id (.fork l r)).out
    let real := (RayPreprocess.build T (.fork l r) hOrder).out
    obtain ⟨hLP,hLK,hLD⟩ := ihL hOrder.1
    obtain ⟨hRP,hRK,hRD⟩ := ihR hOrder.2.1
    change leftWord.points = leftReal.points at hLP
    change rightWord.points = rightReal.points at hRP
    change leftWord.keys.map value = leftReal.marks at hLK
    change rightWord.keys.map value = rightReal.marks at hRK
    have hLT : leftWord.directory.ready.table.Matches leftReal.table :=
      (realDirectory_products T l hOrder.1).1 ▸ hLD.ready.table
    have hRT : rightWord.directory.ready.table.Matches rightReal.table :=
      (realDirectory_products T r hOrder.2.1).1 ▸ hRD.ready.table
    let wBridge := bridgeWord d rev p id (leftOfLast leftWord.points.getLast?)
      (leftWord.points ++ rightWord.points)
    let rBridge := RayHull.computeBridgeBy T (leftOfLast leftReal.points.getLast?)
      (leftReal.points ++ rightReal.points)
    have hBridge : wBridge.out.map value = rBridge.out := by
      have h := bridgeWord_refines hCoords (leftOfLast leftWord.points.getLast?)
        (leftWord.points ++ rightWord.points)
      change wBridge.out.map value = _ at h
      rw [hLP,hRP] at h
      exact h
    let wRows := assembleWordRows d rev p id leftWord.directory.ready.table.lookup
      rightWord.directory.ready.table.lookup wBridge.out leftWord.keys rightWord.keys
    let rRows := RayAssembly.assembleLinear leftReal.table rightReal.table rBridge.out
      leftReal.marks rightReal.marks leftReal.marks_sorted rightReal.marks_sorted
    have hLeftSorted : (leftWord.keys.map value).Pairwise (· < ·) := hLK.symm ▸ leftReal.marks_sorted
    have hRightSorted : (rightWord.keys.map value).Pairwise (· < ·) := hRK.symm ▸ rightReal.marks_sorted
    have hRealRows : RayAssembly.assembleLinear leftReal.table rightReal.table (wBridge.out.map value)
        (leftWord.keys.map value) (rightWord.keys.map value) hLeftSorted hRightSorted = rRows :=
      assemble_congr leftReal.table rightReal.table hBridge hLK hRK hLeftSorted hRightSorted
        leftReal.marks_sorted rightReal.marks_sorted
    have hRows := assembleWordRows_refines d rev p id leftReal.table rightReal.table wBridge.out
      leftWord.keys rightWord.keys hLeftSorted hRightSorted
    have hLRead : leftWord.directory.ready.table.lookup = leftReal.table.lookup := funext hLT.lookup
    have hRRead : rightWord.directory.ready.table.lookup = rightReal.table.lookup := funext hRT.lookup
    have hRows' : wRows.out.1.map value = rRows.out.1 ∧ rRows.out.2 =
        .branch rRows.out.2.marks wRows.out.2 leftReal.table rightReal.table := by
      unfold wRows
      rw [hLRead,hRRead]
      change (_ = (RayAssembly.assembleLinear leftReal.table rightReal.table (wBridge.out.map value)
        (leftWord.keys.map value) (rightWord.keys.map value) hLeftSorted hRightSorted).out.1 ∧ _) at hRows
      rwa [hRealRows] at hRows
    refine ⟨?_, ?_, ?_⟩
    · change leftWord.points ++ rightWord.points = leftReal.points ++ rightReal.points
      rw [hLP,hRP]
    · exact hRows'.1
    · change word.directory.Matches T real.directory
      have hwDir : word.directory = .fork word.directory.ready leftWord.directory rightWord.directory := rfl
      have hrDir : real.directory = .fork real.directory.ready leftReal.directory rightReal.directory := rfl
      rw [hwDir,hrDir]
      apply WordRayDirectory.Matches.fork _ hLD hRD
      refine ⟨?_,?_⟩
      · change (WordRayTable.branch wRows.out.2 leftWord.directory.ready.table
          rightWord.directory.ready.table).Matches rRows.out.2
        rw [hRows'.2]
        exact .branch _ hLT hRT
      · have hDecoded : (fun key : V × V => slope (T.pt key.1) (T.pt key.2)) = value := by
          funext key
          exact (keyValue_eq_slope hCoords key).symm
        rw [hDecoded]
        change wRows.out.1.toArray.map value = rRows.out.1.toArray
        rw [List.map_toArray, hRows'.1]

end Realization

def prepareWordDirectory (d : Coordinates n) (rev : Bool) (p : Fin n) (id : V → Fin n)
    (atSlot : ℕ → Option V) (base height : ℕ) :
    Counted (WordRayDirectory (padded atSlot base height)) :=
  let shape := RayPreprocess.makeLayout atSlot base height
  let eq := RayPreprocess.makeLayout_out atSlot base height
  let prep := buildWordDirectory d rev p id shape.out
  ⟨eq ▸ prep.out.directory, shape.steps + prep.steps⟩

theorem prepareWordDirectory_steps {T : Terrain V} {d : Coordinates n} {rev : Bool} {p : Fin n}
    {id : V → Fin n} (hCoords : TerrainRealizes T d rev p id)
    (atSlot : ℕ → Option V) (base height : ℕ) :
    (prepareWordDirectory d rev p id atSlot base height).steps ≤
      11000024 * (2 ^ height * (height + 1)) := by
  have hMake := RayPreprocess.makeLayout_steps atSlot base height
  have hBuild := buildWordDirectory_steps hCoords (RayPreprocess.makeLayout atSlot base height).out
  have hBound : 2 ^ height ≤ 2 ^ height * (height + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hSlots : (RayPreprocess.makeLayout atSlot base height).out.slots = 2 ^ height := by
    rw [RayPreprocess.makeLayout_out, padded_slots]
  have hDepth : (RayPreprocess.makeLayout atSlot base height).out.depth = height := by
    rw [RayPreprocess.makeLayout_out, padded_depth]
  rw [hSlots,hDepth] at hBuild
  simp only [prepareWordDirectory]
  omega

private theorem directoryMatches_cast {T : Terrain V} {shape target : Layout V} (he : shape = target)
    {word : WordRayDirectory shape} {real : RayPreprocess.Built T shape} (hm : word.Matches T real.directory) :
    (he ▸ word).Matches T (he ▸ real).directory := by
  subst target
  exact hm

theorem prepareWordDirectory_matches {T : Terrain V} {d : Coordinates n} {rev : Bool} {p : Fin n}
    {id : V → Fin n} (hCoords : TerrainRealizes T d rev p id) (atSlot : ℕ → Option V)
    (hSlot : ∀ {i j u v}, i < j → atSlot i = some u → atSlot j = some v → u < v)
    (base height : ℕ) :
    (prepareWordDirectory d rev p id atSlot base height).out.Matches T
      (RayPreprocess.prepare T atSlot hSlot base height).out.directory := by
  let shape := (RayPreprocess.makeLayout atSlot base height).out
  have he : shape = padded atSlot base height := RayPreprocess.makeLayout_out atSlot base height
  have ho := padded_ordered atSlot hSlot base height
  change (he ▸ (buildWordDirectory d rev p id shape).out.directory).Matches T
    (he ▸ (RayPreprocess.build T shape (he.symm ▸ ho)).out).directory
  exact directoryMatches_cast he (buildWordDirectory_matches hCoords shape (he.symm ▸ ho)).2.2

def gatherWordDirectory (atSlot : ℕ → Option V) (d : ℕ) :
    (k base : ℕ) → WordRayDirectory (padded atSlot base (d+k)) → List (WordRayReady V) →
      Counted (List (WordRayReady V))
  | 0, _, dir, acc => ⟨dir.ready :: acc, 12⟩
  | k+1, base, .fork _ left right, acc =>
    let r := gatherWordDirectory atSlot d k (base + 2 ^ (d + k)) right acc
    let l := gatherWordDirectory atSlot d k base left r.out
    ⟨l.out, l.steps + r.steps + 12⟩

omit [LinearOrder V] in
theorem gatherWordDirectory_steps (atSlot : ℕ → Option V) (d k base : ℕ)
    (dir : WordRayDirectory (padded atSlot base (d+k))) (acc : List (WordRayReady V)) :
    (gatherWordDirectory atSlot d k base dir acc).steps ≤ 24 * 2 ^ k - 12 := by
  induction k generalizing base acc with
  | zero => simp [gatherWordDirectory]
  | succ k ih =>
    cases dir with
    | fork a l r =>
      let r' := gatherWordDirectory atSlot d k (base + 2 ^ (d + k)) r acc
      have hr := ih (base + 2 ^ (d + k)) r acc
      have hl := ih base l r'.out
      have hPos : 0 < (2 : ℕ) ^ k := Nat.pow_pos (by decide)
      simp only [Nat.pow_succ]
      change (gatherWordDirectory atSlot d k base l r'.out).steps + r'.steps + 12 ≤ _
      change r'.steps ≤ 24 * 2 ^ k - 12 at hr
      omega

theorem gatherWordDirectory_matches {T : Terrain V} (atSlot : ℕ → Option V) (d k base : ℕ)
    {word : WordRayDirectory (padded atSlot base (d+k))}
    {real : RayPreprocess.Directory T (padded atSlot base (d+k))} (hm : word.Matches T real)
    {wacc : List (WordRayReady V)} {racc : List (RayPreprocess.LevelEntry T d)}
    (hAcc : List.Forall₂ (fun w r => WordReadyMatches w r.block.prepared) wacc racc) :
    List.Forall₂ (fun w r => WordReadyMatches w r.block.prepared)
      (gatherWordDirectory atSlot d k base word wacc).out
      (RayPreprocess.gather atSlot d k base real racc).out := by
  induction k generalizing base wacc racc with
  | zero => exact .cons hm.ready hAcc
  | succ k ih =>
    cases word with
    | fork root left right =>
      cases hm with
      | fork _ hl hr => exact ih base hl (ih (base + 2 ^ (d+k)) hr hAcc)

end ConvexLean.EmptySparseWords
