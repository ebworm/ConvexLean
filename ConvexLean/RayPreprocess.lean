import ConvexLean.RayLayout
import ConvexLean.RayHull
import ConvexLean.RayAssembly

/-! Bottom-up preparation using a linear supporting-bridge scan and linear
    merging of the ordered child rank tables. -/
noncomputable section
namespace ConvexLean.RayPreprocess

open RaySearch RayOracle RayRank RayLayout
variable {V : Type*} [LinearOrder V]

structure Ready (T : Terrain V) (shape : Layout V) where
  prepared : Prepared T shape.vertices
  marks_lt : prepared.rootMarks.size < shape.slots
  depth_eq : prepared.table.depth = shape.depth

inductive Directory (T : Terrain V) : Layout V → Type _
  | empty : Ready T .empty → Directory T .empty
  | leaf (v : V) : Ready T (.leaf v) → Directory T (.leaf v)
  | fork {l r : Layout V} : Ready T (.fork l r) → Directory T l → Directory T r → Directory T (.fork l r)

def Directory.ready {T : Terrain V} {shape : Layout V} : Directory T shape → Ready T shape
  | .empty a | .leaf _ a | .fork a _ _ => a

structure Built (T : Terrain V) (shape : Layout V) extends RayLayout.Built T shape where
  points : List V
  points_sorted : points.Pairwise (· < ·)
  points_set : points.toFinset = shape.vertices
  points_size : points.length ≤ shape.slots
  marks : List ℝ
  marks_sorted : marks.Pairwise (· < ·)
  marks_set : marks.toFinset = table.marks
  directory : Directory T shape

private theorem marks_toArray_eq (xs : List ℝ) (s : Finset ℝ) (hs : xs.toFinset = s)
    (hp : xs.Pairwise (· < ·)) : xs.toArray = sortedMarks s := by
  unfold sortedMarks
  congr 1
  apply List.Perm.eq_of_pairwise (le := (· ≤ ·))
  · intro a b _ _ hab hba
    exact le_antisymm hab hba
  · exact hp.imp fun h => h.le
  · exact s.pairwise_sort (· ≤ ·)
  · apply List.perm_of_nodup_nodup_toFinset_eq
    · exact hp.imp fun h => h.ne
    · exact s.sort_nodup _
    · rwa [Finset.sort_toFinset]

private def leftOf (last : Option V) (x : V) : Bool :=
  match last with
  | none => false
  | some p => decide (x ≤ p)

private theorem leftOf_spec {ls rs : List V} (ho : ls.Pairwise (· < ·))
    (hs : ∀ x ∈ ls, ∀ y ∈ rs, x < y) {v : V} (hv : v ∈ ls ++ rs) :
    leftOf ls.getLast? v = true ↔ v ∈ ls := by
  cases hLast : ls.getLast? with
  | none => simp [List.getLast?_eq_none_iff.mp hLast, leftOf]
  | some p =>
    obtain ⟨pre, h⟩ := List.getLast?_eq_some_iff.mp hLast
    have hp : p ∈ ls := by rw [h]; simp
    simp only [leftOf, decide_eq_true_eq]
    constructor
    · intro hV
      exact (List.mem_append.mp hv).resolve_right (fun hr => (hs p hp v hr).not_ge hV)
    · intro hV
      rw [h] at hV ho
      rcases List.mem_append.mp hV with hPre | hSingle
      · exact ((List.pairwise_append.mp ho).2.2 v hPre p (by simp)).le
      · exact (List.mem_singleton.mp hSingle).le

private def fork (T : Terrain V) {left right : Layout V} (l : Built T left) (r : Built T right)
    (hSep : ∀ a ∈ left.vertices, ∀ b ∈ right.vertices, a < b) :
    Cost.Counted (Built T (.fork left right)) := by
  let points := l.points ++ r.points
  have hPL : ∀ a ∈ l.points, ∀ b ∈ r.points, a < b := by
    intro a ha b hb
    exact hSep a (l.points_set ▸ List.mem_toFinset.mpr ha) b (r.points_set ▸ List.mem_toFinset.mpr hb)
  have hPoints : points.Pairwise (· < ·) := List.pairwise_append.mpr ⟨l.points_sorted, r.points_sorted, hPL⟩
  have hVerts : points.toFinset = left.vertices ∪ right.vertices := by
    rw [List.toFinset_append, l.points_set, r.points_set]
  have hSep' : ∀ a ∈ l.table.vertices, ∀ b ∈ r.table.vertices, a < b := by
    rw [l.vertices_eq, r.vertices_eq]
    exact hSep
  let bridge := RayHull.computeBridgeBy T (leftOf l.points.getLast?) points
  have hBridge : BridgeOK T l.table.vertices r.table.vertices bridge.out := by
    rw [l.vertices_eq, r.vertices_eq]
    refine RayHull.computeBridgeBy_correct T _ _ points _ hPoints hVerts hSep (fun x hx => ?_)
    rw [← l.points_set, List.mem_toFinset]
    exact leftOf_spec l.points_sorted hPL hx
  let refs := RayAssembly.assembleLinear l.table r.table bridge.out l.marks r.marks l.marks_sorted r.marks_sorted
  have hRefs := RayAssembly.assembleLinear_valid T l.table r.table bridge.out l.marks r.marks
    l.marks_sorted r.marks_sorted l.marks_set r.marks_set l.valid r.valid hSep' hBridge
  have hLK : l.marks.length = l.table.marks.card := by
    rw [← l.marks_set, List.toFinset_card_of_nodup (l.marks_sorted.imp fun h => h.ne)]
  have hRK : r.marks.length = r.table.marks.card := by
    rw [← r.marks_set, List.toFinset_card_of_nodup (r.marks_sorted.imp fun h => h.ne)]
  have hBounds : refs.out.2.marks.card < (Layout.fork left right).slots := by
    rw [← hRefs.2.1, List.toFinset_card_of_nodup (hRefs.1.imp fun h => h.ne)]
    have hLen := (RayAssembly.mergeKeys_spec l.marks r.marks bridge.out l.marks_sorted r.marks_sorted).2.2.1
    have hL := l.marks_lt_slots
    have hR := r.marks_lt_slots
    change (RayAssembly.mergeKeys l.marks r.marks bridge.out).out.length < left.slots + right.slots
    omega
  have hDepth : refs.out.2.depth = (Layout.fork left right).depth := by
    change max l.table.depth r.table.depth + 1 = _
    rw [l.depth_eq, r.depth_eq]
    rfl
  have hVertices : refs.out.2.vertices = (Layout.fork left right).vertices := by
    change l.table.vertices ∪ r.table.vertices = _
    rw [l.vertices_eq, r.vertices_eq]
    rfl
  have hPointsSize : points.length ≤ (Layout.fork left right).slots := by
    simp only [points, List.length_append, Layout.slots]
    exact Nat.add_le_add l.points_size r.points_size
  let prep : Ready T (.fork left right) :=
    ⟨⟨refs.out.2, refs.out.1.toArray, hVertices, hRefs.2.2,
      marks_toArray_eq refs.out.1 _ hRefs.2.1 hRefs.1⟩, by
        rw [List.size_toArray, ← List.toFinset_card_of_nodup (hRefs.1.imp (fun h => h.ne)), hRefs.2.1]
        exact hBounds, hDepth⟩
  exact ⟨⟨⟨refs.out.2, hVertices, hDepth, hRefs.2.2, hBounds⟩, points, hPoints, hVerts, hPointsSize,
      refs.out.1, hRefs.1, hRefs.2.1, .fork prep l.directory r.directory⟩,
    bridge.steps + refs.steps + 8 * l.points.length + 4 * refs.out.1.length + 24⟩

private theorem fork_steps (T : Terrain V) {left right : Layout V} (l : Built T left) (r : Built T right)
    (hSep : ∀ a ∈ left.vertices, ∀ b ∈ right.vertices, a < b) :
    (fork T l r hSep).steps ≤ 224 * (left.slots + right.slots) := by
  let bridge := RayHull.computeBridgeBy T (leftOf l.points.getLast?) (l.points ++ r.points)
  have hb := RayHull.computeBridgeBy_steps T (leftOf l.points.getLast?) (l.points ++ r.points)
  have hr := RayAssembly.assembleLinear_steps l.table r.table bridge.out l.marks r.marks
    l.marks_sorted r.marks_sorted
  have hLK : l.marks.length = l.table.marks.card := by
    rw [← l.marks_set, List.toFinset_card_of_nodup (l.marks_sorted.imp fun h => h.ne)]
  have hRK : r.marks.length = r.table.marks.card := by
    rw [← r.marks_set, List.toFinset_card_of_nodup (r.marks_sorted.imp fun h => h.ne)]
  simp only [List.length_append] at hb
  have hMarks := (RayAssembly.mergeKeys_spec l.marks r.marks bridge.out l.marks_sorted r.marks_sorted).2.2.1
  change bridge.steps + (RayAssembly.assembleLinear l.table r.table bridge.out l.marks r.marks
    l.marks_sorted r.marks_sorted).steps + 8 * l.points.length +
    4 * (RayAssembly.mergeKeys l.marks r.marks bridge.out).out.length + 24 ≤ _
  exact (by
    have hL := l.marks_lt_slots
    have hR := r.marks_lt_slots
    have hpL := l.points_size
    have hpR := r.points_size
    change bridge.steps ≤ 44 * (l.points.length + r.points.length) + 20 at hb
    omega)

def build (T : Terrain V) : (shape : Layout V) → shape.Ordered → Cost.Counted (Built T shape)
  | .empty, _ => ⟨⟨⟨.empty, rfl, rfl, trivial, by simp [Table.marks, Layout.slots]⟩,
    [], by simp, by rfl, by simp [Layout.slots], [], by simp, rfl,
    .empty ⟨⟨.empty, #[], rfl, trivial, by simp [sortedMarks, Table.marks]⟩,
      by simp [Layout.slots], rfl⟩⟩, 16⟩
  | .leaf v, _ => ⟨⟨⟨.leaf v, rfl, rfl, trivial, by simp [Table.marks, Layout.slots]⟩,
    [v], by simp, by simp [Layout.vertices], by simp [Layout.slots], [], by simp, rfl,
    .leaf v ⟨⟨.leaf v, #[], rfl, trivial, by simp [sortedMarks, Table.marks]⟩,
      by simp [Layout.slots], rfl⟩⟩, 16⟩
  | .fork left right, h =>
    let l := build T left h.1
    let r := build T right h.2.1
    let ans := fork T l.out r.out h.2.2
    ⟨ans.out, l.steps + r.steps + ans.steps⟩

/-- A stored event is copied from a child or is the secant of the new bridge.
    In particular an event does not depend on arithmetic on child events. -/
theorem build_marks_are_slopes (T : Terrain V) (shape : Layout V) (h : shape.Ordered)
    (m : ℝ) (hm : m ∈ (build T shape h).out.marks) : ∃ a b, m = slope (T.pt a) (T.pt b) := by
  induction shape with
  | empty => exact (List.not_mem_nil hm).elim
  | leaf v => exact (List.not_mem_nil hm).elim
  | fork left right ihL ihR =>
    let l := (build T left h.1).out
    let r := (build T right h.2.1).out
    let bridge := RayHull.computeBridgeBy T (leftOf l.points.getLast?) (l.points ++ r.points)
    change m ∈ (RayAssembly.mergeKeys l.marks r.marks bridge.out).out at hm
    have hMem := List.mem_toFinset.mpr hm
    rw [(RayAssembly.mergeKeys_spec l.marks r.marks bridge.out l.marks_sorted r.marks_sorted).2.1] at hMem
    rcases Finset.mem_union.mp hMem with hChild | hBridge
    · rcases Finset.mem_union.mp hChild with hLeft | hRight
      · exact ihL h.1 (List.mem_toFinset.mp hLeft)
      · exact ihR h.2.1 (List.mem_toFinset.mp hRight)
    · have he : bridge.out = some m := Option.mem_toList.mp (List.mem_toFinset.mp hBridge)
      unfold RayHull.computeBridgeBy at he
      obtain ⟨⟨a,b⟩,_,hM⟩ := Option.map_eq_some_iff.mp he
      exact ⟨a,b,hM.symm⟩

def Ready.SecantKeys {T : Terrain V} {shape : Layout V} (r : Ready T shape) : Prop :=
  ∀ beta ∈ r.prepared.rootMarks.toList, ∃ a b, beta = slope (T.pt a) (T.pt b)

def Directory.SecantKeys {T : Terrain V} : {shape : Layout V} → Directory T shape → Prop
  | _, .empty root | _, .leaf _ root => root.SecantKeys
  | _, .fork root l r => root.SecantKeys ∧ l.SecantKeys ∧ r.SecantKeys

private theorem build_ready_keys (T : Terrain V) (shape : Layout V) (h : shape.Ordered) :
    (build T shape h).out.directory.ready.SecantKeys := by
  intro beta hBeta
  have hKeys : (build T shape h).out.directory.ready.prepared.rootMarks = (build T shape h).out.marks.toArray := by
    cases shape <;> rfl
  rw [hKeys,List.toList_toArray] at hBeta
  exact build_marks_are_slopes T shape h beta hBeta

theorem build_directory_keys (T : Terrain V) (shape : Layout V) (h : shape.Ordered) :
    (build T shape h).out.directory.SecantKeys := by
  induction shape with
  | empty => exact build_ready_keys T .empty h
  | leaf v => exact build_ready_keys T (.leaf v) h
  | fork l r ihL ihR => exact ⟨build_ready_keys T (.fork l r) h,ihL h.1,ihR h.2.1⟩

theorem build_steps (T : Terrain V) (shape : Layout V) (h : shape.Ordered) :
    (build T shape h).steps ≤ 224 * (shape.slots * (shape.depth + 1)) := by
  induction shape with
  | empty => simp [build, Layout.slots, Layout.depth]
  | leaf v => simp [build, Layout.slots, Layout.depth]
  | fork left right ihL ihR =>
    let l := build T left h.1
    let r := build T right h.2.1
    let d := max left.depth right.depth
    have hl := (ihL h.1).trans (Nat.mul_le_mul_left 224 (Nat.mul_le_mul_left left.slots
      (Nat.succ_le_succ (Nat.le_max_left left.depth right.depth))))
    have hr := (ihR h.2.1).trans (Nat.mul_le_mul_left 224 (Nat.mul_le_mul_left right.slots
      (Nat.succ_le_succ (Nat.le_max_right left.depth right.depth))))
    change l.steps + r.steps + (fork T l.out r.out h.2.2).steps ≤
      224 * ((left.slots + right.slots) * (d + 1 + 1))
    calc
      _ ≤ 224 * (left.slots * (d + 1)) + 224 * (right.slots * (d + 1)) +
          224 * (left.slots + right.slots) := Nat.add_le_add (Nat.add_le_add hl hr) (fork_steps T l.out r.out h.2.2)
      _ = _ := by ring

structure LevelEntry (T : Terrain V) (depth : ℕ) where
  block : QueuedBlock T
  marks_lt : block.prepared.rootMarks.size < 2 ^ depth
  depth_eq : block.prepared.table.depth = depth

private def readyEntry {T : Terrain V} {atSlot : ℕ → Option V} {base d : ℕ}
    (a : Ready T (padded atSlot base d)) : LevelEntry T d :=
  ⟨⟨_, a.prepared⟩, a.marks_lt.trans_eq (padded_slots atSlot base d),
    a.depth_eq.trans (padded_depth atSlot base d)⟩

/-- Gather the nodes at a chosen depth from the existing directory. An
    accumulator adds each visited leaf in constant time. -/
def gather {T : Terrain V} (atSlot : ℕ → Option V) (d : ℕ) :
    (k base : ℕ) → Directory T (padded atSlot base (d + k)) → List (LevelEntry T d) →
      Cost.Counted (List (LevelEntry T d))
  | 0, _, dir, acc => ⟨readyEntry dir.ready :: acc, 12⟩
  | k+1, base, .fork _ left right, acc =>
    let r := gather atSlot d k (base + 2 ^ (d + k)) right acc
    let l := gather atSlot d k base left r.out
    ⟨l.out, l.steps + r.steps + 12⟩

theorem gather_steps {T : Terrain V} (atSlot : ℕ → Option V) (d k base : ℕ)
    (dir : Directory T (padded atSlot base (d + k))) (acc : List (LevelEntry T d)) :
    (gather atSlot d k base dir acc).steps ≤ 24 * 2 ^ k - 12 := by
  induction k generalizing base acc with
  | zero => simp [gather]
  | succ k ih =>
    cases dir with
    | fork a l r =>
      let r' := gather atSlot d k (base + 2 ^ (d + k)) r acc
      have hr := ih (base + 2 ^ (d + k)) r acc
      have hl := ih base l r'.out
      have hPos : 0 < (2 : ℕ) ^ k := Nat.pow_pos (by decide)
      simp only [gather, Nat.pow_succ]
      change (gather atSlot d k base l r'.out).steps + r'.steps + 12 ≤ _
      change r'.steps ≤ 24 * 2 ^ k - 12 at hr
      omega

private def LevelEntry.members {T : Terrain V} {d : ℕ} (entry : LevelEntry T d) : Finset V :=
  entry.block.members

theorem gather_members {T : Terrain V} (atSlot : ℕ → Option V) (d k base : ℕ)
    (dir : Directory T (padded atSlot base (d + k))) (acc : List (LevelEntry T d)) :
    (gather atSlot d k base dir acc).out.map LevelEntry.members =
      (List.ofFn fun i : Fin (2 ^ k) => (padded atSlot (base + i.val * 2 ^ d) d).vertices) ++
        acc.map LevelEntry.members := by
  induction k generalizing base acc with
  | zero => simp [gather, readyEntry, LevelEntry.members, List.ofFn_succ]
  | succ k ih =>
    cases dir with
    | fork a l r =>
      change (gather atSlot d k base l (gather atSlot d k (base + 2 ^ (d + k)) r acc).out).out.map
        LevelEntry.members = _
      rw [ih, ih, ← List.append_assoc]
      congr 1
      rw [Nat.pow_succ, Nat.mul_two, List.ofFn_add]
      apply congrArg₂ List.append
      · congr
      · congr 1
        funext i
        simp only [Fin.val_natAdd, Nat.add_mul, Nat.pow_add]
        rw [Nat.mul_comm (2 ^ d) (2 ^ k), Nat.add_assoc]

theorem padded_build_steps (T : Terrain V) (atSlot : ℕ → Option V)
    (hSlot : ∀ {i j u v}, i < j → atSlot i = some u → atSlot j = some v → u < v)
    (base h : ℕ) :
    (build T (padded atSlot base h) (padded_ordered atSlot hSlot base h)).steps ≤
      224 * (2 ^ h * (h + 1)) := by
  simpa only [padded_slots, padded_depth] using
    build_steps T (padded atSlot base h) (padded_ordered atSlot hSlot base h)

def makeLayout (atSlot : ℕ → Option V) (base : ℕ) : ℕ → Cost.Counted (Layout V)
  | 0 => ⟨(match atSlot base with | none => .empty | some v => .leaf v), 12⟩
  | h+1 =>
    let l := makeLayout atSlot base h
    let r := makeLayout atSlot (base + 2 ^ h) h
    ⟨.fork l.out r.out, l.steps + r.steps + 12⟩

theorem makeLayout_out (atSlot : ℕ → Option V) (base h : ℕ) :
    (makeLayout atSlot base h).out = padded atSlot base h := by
  induction h generalizing base with
  | zero => rfl
  | succ h ih => simp only [makeLayout, padded, ih]

theorem makeLayout_steps (atSlot : ℕ → Option V) (base h : ℕ) :
    (makeLayout atSlot base h).steps ≤ 24 * 2 ^ h - 12 := by
  induction h generalizing base with
  | zero => simp [makeLayout]
  | succ h ih =>
    have ha := ih base
    have hb := ih (base + 2 ^ h)
    have hp : 0 < (2 : ℕ) ^ h := Nat.pow_pos (by decide)
    simp only [makeLayout, Nat.pow_succ]
    omega

/-- Prepare both the padded layout and the shared rank directory from one
    optional slot read at each leaf. -/
def prepare (T : Terrain V) (atSlot : ℕ → Option V)
    (hSlot : ∀ {i j u v}, i < j → atSlot i = some u → atSlot j = some v → u < v)
    (base h : ℕ) : Cost.Counted (Built T (padded atSlot base h)) :=
  let shape := makeLayout atSlot base h
  let eq := makeLayout_out atSlot base h
  let directory := build T shape.out (eq.symm ▸ padded_ordered atSlot hSlot base h)
  ⟨eq ▸ directory.out, shape.steps + directory.steps⟩

theorem prepare_steps (T : Terrain V) (atSlot : ℕ → Option V)
    (hSlot : ∀ {i j u v}, i < j → atSlot i = some u → atSlot j = some v → u < v)
    (base h : ℕ) : (prepare T atSlot hSlot base h).steps ≤ 248 * (2 ^ h * (h + 1)) := by
  have hInit := makeLayout_steps atSlot base h
  have hTree := build_steps T (makeLayout atSlot base h).out
    ((makeLayout_out atSlot base h).symm ▸ padded_ordered atSlot hSlot base h)
  have hSlots := (congrArg Layout.slots (makeLayout_out atSlot base h)).trans (padded_slots atSlot base h)
  have hDepth := (congrArg Layout.depth (makeLayout_out atSlot base h)).trans (padded_depth atSlot base h)
  simp only [hSlots, hDepth] at hTree
  have h := Nat.le_mul_of_pos_right (2 ^ h) (by omega : 0 < h + 1)
  simp only [prepare]
  omega

def runBatch {T : Terrain V} (atSlot : ℕ → Option V) (d k base : ℕ)
    (dir : Directory T (padded atSlot base (d + k))) (qs : List Ray) : Cost.Counted (Option (List V)) :=
  let level := gather atSlot d k base dir []
  let answer := RayBatch.charged (queuedProbe T) qs (level.out.map LevelEntry.block)
  ⟨answer.out, level.steps + 4 * level.out.length + answer.steps⟩

/-- The cut-level query uses shared tables from the one-time preparation.
    This charge includes gathering the consecutive blocks. -/
theorem runBatch_correct_and_steps {T : Terrain V} (atSlot : ℕ → Option V)
    (hSlot : ∀ {i j u v}, i < j → atSlot i = some u → atSlot j = some v → u < v)
    (base d k : ℕ) (dir : Directory T (padded atSlot base (d + k)))
    {qs : List Ray} {vs : List V} (hPositive : 0 < qs.length) (hTarget : qs.length ≤ 2 ^ (d + k))
    (hk : k = qs.length.log2)
    (hMatches : List.Forall₂ (fun r v => FirstIn (padded atSlot base (d + k)).vertices
      (fun j => r.Hits (T.pt j)) v) qs vs) (hMono : vs.Pairwise (· ≤ ·)) :
    (runBatch atSlot d k base dir qs).out = some vs ∧
      (runBatch atSlot d k base dir qs).steps ≤ 176 * (qs.length * (1 + (2 ^ (d + k) / qs.length).log2)) := by
  let level := gather atSlot d k base dir []
  let blocks := level.out.map LevelEntry.block
  have hm : blocks.map QueuedBlock.members =
      (preparePartition T atSlot hSlot base k d).map QueuedBlock.members := by
    simp only [blocks, List.map_map, preparePartition, List.map_ofFn, Function.comp_def]
    change level.out.map LevelEntry.members = _
    simpa only [List.map_nil, List.append_nil] using gather_members atSlot d k base dir []
  have hLen : blocks.length = 2 ^ k := by
    simpa [preparePartition] using congrArg List.length hm
  have hLen' : level.out.length = 2 ^ k := by simpa [blocks] using hLen
  have hOrdered : RayBatch.Ordered (blocks.map QueuedBlock.members) := by
    rw [hm]
    exact preparePartition_ordered T atSlot hSlot base k d
  have hMatches' : RayBatch.Matches (fun r v => r.Hits (T.pt v)) (blocks.map QueuedBlock.members) qs vs := by
    unfold RayBatch.Matches
    rw [hm, preparePartition_vertices, Nat.add_comm k d]
    exact hMatches
  have hBounds : ∀ b ∈ blocks, b.prepared.rootMarks.size ≤ 2 ^ ((d+k) - qs.length.log2) ∧
      b.prepared.table.depth ≤ (d+k) - qs.length.log2 := by
    intro b hb
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hb
    rw [← hk, Nat.add_sub_cancel]
    exact ⟨e.marks_lt.le, e.depth_eq.le⟩
  obtain ⟨hQ, hC⟩ := queued_batch_correct_and_steps T (d+k) hPositive hTarget (hk ▸ hLen)
    hOrdered hMatches' hMono (fun b hb => (hBounds b hb).1) (fun b hb => (hBounds b hb).2)
  refine ⟨hQ, ?_⟩
  have hg := gather_steps atSlot d k base dir []
  have hPow : 2 ^ k ≤ qs.length := hk ▸ Nat.log2_self_le hPositive.ne'
  have hmQ : qs.length ≤ qs.length * (1 + (2 ^ (d+k) / qs.length).log2) :=
    Nat.le_mul_of_pos_right _ (by omega)
  change level.steps + 4 * level.out.length + (RayBatch.charged (queuedProbe T) qs blocks).steps ≤ _
  change level.steps ≤ 24 * 2 ^ k - 12 at hg
  omega

end ConvexLean.RayPreprocess
