import ConvexLean.PackedOracleCost
import ConvexLean.MeasuredBisection
import ConvexLean.ScheduleCost

/-! Search the supplied marks with the packed threshold test and recover a
maximal marked polygon by one witness sweep. -/

noncomputable section

namespace ConvexLean.PackedCounts

open Cost (Counted)
open Scan (Edge Walk)

variable {n : Nat}

def listMarks (xs : List (Mark n)) : Fin xs.length → Mark n :=
  let entries := xs.toArray
  fun i => entries[i.val]'(by simp [entries])

theorem listMarks_eq_get (xs : List (Mark n)) (i : Fin xs.length) :
    listMarks xs i = xs.get i := by
  simp [listMarks, List.get_eq_getElem]

theorem listMarks_mem (xs : List (Mark n)) (i : Fin xs.length) : listMarks xs i ∈ xs := by
  rw [listMarks_eq_get]
  exact List.get_mem _ _

theorem exists_listMarks (xs : List (Mark n)) {m : Mark n} (hm : m ∈ xs) :
    ∃ i, listMarks xs i = m := by
  obtain ⟨i, he⟩ := List.mem_iff_get.mp hm
  exact ⟨i, (listMarks_eq_get xs i).trans he⟩

def listedWordRun (P : Input n) (blocks : List (List (Edge (Fin n)))) (U b : Nat)
    (xs : List (Mark n)) : Counted ℝ :=
  let result := measuredBatchWord P blocks (listMarks xs) U b
  ⟨result.out, result.steps + 8 * xs.length + 8⟩

theorem listedWordRun_out (P : Input n) (U b : Nat) (xs : List (Mark n))
    (hx : Function.Injective (fun i => (P.pt i).1)) :
    (listedWordRun P (Directions.schedule P) U b xs).out =
      markedBatchWord P (listMarks xs) U b :=
  measuredBatchWord_out P (listMarks xs) U b hx

def LongReturn (P : Input n) (length : Nat) (mark : Mark n) : Prop :=
  ∃ path, Walk mark.point (markedGroups P mark) mark.point path ∧ length ≤ path.length

def testedLength (P : Input n) (blocks : List (List (Edge (Fin n)))) (U b length : Nat)
    (xs : List (Mark n)) : Counted Bool :=
  if xs.isEmpty then ⟨false, 4⟩
  else
    let word := listedWordRun P blocks U b xs
    let base := fieldPower 2 (16 * (U + 1) * b)
    let wanted := fieldPower base.out length
    ⟨decide (wanted.out ≤ word.out), word.steps + base.steps + wanted.steps + 12⟩

theorem testedLength_spec (P : Input n) (U b length : Nat) (xs : List (Mark n))
    (hx : Function.Injective (fun i => (P.pt i).1)) (hU : ChainBound P U)
    (hb : 0 < b) (hlog : 2 * n ≤ 2 ^ b) (hk : length ≤ 4 * U + 1) (hr : xs.length ≤ n ^ 3) :
    (testedLength P (Directions.schedule P) U b length xs).out = true ↔
      ∃ mark ∈ xs, LongReturn P length mark := by
  cases xs with
  | nil => simp [testedLength]
  | cons mark rest =>
    let xs := mark :: rest
    change (testedLength P (Directions.schedule P) U b length xs).out = true ↔ _
    have hpos : 0 < xs.length := by simp [xs]
    have hi : xs.isEmpty = false := rfl
    simp only [testedLength, hi, Bool.false_eq_true, ite_false, decide_eq_true_eq, fieldPower_out,
      listedWordRun_out P U b xs hx]
    rw [markedBatchWord_threshold P (listMarks xs) b length hx hU hpos hr hb hlog hk]
    constructor
    · rintro ⟨i, h⟩
      exact ⟨listMarks xs i, listMarks_mem xs i, h⟩
    · rintro ⟨m, hm, h⟩
      obtain ⟨i, rfl⟩ := exists_listMarks xs hm
      exact ⟨i, h⟩

theorem testedLength_steps (P : Input n) (U b length : Nat) (xs : List (Mark n))
    (hb : 0 < b) (hlog : 2 * n ≤ 2 ^ b) (hk : length ≤ 4 * U + 1) (hr : xs.length ≤ n ^ 3) :
    (testedLength P (Directions.schedule P) U b length xs).steps ≤
      (216 * (n * (n - 1)) + 4 * n + 160) + (10400 * ((U + 1) ^ 2 * b)) * xs.length := by
  cases xs with
  | nil =>
    simp only [testedLength, List.isEmpty_nil, ite_true, List.length_nil, Nat.mul_zero, Nat.add_zero]
    omega
  | cons mark rest =>
    let xs := mark :: rest
    let u := U + 1
    let budget := u ^ 2 * b
    let mass := budget * xs.length
    have hpos : 0 < xs.length := by simp [xs]
    have hu : 0 < u := by omega
    have hp : 0 < budget := Nat.mul_pos (Nat.pow_pos hu) hb
    have hword := measuredBatchWord_linear P (listMarks xs) U b hpos hr hb hlog
    have hsize : xs.length ≤ mass := Nat.le_mul_of_pos_left _ hp
    have hup : u * b ≤ budget := by
      change u * b ≤ u ^ 2 * b
      rw [show u ^ 2 = u * u by simp [pow_succ]]
      exact Nat.mul_le_mul_right b (Nat.le_mul_of_pos_right u hu)
    have huCost : u * b ≤ mass := hup.trans (Nat.le_mul_of_pos_right _ hpos)
    have hbase : 8 * (16 * u * b) ≤ 128 * mass := by
      simpa only [← Nat.mul_assoc] using Nat.mul_le_mul_left 128 huCost
    have hlength : length ≤ 4 * mass := by
      have hpre : length ≤ 4 * u := by dsimp [u]; omega
      exact hpre.trans (Nat.mul_le_mul_left 4 ((Nat.le_mul_of_pos_right u hb).trans huCost))
    change (testedLength P (Directions.schedule P) U b length xs).steps ≤
      (216 * (n * (n - 1)) + 4 * n + 160) + 10400 * budget * xs.length
    have hi : xs.isEmpty = false := rfl
    simp only [testedLength, hi, Bool.false_eq_true, ite_false, listedWordRun, fieldPower_steps]
    change _ ≤ 216 * (n * (n - 1)) + 4 * n + 120 + 10000 * mass at hword
    change 8 * (16 * (U + 1) * b) ≤ 128 * mass at hbase
    rw [Nat.mul_assoc 10400 budget xs.length]
    change _ ≤ (216 * (n * (n - 1)) + 4 * n + 160) + 10400 * mass
    omega

def markedGroupsRun (P : Input n) (blocks : List (List (Edge (Fin n)))) (mark : Mark n) :
    Counted (List (List (Edge (Fin n)))) :=
  let predicate := blockBefore P mark.slope
  ⟨blocks.dropWhile predicate ++ blocks.takeWhile predicate, 128 * blocks.length + 16⟩

theorem markedGroupsRun_out (P : Input n) (mark : Mark n) :
    (markedGroupsRun P (Directions.schedule P) mark).out = markedGroups P mark := rfl

theorem markedGroups_edgeCount (P : Input n) (mark : Mark n) :
    SweepCost.edgeCount (markedGroups P mark) = n * (n - 1) := by
  rw [SweepCost.edgeCount_eq_flatten_length, (markedGroups_flatten_perm P mark).length_eq,
    Directions.schedule_flatten_length]

def recoverMarked (P : Input n) (blocks : List (List (Edge (Fin n)))) (mark : Mark n) :
    Counted (Option (List (Fin n))) :=
  let rotated := markedGroupsRun P blocks mark
  let result := SweepCost.run mark.point (n * (n - 1) + 1) rotated.out
  let path := SweepCost.pathRun result.out mark.point
  ⟨path.out.map (List.map Prod.fst), rotated.steps + result.steps + path.steps + 8 * (n * (n - 1) + 1)⟩

theorem recoverMarked_spec (P : Input n) (mark : Mark n) (length : Nat)
    (hx : Function.Injective (fun i => (P.pt i).1))
    (hattains : LongReturn P length mark)
    (hmax : ∀ es, Walk mark.point (markedGroups P mark) mark.point es → es.length ≤ length) :
    ∃ es, (recoverMarked P (Directions.schedule P) mark).out = some (es.map Prod.fst) ∧
      Walk mark.point (markedGroups P mark) mark.point es ∧ es.length = length := by
  let blocks := markedGroups P mark
  let p := mark.point
  have hsafe := markedGroups_safe P mark hx
  obtain ⟨es, hw, he⟩ := hattains
  obtain ⟨score, hscore, hlen⟩ :=
    (Scan.run_walk_spec p blocks hsafe p length).mpr ⟨es, hw, he⟩
  obtain ⟨⟨_, hw', he'⟩, _⟩ := (Scan.run_some_iff p blocks hsafe p score).mp hscore
  have hscoreEq : score = length := by have h := hmax _ hw'; omega
  let capacity := n * (n - 1) + 1
  have hstate : (Witness.run p capacity blocks).score p = some length := by
    rw [Witness.score_run, hscore, hscoreEq]
  obtain ⟨trace, ht, hwtrace, htrace, _⟩ :=
    Witness.run_path_optimal p capacity blocks hsafe p length hstate
  refine ⟨trace, ?_, hwtrace, htrace⟩
  simp only [recoverMarked, markedGroupsRun_out, SweepCost.pathRun_out, SweepCost.run_out]
  change Option.map (List.map Prod.fst) ((Witness.run p capacity blocks).path p) = _
  rw [ht]
  rfl

theorem recoverMarked_steps (P : Input n) (mark : Mark n)
    (hx : Function.Injective (fun i => (P.pt i).1)) :
    (recoverMarked P (Directions.schedule P) mark).steps ≤ 240 * (n * (n - 1)) + 4 * n + 100 := by
  let blocks := markedGroups P mark
  let rotated := markedGroupsRun P (Directions.schedule P) mark
  let result := SweepCost.run mark.point (n * (n - 1) + 1) rotated.out
  let path := SweepCost.pathRun result.out mark.point
  have hcap : SweepCost.edgeCount blocks = n * (n - 1) := markedGroups_edgeCount P mark
  have hgroups := SweepCost.length_le_edgeCount (Directions.schedule P) (Directions.schedule_grouped P).nonempty
  rw [SweepCost.edgeCount_eq_flatten_length, Directions.schedule_flatten_length] at hgroups
  have hrotatedLen : rotated.out.length = (Directions.schedule P).length := by
    have he : (Directions.schedule P).takeWhile (blockBefore P mark.slope) ++
        (Directions.schedule P).dropWhile (blockBefore P mark.slope) =
          Directions.schedule P := List.takeWhile_append_dropWhile
    simpa only [rotated, markedGroupsRun, List.length_append, Nat.add_comm] using congrArg List.length he
  have hrun : result.steps ≤ 4 * n + 64 * (n * (n - 1)) + 16 * rotated.out.length + 28 := by
    change (SweepCost.run mark.point (n * (n - 1) + 1) blocks).steps ≤
      4 * n + 64 * (n * (n - 1)) + 16 * blocks.length + 28
    simpa only [hcap] using SweepCost.run_steps mark.point blocks
  have hLen (slot : Witness.Slot) (h : result.out.get mark.point = some slot) :
      slot.length ≤ n * (n - 1) := by
    simp only [result, rotated, markedGroupsRun_out, SweepCost.run_out] at h
    have hs := Witness.run_slot_length_le mark.point (n * (n - 1) + 1) blocks
      (markedGroups_safe P mark hx) mark.point slot h
    exact hs.trans (Nat.le_of_eq hcap)
  have hpath : path.steps ≤ 24 * (n * (n - 1) + 1) + 16 :=
    SweepCost.pathRun_steps result.out mark.point _ hLen
  have hrotation : rotated.steps = 128 * (Directions.schedule P).length + 16 := rfl
  change rotated.steps + result.steps + path.steps + 8 * (n * (n - 1) + 1) ≤ _
  omega

structure BatchAnswer (n : Nat) where
  mark : Mark n
  vertices : List (Fin n)

def runBatch (P : Input n) (marks : List (Mark n)) (U b : Nat) : Counted (Option (BatchAnswer n)) :=
  let shared := ScheduleCost.prepare P
  let blocks := shared.out.blocks
  let word := listedWordRun P blocks U b marks
  let base := fieldPower 2 (16 * (U + 1) * b)
  let bound := polygonLength base.out word.out (4 * U)
  let setupSteps := shared.steps + word.steps + base.steps + bound.steps + 16
  match bound.out with
  | none => ⟨none, setupSteps⟩
  | some k =>
    let search := MarkBisection.measuredRun (testedLength P blocks U b k) marks
    match search.out.mark with
    | none => ⟨none, setupSteps + search.steps⟩
    | some mark =>
      let result := recoverMarked P blocks mark
      ⟨result.out.map (fun vertices => ⟨mark, vertices⟩), setupSteps + search.steps + result.steps + 8⟩

def BatchOptimal (P : Input n) (marks : List (Mark n)) : Option (BatchAnswer n) → Prop
  | none => ∀ mark ∈ marks, ∀ s, mark.Accepts P s → s.card < 3
  | some ans =>
    ans.mark ∈ marks ∧ 3 ≤ ans.vertices.length ∧ ans.vertices.Nodup ∧ CCW P ans.vertices ∧
      ans.mark.Accepts P ans.vertices.toFinset ∧
      ∀ mark ∈ marks, ∀ s, mark.Accepts P s → s.card ≤ ans.vertices.length

theorem runBatch_optimal (P : Input n) (marks : List (Mark n)) (U b : Nat)
    (hx : Function.Injective (fun i => (P.pt i).1)) (hU : ChainBound P U)
    (hr0 : 0 < marks.length) (hr : marks.length ≤ n ^ 3) (hb : 0 < b)
    (hlog : 2 * n ≤ 2 ^ b) (hvalid : ∀ mark ∈ marks, mark.Valid P) :
    BatchOptimal P marks (runBatch P marks U b).out := by
  let blocks := Directions.schedule P
  let base : ℝ := 2 ^ (16 * (U + 1) * b)
  let word := markedBatchWord P (listMarks marks) U b
  let lengthResult := polygonLength base word (4 * U)
  have hbase : 1 ≤ base := by
    change 1 ≤ (2 : ℝ) ^ (16 * (U + 1) * b)
    exact one_le_pow₀ (by norm_num)
  have ht : 3 ≤ 4 * U := by
    let p := (listMarks marks ⟨0, hr0⟩).point
    have hlen := directed_path_length_add_two_le P hx hU (Scan.Path.nil p) List.Pairwise.nil
      (fun _ he => nomatch he)
    simp only [List.length_nil, Nat.zero_add] at hlen
    omega
  have hLen := polygonLength_spec base word (4 * U) hbase ht
  change (match lengthResult.out with
    | none => word < base ^ 3
    | some k => 3 ≤ k ∧ k ≤ 4 * U ∧ base ^ k ≤ word ∧
        ∀ j, 3 ≤ j → j ≤ 4 * U → base ^ j ≤ word → j ≤ k) at hLen
  have hgroups : (ScheduleCost.prepare P).out.blocks = blocks := by rw [ScheduleCost.prepare_out]
  have hWord : (listedWordRun P blocks U b marks).out = word := listedWordRun_out P U b marks hx
  have hchoiceNorm :
      (polygonLength (fieldPower 2 (16 * (U + 1) * b)).out
        (listedWordRun P blocks U b marks).out (4 * U)).out = lengthResult.out := by
    rw [fieldPower_out, hWord]
  cases hchoice : lengthResult.out with
  | none =>
    simp only [runBatch, hgroups, hchoiceNorm, hchoice]
    intro mark hm s hs
    by_contra! hsize
    obtain ⟨i, rfl⟩ := exists_listMarks marks hm
    have hthreshold := markedBatchWord_polygon_threshold P (listMarks marks) b 3 hx hU hr0 hr hb hlog
      (by omega) (by omega) (fun j => hvalid _ (listMarks_mem marks j))
    have hyes := hthreshold.mpr ⟨i, s, hs, hsize⟩
    rw [hchoice] at hLen
    exact (not_le_of_gt hLen) hyes
  | some k =>
    rw [hchoice] at hLen
    obtain ⟨hk, htop, hword, hbest⟩ := hLen
    have hgood : ∃ mark ∈ marks, LongReturn P k mark := by
      have hthreshold := markedBatchWord_threshold P (listMarks marks) b k hx hU hr0 hr hb hlog (by omega)
      obtain ⟨i, path, hpath, hlen⟩ := hthreshold.mp hword
      exact ⟨listMarks marks i, listMarks_mem marks i, path, hpath, hlen⟩
    let test := testedLength P blocks U b k
    have hTest (ys : List (Mark n)) (hsize : ys.length ≤ n ^ 3) :
        (test ys).out = true ↔ ∃ mark ∈ ys, LongReturn P k mark :=
      testedLength_spec P U b k ys hx hU hb hlog (by omega) hsize
    obtain ⟨mark, hm, hmark, hgoodMark, _, _⟩ :=
      MarkBisection.run_spec_bounded (fun ys => (test ys).out) hTest marks hr hgood
    rw [← MarkBisection.measuredRun_out test marks] at hmark
    have hUpper (m : Mark n) (hm' : m ∈ marks) (es : List (Edge (Fin n)))
        (hw : Walk m.point (markedGroups P m) m.point es) : es.length ≤ k := by
      by_cases hl : 3 ≤ es.length
      · obtain ⟨i, rfl⟩ := exists_listMarks marks hm'
        have hc := (twoCopy_self_count_positive_iff P (listMarks marks) i es.length).mpr ⟨es, hw, rfl⟩
        have ht' := twoCopy_return_length_lt P (listMarks marks) i i hx hU es.length hc
        have hth := markedBatchWord_threshold P (listMarks marks) b es.length hx hU hr0 hr hb hlog (by omega)
        exact hbest es.length hl (by omega) (hth.mpr ⟨i, es, hw, Nat.le_refl _⟩)
      · omega
    obtain ⟨es, hrec, hwalk, hsize⟩ := recoverMarked_spec P mark k hx hgoodMark (hUpper mark hm)
    obtain ⟨hn, hccw, hacc⟩ := markedWalk_sound P mark hx (hvalid mark hm) es hwalk (hsize ▸ hk)
    change (recoverMarked P blocks mark).out = some _ at hrec
    have hmark' : (MarkBisection.measuredRun (testedLength P blocks U b k) marks).out.mark = some mark := hmark
    simp only [runBatch, hgroups, hchoiceNorm, hchoice, hmark', hrec, Option.map_some]
    have hsizeV : (es.map Prod.fst).length = k := by rw [List.length_map, hsize]
    refine ⟨hm, hsizeV ▸ hk, hn, hccw, hacc, ?_⟩
    intro m hm' s hs
    rw [List.length_map, hsize]
    by_cases hsmall : 3 ≤ s.card
    · obtain ⟨path, hpath, _, hlen⟩ := markedWalk_complete P m hx (hvalid m hm') s hs hsmall
      rw [← hlen]
      exact hUpper m hm' path hpath
    · omega

theorem runBatch_steps (P : Input n) (marks : List (Mark n)) (U b : Nat)
    (hx : Function.Injective (fun i => (P.pt i).1)) (hU : 0 < U)
    (hr0 : 0 < marks.length) (hr : marks.length ≤ n ^ 3) (hb : 0 < b) (hlog : 2 * n ≤ 2 ^ b) :
    (runBatch P marks U b).steps ≤
      40000 * ((n + 1) ^ 2 * b + ((U + 1) ^ 2 * b) * marks.length) := by
  let blocks := Directions.schedule P
  let square := (n + 1) ^ 2
  let budget := (U + 1) ^ 2 * b
  let mass := budget * marks.length
  let shared := ScheduleCost.prepare P
  let word := listedWordRun P blocks U b marks
  let base := fieldPower 2 (16 * (U + 1) * b)
  let bound := polygonLength base.out word.out (4 * U)
  let setup := shared.steps + word.steps + base.steps + bound.steps + 16
  have hgroups : shared.out.blocks = blocks := by simp only [shared, ScheduleCost.prepare_out, blocks]
  have hsq : 0 < square := Nat.pow_pos (by omega)
  have hnsq : n ≤ square := by
    change n ≤ (n + 1) ^ 2
    rw [Nat.pow_succ, Nat.pow_one]
    exact (show n ≤ n + 1 by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hmsq : n * (n - 1) ≤ square := by
    change n * (n - 1) ≤ (n + 1) ^ 2
    rw [Nat.pow_succ, Nat.pow_one]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hsb : square ≤ square * b := Nat.le_mul_of_pos_right _ hb
  have hbgt : 0 < budget := Nat.mul_pos (Nat.pow_pos (by omega)) hb
  have hmass : 0 < mass := Nat.mul_pos hbgt hr0
  have hlen : marks.length ≤ mass := Nat.le_mul_of_pos_left _ hbgt
  have hub : (U + 1) * b ≤ mass := by
    apply Nat.le_trans _ (Nat.le_mul_of_pos_right budget hr0)
    change (U + 1) * b ≤ (U + 1) ^ 2 * b
    rw [Nat.pow_succ, Nat.pow_one]
    exact Nat.mul_le_mul_right b (Nat.le_mul_of_pos_right _ (by omega))
  have hUcost : U + 1 ≤ mass := (Nat.le_mul_of_pos_right _ hb).trans hub
  have hshared : shared.steps ≤ 1100 * (square * b) := ScheduleCost.prepare_steps_square_log P b hb hlog
  have hword : word.steps ≤ 350 * square + 10008 * mass := by
    have horacle := measuredBatchWord_linear P (listMarks marks) U b hr0 hr hb hlog
    change (measuredBatchWord P blocks (listMarks marks) U b).steps ≤
      216 * (n * (n - 1)) + 4 * n + 120 + 10000 * mass at horacle
    change (measuredBatchWord P blocks (listMarks marks) U b).steps + 8 * marks.length + 8 ≤ _
    omega
  have hbase : base.steps ≤ 132 * mass := by
    change (fieldPower 2 (16 * (U + 1) * b)).steps ≤ _
    rw [fieldPower_steps]
    have hmul := Nat.mul_le_mul_left 128 hub
    rw [show 8 * (16 * (U + 1) * b) = 128 * ((U + 1) * b) by ring]
    omega
  have hbound : bound.steps ≤ 68 * mass := by
    have h := polygonLength_steps base.out word.out (4 * U)
    change bound.steps ≤ _ at h
    omega
  have hparts : setup ≤ 1466 * (square * b) + 10208 * mass := by
    change shared.steps + word.steps + base.steps + bound.steps + 16 ≤ _
    have hpos : 0 < square * b := Nat.mul_pos hsq hb
    omega
  have hbReal : 1 ≤ base.out := by
    change 1 ≤ (fieldPower 2 (16 * (U + 1) * b)).out
    rw [fieldPower_out]
    exact one_le_pow₀ (by norm_num)
  have hboundSpec := polygonLength_spec base.out word.out (4 * U) hbReal (by omega)
  rw [Nat.mul_add]
  change (runBatch P marks U b).steps ≤ 40000 * (square * b) + 40000 * mass
  have hchoiceNorm : (polygonLength (fieldPower 2 (16 * (U + 1) * b)).out
      (listedWordRun P blocks U b marks).out (4 * U)).out = bound.out := rfl
  cases hChoice : bound.out with
  | none =>
    simp only [runBatch, show (ScheduleCost.prepare P).out.blocks = blocks from hgroups, hchoiceNorm, hChoice]
    change setup ≤ _
    omega
  | some k =>
    rw [hChoice] at hboundSpec
    have hl : k ≤ 4 * U + 1 := by have := hboundSpec.2.1; omega
    let test := testedLength P blocks U b k
    let searched := MarkBisection.measuredRun test marks
    let fixed := 216 * (n * (n - 1)) + 4 * n + 160
    let per := 10400 * budget
    have hcost (ys : List (Mark n)) (hys : ys.length ≤ n ^ 3) :
        (test ys).steps ≤ fixed + per * ys.length :=
      testedLength_steps P U b k ys hb hlog hl hys
    obtain ⟨hTests, hSize⟩ := MarkBisection.measuredRun_counts test marks
    change searched.out.tests ≤ marks.length.log2 + 1 at hTests
    change searched.out.testedSize ≤ marks.length - 1 at hSize
    have hSearch := MarkBisection.measuredSearch_steps test fixed per (n ^ 3) (marks.length.log2 + 1)
      marks hcost hr
    change searched.steps ≤ (fixed + 80) * searched.out.tests + (per + 128) * searched.out.testedSize + 16 at hSearch
    have hfixed : fixed + 80 ≤ 460 * square := by dsimp [fixed]; omega
    have hper : per + 128 ≤ 10528 * budget := by dsimp [per]; omega
    have hlogCount : searched.out.tests ≤ 5 * b := by
      have hl' := marks_log_size n marks.length b hr hb hlog
      omega
    have htestCost : (fixed + 80) * searched.out.tests ≤ 2300 * (square * b) := by
      calc
        _ ≤ (460 * square) * (5 * b) := Nat.mul_le_mul hfixed hlogCount
        _ = _ := by ring
    have hsizeCost : (per + 128) * searched.out.testedSize ≤ 10528 * mass := by
      calc
        _ ≤ (10528 * budget) * marks.length := Nat.mul_le_mul hper (by omega)
        _ = _ := by rw [Nat.mul_assoc]
    have hS : searched.steps ≤ 2300 * (square * b) + 10528 * mass + 16 := by omega
    simp only [runBatch, show (ScheduleCost.prepare P).out.blocks = blocks from hgroups, hchoiceNorm, hChoice]
    change (match searched.out.mark with
      | none => (⟨none, setup + searched.steps⟩ : Counted (Option (BatchAnswer n)))
      | some m => ⟨(recoverMarked P blocks m).out.map (fun vs => ⟨m, vs⟩),
          setup + searched.steps + (recoverMarked P blocks m).steps + 8⟩).steps ≤ _
    cases hSelected : searched.out.mark with
    | none => simp only; omega
    | some mark =>
      have hrCost := recoverMarked_steps P mark hx
      change (recoverMarked P blocks mark).steps ≤ _ at hrCost
      simp only
      omega

/-- Lemma 8.3's operation bound in the original parameters. -/
theorem runBatch_steps_paper (P : Input n) (marks : List (Mark n)) (U b : Nat)
    (hx : Function.Injective (fun i => (P.pt i).1)) (hU : 0 < U)
    (hr0 : 0 < marks.length) (hr : marks.length ≤ n ^ 3) (hb : 0 < b) (hlog : 2 * n ≤ 2 ^ b) :
    (runBatch P marks U b).steps ≤ 160000 * (n ^ 2 * b + U ^ 2 * b * marks.length) := by
  have hn : 0 < n := by
    by_contra! h
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero h
    subst n
    exact (Nat.not_le_of_lt hr0) hr
  have hsquare (z : Nat) (hz : 0 < z) : (z + 1) ^ 2 ≤ 4 * z ^ 2 := by
    calc
      _ ≤ (2 * z) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = _ := by ring
  calc
    _ ≤ 40000 * ((n + 1) ^ 2 * b + (U + 1) ^ 2 * b * marks.length) :=
      runBatch_steps P marks U b hx hU hr0 hr hb hlog
    _ ≤ 40000 * ((4 * n ^ 2) * b + (4 * U ^ 2) * b * marks.length) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right b (hsquare n hn))
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right b (hsquare U hU))))
    _ = _ := by ring

end ConvexLean.PackedCounts
