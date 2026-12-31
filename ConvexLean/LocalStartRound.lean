import ConvexLean.LocalPool
import ConvexLean.HittingPasses

/-! A window round uses the actual dynamic histories. Pool entries carry
    their source marks, and their indices distinguish repeated chains. -/
noncomputable section
namespace ConvexLean.StartWindows

open ChainReplacement (Edge Feasible Hit key)
open Cost (Counted)
open Scan (Path)

variable {n : Nat}

private def hitsTurn (P : Input n) (mark : Mark n) (e f : Edge n) : Prop :=
  e.2 = mark.point ∧ f.1 = mark.point ∧ key P e < (mark.slope : ℝ) ∧
    (mark.slope : ChainReplacement.Threshold) < key P f

private def anyTurn (P : Input n) (mark : Mark n) : List (Edge n) → Bool
  | e :: f :: rest => @decide (hitsTurn P mark e f) (Classical.propDecidable _) || anyTurn P mark (f :: rest)
  | _ => false

private theorem hitsInternal_iff (P : Input n) (mark : Mark n) (es : List (Edge n)) :
    HitsInternal P mark es ↔ ∃ pre e f post, es = pre ++ e :: f :: post ∧ hitsTurn P mark e f := by
  constructor
  · rintro ⟨_, pre, e, f, post, he, _, h₁, h₂, h₃, h₄⟩
    exact ⟨pre, e, f, post, he, h₁, h₂, h₃, h₄⟩
  · rintro ⟨pre, e, f, post, he, h₁, h₂, h₃, h₄⟩
    exact ⟨pre.length + 1, pre, e, f, post, he, rfl, h₁, h₂, h₃, h₄⟩

theorem anyTurn_correct (P : Input n) (mark : Mark n) (es : List (Edge n)) :
    anyTurn P mark es = true ↔ HitsInternal P mark es := by
  simp only [hitsInternal_iff]
  induction es with
  | nil => simp [anyTurn]
  | cons e rest ih =>
    cases rest with
    | nil =>
      simp only [anyTurn, Bool.false_eq_true, false_iff]
      rintro ⟨pre, f, g, post, he, _⟩
      have h := congrArg List.length he
      simp at h
      omega
    | cons f rest =>
      simp only [anyTurn, Bool.or_eq_true, decide_eq_true_eq, ih]
      constructor
      · rintro (hh | ⟨pre, g, h, post, he, hh⟩)
        · exact ⟨[], e, f, rest, rfl, hh⟩
        · exact ⟨e :: pre, g, h, post, congrArg (e :: ·) he, hh⟩
      · rintro ⟨pre, g, h, post, he, hh⟩
        cases pre with
        | nil =>
          have hEq : e = g ∧ f = h ∧ rest = post := by simpa using he
          exact Or.inl (by rwa [hEq.1, hEq.2.1])
        | cons u us =>
          exact Or.inr ⟨us, g, h, post, (List.cons.inj he).2, hh⟩

structure RoundChoice (n : Nat) where
  source : Mark n
  chosen : FastChains.Chosen n

private def labelAppend (mark : Mark n) (tail : List (RoundChoice n)) :
    List (FastChains.Chosen n) → Counted (List (RoundChoice n))
  | [] => ⟨tail, 4⟩
  | c :: cs =>
    let rest := labelAppend mark tail cs
    ⟨⟨mark, c⟩ :: rest.out, rest.steps + 12⟩

private theorem labelAppend_out (mark : Mark n) (tail : List (RoundChoice n)) (cs : List (FastChains.Chosen n)) :
    (labelAppend mark tail cs).out = cs.map (RoundChoice.mk mark) ++ tail := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [labelAppend, ih]

private theorem labelAppend_steps (mark : Mark n) (tail : List (RoundChoice n)) (cs : List (FastChains.Chosen n)) :
    (labelAppend mark tail cs).steps = 12 * cs.length + 4 := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [labelAppend, ih, List.length_cons, Nat.mul_succ]

def roundPool (P : Input n) (width t : Nat) (hWidth : 0 < width) :
    List (Mark n) → Counted (List (RoundChoice n))
  | [] => ⟨[], 4⟩
  | mark :: marks =>
    let batch := localPool P width mark.point mark.slope t hWidth
    let rest := roundPool P width t hWidth marks
    let merged := labelAppend mark rest.out batch.out
    ⟨merged.out, batch.steps + rest.steps + merged.steps + 8⟩

theorem roundPool_mem (P : Input n) (width t : Nat) (hWidth : 0 < width)
    (marks : List (Mark n)) (occ : RoundChoice n) :
    occ ∈ (roundPool P width t hWidth marks).out ↔
      occ.source ∈ marks ∧ occ.chosen ∈ (localPool P width occ.source.point occ.source.slope t hWidth).out := by
  induction marks with
  | nil => simp [roundPool]
  | cons mark marks ih =>
    rw [roundPool, labelAppend_out, List.mem_append, ih, List.mem_cons]
    constructor
    · rintro (hBatch | ⟨hOrigin, hChosen⟩)
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hBatch
        exact ⟨Or.inl rfl, hc⟩
      · exact ⟨Or.inr hOrigin, hChosen⟩
    · rintro ⟨(hOrigin | hOrigin), hc⟩
      · subst mark
        exact Or.inl (List.mem_map.mpr ⟨occ.chosen, hc, by cases occ; rfl⟩)
      · exact Or.inr ⟨hOrigin, hc⟩

theorem roundPool_length (P : Input n) (width t : Nat) (hWidth : 0 < width) (marks : List (Mark n)) :
    (roundPool P width t hWidth marks).out.length ≤ 2 * width * marks.length := by
  induction marks with
  | nil => simp [roundPool]
  | cons m ms ih =>
    simp only [roundPool, labelAppend_out, List.length_append, List.length_map, List.length_cons, Nat.mul_succ]
    have hm := (localPool_length P width m.point m.slope t hWidth).trans
      (show (rankSlice width m.point).count ≤ 2 * width from Nat.min_le_left _ _)
    omega

def roundMarkBudget (width t : Nat) : Nat :=
  let w := 2 * width
  (2100 * (w + 1) * ((w + 1).log2 + 1) + 12) * t + (40 * t + 128) * w + 72

theorem roundPool_steps {P : Input n} (hx : Function.Injective fun i => (P.pt i).1)
    (width t : Nat) (hWidth : 0 < width) (marks : List (Mark n)) :
    (roundPool P width t hWidth marks).steps ≤ roundMarkBudget width t * marks.length + 4 := by
  induction marks with
  | nil => simp [roundPool]
  | cons m ms ih =>
    let w := (rankSlice width m.point).count
    let W := 2 * width
    let batch := localPool P width m.point m.slope t hWidth
    have hW : w ≤ W := Nat.min_le_left _ _
    have hLength : batch.out.length ≤ w := localPool_length P width m.point m.slope t hWidth
    have hSteps := localPool_steps hx width m.point m.slope t hWidth
    change batch.steps ≤ (2100 * (w + 1) * ((w + 1).log2 + 1) + 12) * t + (40 * t + 116) * w + 60 at hSteps
    have hLog : (w + 1).log2 ≤ (W + 1).log2 :=
      (Nat.le_log2 (Nat.succ_ne_zero W)).mpr ((Nat.log2_self_le (Nat.succ_ne_zero w)).trans (Nat.succ_le_succ hW))
    have hTerm : (2100 * (w + 1) * ((w + 1).log2 + 1) + 12) * t ≤
        (2100 * (W + 1) * ((W + 1).log2 + 1) + 12) * t := by
      gcongr
    have hBatch : batch.steps + 12 * batch.out.length + 12 ≤ roundMarkBudget width t := calc
      _ ≤ (2100 * (w + 1) * ((w + 1).log2 + 1) + 12) * t + (40 * t + 116) * w + 60 +
          12 * w + 12 := Nat.add_le_add_right (Nat.add_le_add hSteps (Nat.mul_le_mul_left _ hLength)) _
      _ = (2100 * (w + 1) * ((w + 1).log2 + 1) + 12) * t + (40 * t + 128) * w + 72 := by ring
      _ ≤ roundMarkBudget width t := Nat.add_le_add_right (Nat.add_le_add hTerm (Nat.mul_le_mul_left _ hW)) _
    simp only [roundPool, labelAppend_steps, List.length_cons, Nat.mul_succ]
    change batch.steps + (roundPool P width t hWidth ms).steps + (12 * batch.out.length + 4) + 8 ≤ _
    omega

def occurrenceHits (P : Input n) (pool : List (RoundChoice n)) (mark : Mark n) : Finset (Fin pool.length) :=
  Finset.univ.filter fun id => anyTurn P mark pool[id.val].chosen.edges = true

theorem mem_occurrenceHits (P : Input n) (pool : List (RoundChoice n)) (mark : Mark n)
    (id : Fin pool.length) : id ∈ occurrenceHits P pool mark ↔ HitsInternal P mark pool[id.val].chosen.edges := by
  simpa [occurrenceHits] using anyTurn_correct P mark pool[id.val].chosen.edges

def coveredMarks (P : Input n) (pool : List (RoundChoice n)) (candidates : List (Mark n)) : List (Mark n) :=
  HittingPasses.select (occurrenceHits P pool) candidates Finset.univ

theorem coveredMarks_verified (P : Input n) (pool : List (RoundChoice n)) (candidates : List (Mark n))
    {F : Nat} (packing : HittingPasses.Packing (occurrenceHits P pool) candidates Finset.univ F)
    (hit : ∀ c ∈ pool, ∃ m ∈ candidates, HitsInternal P m c.chosen.edges) :
    (∀ m ∈ coveredMarks P pool candidates, m ∈ candidates) ∧
      (∀ c ∈ pool, ∃ m ∈ coveredMarks P pool candidates, HitsInternal P m c.chosen.edges) ∧
      (coveredMarks P pool candidates).length ≤ 2 * F * (pool.length.log2 + 1) := by
  have hc : ∀ id ∈ (Finset.univ : Finset (Fin pool.length)),
      ∃ m ∈ candidates, id ∈ occurrenceHits P pool m := by
    intro id _
    obtain ⟨m, hm, hHit⟩ := hit pool[id.val] (List.getElem_mem id.isLt)
    exact ⟨m, hm, (mem_occurrenceHits P pool m id).mpr hHit⟩
  obtain ⟨hAllowed, hCovered, hLength⟩ := HittingPasses.select_verified packing hc
  refine ⟨hAllowed, ?_, by simpa [coveredMarks] using hLength⟩
  intro c hMem
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hMem
  let id : Fin pool.length := ⟨i, hi⟩
  obtain ⟨m, hm, hIn⟩ := hCovered id (Finset.mem_univ id)
  exact ⟨m, hm, by simpa only [id, he] using (mem_occurrenceHits P pool m id).mp hIn⟩

/-- Coverage of the window's actual pool preserves the optimum through
    the next scale, including when a fast history breaks ties differently. -/
theorem preserve_local_round {P : Input n} (hx : Function.Injective fun j => (P.pt j).1)
    (current nextMarks : List (Mark n)) (mark : Mark n) (hCurrent : mark ∈ current)
    {i t width : Nat} {a b q left right : Fin n}
    {lower upper reference : List (Fin n)} {pre old post : List (Edge n)}
    (hChains : StrictChains P a b lower upper) (hOptimal : Optimal P (boundary a b lower upper))
    (hAtLeast : 3 ≤ (boundary a b lower upper).length)
    (hRank : ∀ u v, (P.pt u).1 < (P.pt v).1 → u.val ≤ v.val)
    (hEdges : trail a (lower ++ [b]) = (pre ++ old) ++ post)
    (hPre : Path a mark.point pre) (hOld : Path mark.point q old) (hPost : Path q b post)
    (hit : Hit P mark.slope pre old) (hSpan : old.length = t)
    (hAgree : AgreesOutside i t (a :: lower ++ [b]) reference)
    (hPos : 0 < i) (hPosHit : i ≤ pre.length) (hHitEnd : pre.length < i + t)
    (hLeft : reference[i - 1]? = some left) (hRight : reference[i + 2 * t]? = some right)
    (hWidth : 0 < width) (hDense : right.val ≤ left.val + width)
    (cover : ∀ c ∈ (roundPool P width t hWidth current).out,
      ∃ m ∈ nextMarks, HitsInternal P m c.chosen.edges) :
    ∃ lower' m j, m ∈ nextMarks ∧ i ≤ j ∧ j < i + 2 * t ∧
      HitsAt P m (trail a (lower' ++ [b])) j ∧ lower'.length = lower.length ∧
      StrictChains P a b lower' upper ∧ Optimal P (boundary a b lower' upper) ∧
      AgreesOutside i (2 * t) (a :: lower' ++ [b]) reference := by
  apply preserve_round_using Fin.val nextMarks hChains hOptimal hAtLeast hRank hEdges hPre hOld hPost
    hit hSpan hAgree hPos hPosHit hHitEnd hLeft hRight hWidth hDense
  intro hOldFeasible
  obtain ⟨c, hMember, _, hLength, hFeasible, hMinimum⟩ := localPool_attains hx hWidth hOldFeasible
  let occ : RoundChoice n := ⟨mark, c⟩
  have hm : occ ∈ (roundPool P width t hWidth current).out := by
    exact (roundPool_mem P width t hWidth current occ).mpr ⟨hCurrent, by simpa only [hSpan] using hMember⟩
  exact ⟨c.edges, hLength, hFeasible, hMinimum, cover occ hm⟩

end ConvexLean.StartWindows

namespace ConvexLean.StartWindows

variable {n : ℕ}

theorem roundPool_charge_input (P : Input n) (width t : ℕ) (hWidth : 0 < width) (marks : List (Mark n)) :
    8 * marks.length ≤ (roundPool P width t hWidth marks).steps := by
  induction marks with
  | nil => exact Nat.zero_le _
  | cons m ms ih =>
    simp only [roundPool, List.length_cons, Nat.mul_succ]
    omega

end ConvexLean.StartWindows

namespace ConvexLean.StartWindows

open FastChains (Chosen)
open Cost (Counted)

variable {n : ℕ} {M : Type}

/-- Keep the typed source mark through its local endpoint computation. -/
def roundPoolWith (decode : M → Mark n) (engine : M → Counted (List (Chosen n))) :
    List M → Counted (List (RoundChoice n))
  | [] => ⟨[], 4⟩
  | mark :: marks =>
    let batch := engine mark
    let rest := roundPoolWith decode engine marks
    let merged := labelAppend (decode mark) rest.out batch.out
    ⟨merged.out, batch.steps + rest.steps + merged.steps + 8⟩

theorem roundPoolWith_ref (P : Input n) (width t : ℕ) (hWidth : 0 < width)
    (decode : M → Mark n) (engine : M → Counted (List (Chosen n)))
    (hEngine : ∀ m, let old := localPool P width (decode m).point (decode m).slope t hWidth
      (engine m).out = old.out ∧ (engine m).steps ≤ 100000*old.steps) (marks : List M) :
    let old := roundPool P width t hWidth (marks.map decode)
    (roundPoolWith decode engine marks).out = old.out ∧ (roundPoolWith decode engine marks).steps ≤ 100000*old.steps := by
  induction marks with
  | nil => exact ⟨rfl, by change 4 ≤ 100000*4; decide⟩
  | cons m marks ih =>
    let batch := engine m
    let oldBatch := localPool P width (decode m).point (decode m).slope t hWidth
    let rest := roundPoolWith decode engine marks
    let oldRest := roundPool P width t hWidth (marks.map decode)
    have hb : batch.out = oldBatch.out := (hEngine m).1
    have hbc : batch.steps ≤ 100000*oldBatch.steps := (hEngine m).2
    have hr : rest.out = oldRest.out := ih.1
    have hrc : rest.steps ≤ 100000*oldRest.steps := ih.2
    change (labelAppend (decode m) rest.out batch.out).out = (labelAppend (decode m) oldRest.out oldBatch.out).out ∧
      batch.steps + rest.steps + (labelAppend (decode m) rest.out batch.out).steps + 8 ≤
        100000*(oldBatch.steps + oldRest.steps + (labelAppend (decode m) oldRest.out oldBatch.out).steps + 8)
    rw [hb, hr]
    exact ⟨rfl, by omega⟩

end ConvexLean.StartWindows
