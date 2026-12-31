import ConvexLean.PackedEvents
import ConvexLean.Directions

/-! Merge the indexed cuts with the one shared angular schedule. The two
copies use this same layout. A cut injects in the first copy and reads in
the second. -/

noncomputable section

namespace ConvexLean.PackedCounts

open Directions (direction schedule)
open Scan (Edge)
open Prod.Lex

structure Mark (n : Nat) where
  point : Fin n
  slope : Option ℝ

variable {n r : Nat}

def cutLE (a b : Option ℝ) : Bool :=
  match a, b with
  | none, _ => true
  | some _, none => false
  | some a, some b => decide (a ≤ b)

theorem cutLE_refl (a : Option ℝ) : cutLE a a := by
  cases a <;> simp [cutLE]

theorem cutLE_trans (a b c : Option ℝ) : cutLE a b → cutLE b c → cutLE a c := by
  cases a <;> cases b <;> cases c <;> simp [cutLE]
  exact le_trans

theorem cutLE_total (a b : Option ℝ) : cutLE a b || cutLE b a := by
  cases a <;> cases b <;> simp [cutLE, Bool.or_eq_true, le_total]

def cutBefore (P : Input n) (cut : Option ℝ) (e : Edge (Fin n)) : Prop :=
  match cut with
  | none => True
  | some t => toLex (0, t) < direction P e

instance (P : Input n) (cut : Option ℝ) (e : Edge (Fin n)) : Decidable (cutBefore P cut e) :=
  match cut with
  | none => isTrue trivial
  | some t => inferInstanceAs (Decidable (toLex (0, t) < direction P e))

theorem cutBefore_mono (P : Input n) {a b : Option ℝ} (h : cutLE a b) (e : Edge (Fin n))
    (hb : cutBefore P b e) : cutBefore P a e := by
  cases a with
  | none => trivial
  | some a =>
    cases b with
    | none => simp [cutLE] at h
    | some b =>
      have hab : a ≤ b := by simpa [cutLE] using h
      have hkey : (toLex (0, a) : Nat ×ₗ ℝ) ≤ toLex (0, b) :=
        Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl, hab⟩)
      exact lt_of_le_of_lt hkey hb

inductive TurnItem (n r : Nat)
  | cut (mark : Fin r)
  | edges (block : List (Edge (Fin n)))

def TurnItem.cut? : TurnItem n r → Option (Fin r)
  | .cut i => some i
  | .edges _ => none

def TurnItem.edges? : TurnItem n r → Option (List (Edge (Fin n)))
  | .cut _ => none
  | .edges b => some b

def orderedMarks (marks : Fin r → Mark n) : List (Fin r) :=
  (List.finRange r).mergeSort fun i j => cutLE (marks i).slope (marks j).slope

theorem orderedMarks_perm (marks : Fin r → Mark n) :
    (orderedMarks marks).Perm (List.finRange r) := List.mergeSort_perm _ _

theorem orderedMarks_sorted (marks : Fin r → Mark n) :
    (orderedMarks marks).Pairwise (fun i j => cutLE (marks i).slope (marks j).slope) :=
  List.pairwise_mergeSort (fun a b c => cutLE_trans (marks a).slope (marks b).slope (marks c).slope)
    (fun a b => cutLE_total (marks a).slope (marks b).slope) _

def mergeLayout (P : Input n) (marks : Fin r → Mark n)
    (blocks : List (List (Edge (Fin n)))) (pending : List (Fin r)) : List (TurnItem n r) :=
  match blocks, pending with
  | [], pending => pending.map TurnItem.cut
  | blocks, [] => blocks.map TurnItem.edges
  | [] :: bs, i :: is => TurnItem.edges [] :: mergeLayout P marks bs (i :: is)
  | (e :: es) :: bs, i :: is =>
    if cutBefore P (marks i).slope e then
      TurnItem.cut i :: mergeLayout P marks ((e :: es) :: bs) is
    else
      TurnItem.edges (e :: es) :: mergeLayout P marks bs (i :: is)
termination_by blocks.length + pending.length
decreasing_by all_goals simp_wf <;> omega

theorem mergeLayout_projections (P : Input n) (marks : Fin r → Mark n)
    (blocks : List (List (Edge (Fin n)))) (pending : List (Fin r)) :
    let result := mergeLayout P marks blocks pending
    result.filterMap TurnItem.edges? = blocks ∧ result.filterMap TurnItem.cut? = pending := by
  fun_induction mergeLayout P marks blocks pending <;>
    simp_all [TurnItem.cut?, TurnItem.edges?, List.filterMap_cons, List.filterMap_map, Function.comp_def]

def blockBefore (P : Input n) (cut : Option ℝ) : List (Edge (Fin n)) → Bool
  | [] => true
  | e :: _ => decide (¬cutBefore P cut e)

def beforeItem (i : Fin r) : TurnItem n r → Bool
  | .cut j => j != i
  | .edges _ => true

theorem mergeLayout_edges_before_cut (P : Input n) (marks : Fin r → Mark n)
    (blocks : List (List (Edge (Fin n)))) (pending : List (Fin r)) (i : Fin r)
    (hs : pending.Pairwise (fun j k => cutLE (marks j).slope (marks k).slope)) (hm : i ∈ pending) :
    ((mergeLayout P marks blocks pending).takeWhile (beforeItem i)).filterMap TurnItem.edges? =
      blocks.takeWhile (blockBefore P (marks i).slope) := by
  fun_induction mergeLayout P marks blocks pending with
  | case1 pending =>
    simp [List.takeWhile_map, List.filterMap_map, TurnItem.edges?, Function.comp_def]
  | case2 b bs =>
    simp at hm
  | case3 bs j js ih =>
    simpa [beforeItem, blockBefore, List.takeWhile_cons, List.filterMap_cons, TurnItem.edges?] using
      congrArg (List.cons []) (ih hs hm)
  | case4 e es bs j js hcut ih =>
    by_cases he : j = i
    · subst j
      simp [beforeItem, blockBefore, List.takeWhile_cons, hcut]
    · have htail : i ∈ js := (List.mem_cons.mp hm).resolve_left (fun h => he h.symm)
      simpa [beforeItem, List.takeWhile_cons, List.filterMap_cons, TurnItem.edges?, he] using
        ih (List.pairwise_cons.mp hs).2 htail
  | case5 e es bs j js hcut ih =>
    have hc : cutLE (marks j).slope (marks i).slope := by
      rcases List.mem_cons.mp hm with he | hm'
      · subst i
        exact cutLE_refl _
      · exact (List.pairwise_cons.mp hs).1 i hm'
    have hnot : ¬cutBefore P (marks i).slope e :=
      fun he => hcut (cutBefore_mono P hc e he)
    simpa [beforeItem, blockBefore, List.takeWhile_cons, List.filterMap_cons, TurnItem.edges?, hnot] using
      congrArg (List.cons (e :: es)) (ih hs hm)

def TurnItem.toEvent (marks : Fin r → Mark n) (copy : Bool) : TurnItem n r → Event (Fin n)
  | .cut mark => if copy then .read mark.val (marks mark).point else .inject mark.val (marks mark).point
  | .edges block => .edges copy block

def turnLayout (P : Input n) (marks : Fin r → Mark n) : List (TurnItem n r) :=
  mergeLayout P marks (schedule P) (orderedMarks marks)

theorem turnLayout_cut_mem (P : Input n) (marks : Fin r → Mark n) (i : Fin r) :
    TurnItem.cut i ∈ turnLayout P marks := by
  have hi : i ∈ orderedMarks marks :=
    (orderedMarks_perm marks).mem_iff.mpr (List.mem_finRange i)
  have hi' : i ∈ (turnLayout P marks).filterMap TurnItem.cut? := by
    change i ∈ (mergeLayout P marks (schedule P) (orderedMarks marks)).filterMap TurnItem.cut?
    rwa [(mergeLayout_projections P marks (schedule P) (orderedMarks marks)).2]
  obtain ⟨item, hm, he⟩ := List.mem_filterMap.mp hi'
  cases item with
  | edges block => simp [TurnItem.cut?] at he
  | cut j =>
    have hji : j = i := Option.some.inj he
    exact hji ▸ hm

private theorem dropWhile_at_cut (items : List (TurnItem n r)) (i : Fin r)
    (hm : TurnItem.cut i ∈ items) :
    ∃ rest, items.dropWhile (beforeItem i) = TurnItem.cut i :: rest := by
  induction items with
  | nil => simp at hm
  | cons item items ih =>
    cases item with
    | edges b =>
      have ht : TurnItem.cut i ∈ items := by simpa using hm
      simpa [List.dropWhile_cons, beforeItem] using ih ht
    | cut j =>
      by_cases h : j = i
      · subst j
        exact ⟨items, by simp [List.dropWhile_cons, beforeItem]⟩
      · have ht : TurnItem.cut i ∈ items := (List.mem_cons.mp hm).resolve_left
          (fun he => h (TurnItem.cut.inj he).symm)
        simpa [List.dropWhile_cons, beforeItem, h] using ih ht

theorem turnLayout_split_cut (P : Input n) (marks : Fin r → Mark n) (i : Fin r) :
    ∃ pre post : List (TurnItem n r),
      turnLayout P marks = pre ++ TurnItem.cut i :: post ∧
      pre.filterMap TurnItem.edges? = (schedule P).takeWhile (blockBefore P (marks i).slope) ∧
      post.filterMap TurnItem.edges? = (schedule P).dropWhile (blockBefore P (marks i).slope) := by
  let layout := turnLayout P marks
  let pre := layout.takeWhile (beforeItem i)
  obtain ⟨post, hpost⟩ := dropWhile_at_cut layout i (turnLayout_cut_mem P marks i)
  have hsplit : pre ++ TurnItem.cut i :: post = layout := by
    rw [← hpost]
    exact List.takeWhile_append_dropWhile
  have hpre : pre.filterMap TurnItem.edges? = (schedule P).takeWhile (blockBefore P (marks i).slope) :=
    mergeLayout_edges_before_cut P marks (schedule P) (orderedMarks marks) i
      (orderedMarks_sorted marks) ((orderedMarks_perm marks).mem_iff.mpr (List.mem_finRange i))
  have hwhole : layout.filterMap TurnItem.edges? = schedule P :=
    (mergeLayout_projections P marks (schedule P) (orderedMarks marks)).1
  refine ⟨pre, post, hsplit.symm, hpre, List.append_cancel_left (as := pre.filterMap TurnItem.edges?) ?_⟩
  calc
    _ = layout.filterMap TurnItem.edges? := by
      rw [← hsplit, List.filterMap_append]
      simp [List.filterMap_cons, TurnItem.edges?]
    _ = schedule P := hwhole
    _ = _ := by rw [hpre, List.takeWhile_append_dropWhile]

def twoCopyEvents (P : Input n) (marks : Fin r → Mark n) : List (Event (Fin n)) :=
  let layout := turnLayout P marks
  layout.map (TurnItem.toEvent marks false) ++ layout.map (TurnItem.toEvent marks true)

def cutIds {V : Type} (copy : Bool) (events : List (Event V)) : List Nat :=
  events.filterMap fun
    | .inject i _ => if copy then none else some i
    | .read i _ => if copy then some i else none
    | .edges _ _ => none

theorem cutIds_append {V : Type} (copy : Bool) (es fs : List (Event V)) :
    cutIds copy (es ++ fs) = cutIds copy es ++ cutIds copy fs :=
  List.filterMap_append

private theorem cutIds_layout (marks : Fin r → Mark n) (copy source : Bool)
    (items : List (TurnItem n r)) :
    cutIds copy (items.map (TurnItem.toEvent marks source)) =
      if copy = source then (items.filterMap TurnItem.cut?).map Fin.val else [] := by
  induction items with
  | nil => simp [cutIds]
  | cons item items ih =>
    cases item <;> cases copy <;> cases source <;>
      simp_all [cutIds, TurnItem.toEvent, TurnItem.cut?, List.filterMap_cons]

theorem cutIds_twoCopyEvents (copy : Bool) (P : Input n) (marks : Fin r → Mark n) :
    cutIds copy (twoCopyEvents P marks) = (orderedMarks marks).map Fin.val := by
  cases copy <;> simp [twoCopyEvents, cutIds_append, cutIds_layout, turnLayout,
    (mergeLayout_projections P marks (schedule P) (orderedMarks marks)).2]

theorem cutIds_twoCopyEvents_nodup (copy : Bool) (P : Input n) (marks : Fin r → Mark n) :
    (cutIds copy (twoCopyEvents P marks)).Nodup := by
  rw [cutIds_twoCopyEvents]
  exact ((orderedMarks_perm marks).nodup_iff.mpr (List.nodup_finRange r)).map Fin.val_injective

/-- The marked point lookup used by a trace proof. A default is immaterial
    because every emitted mark identifier is in range. -/
def indexedPoint (marks : Fin r → Mark n) (default : Fin n) (i : Nat) : Fin n :=
  if hi : i < r then (marks ⟨i, hi⟩).point else default

def Event.MarkPoint {V : Type} (start : Nat → V) (maxMark : Nat) : Event V → Prop
  | .inject i v | .read i v => i < maxMark ∧ start i = v
  | .edges _ _ => True

theorem twoCopyEvents_markPoint (P : Input n) (marks : Fin r → Mark n) (default : Fin n)
    {event : Event (Fin n)} (h : event ∈ twoCopyEvents P marks) :
    event.MarkPoint (indexedPoint marks default) r := by
  unfold twoCopyEvents at h
  rcases List.mem_append.mp h with hs | hs <;>
    obtain ⟨item, _, rfl⟩ := List.mem_map.mp hs <;>
    cases item <;> simp [TurnItem.toEvent, Event.MarkPoint, indexedPoint, Fin.isLt]

def taggedEdges {V : Type} (events : List (Event V)) : List (Bool × Edge V) :=
  events.flatMap fun
    | .edges copy block => block.map (fun e => (copy, e))
    | _ => []

theorem taggedEdges_append {V : Type} (xs ys : List (Event V)) :
    taggedEdges (xs ++ ys) = taggedEdges xs ++ taggedEdges ys :=
  List.flatMap_append

@[simp] theorem taggedEdges_inject_cons {V : Type} (i : Nat) (v : V) (es : List (Event V)) :
    taggedEdges (Event.inject i v :: es) = taggedEdges es := rfl

@[simp] theorem taggedEdges_read_cons {V : Type} (i : Nat) (v : V) (es : List (Event V)) :
    taggedEdges (Event.read i v :: es) = taggedEdges es := rfl

@[simp] theorem taggedEdges_edge_cons {V : Type} (copy : Bool) (block : List (Edge V))
    (es : List (Event V)) :
    taggedEdges (Event.edges copy block :: es) =
      block.map (fun e => (copy, e)) ++ taggedEdges es := rfl

private theorem taggedEdges_layout (marks : Fin r → Mark n) (copy : Bool)
    (items : List (TurnItem n r)) :
    taggedEdges (items.map (TurnItem.toEvent marks copy)) =
      (items.filterMap TurnItem.edges?).flatten.map (fun e => (copy, e)) := by
  induction items with
  | nil => rfl
  | cons item items ih =>
    cases item with
    | cut i => cases copy <;> simpa [TurnItem.toEvent, List.filterMap_cons, TurnItem.edges?] using ih
    | edges b =>
      simp only [List.map_cons, TurnItem.toEvent, taggedEdges_edge_cons, List.filterMap_cons,
        TurnItem.edges?, List.flatten_cons, List.map_append, ih]

theorem taggedEdges_twoCopyEvents (P : Input n) (marks : Fin r → Mark n) :
    taggedEdges (twoCopyEvents P marks) =
      (schedule P).flatten.map (fun e => (false, e)) ++
        (schedule P).flatten.map (fun e => (true, e)) := by
  simp only [twoCopyEvents, taggedEdges_append, taggedEdges_layout, turnLayout,
    (mergeLayout_projections P marks (schedule P) (orderedMarks marks)).1]

theorem taggedEdges_twoCopyEvents_nodup (P : Input n) (marks : Fin r → Mark n) :
    (taggedEdges (twoCopyEvents P marks)).Nodup := by
  rw [taggedEdges_twoCopyEvents, List.nodup_append']
  have h := Directions.schedule_flatten_nodup P
  exact ⟨h.map (fun _ _ he => congrArg Prod.snd he), h.map (fun _ _ he => congrArg Prod.snd he),
    by
      rintro e he₀ he₁
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp he₀
      obtain ⟨v, _, he⟩ := List.mem_map.mp he₁
      simpa using congrArg Prod.fst he⟩

end ConvexLean.PackedCounts
