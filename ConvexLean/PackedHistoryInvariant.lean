import ConvexLean.PackedHistories

/-! A trace chooses at most one tagged edge from every direction block.
Distinct tags ensure that path extension does not duplicate an earlier trace. -/

namespace ConvexLean.PackedCounts

open Scan (Edge Path Selected)

variable {V : Type} [DecidableEq V]

abbrev TaggedEdge (V : Type) := Bool × Edge V

def tagGroup (copy : Bool) (edges : List (Edge V)) : List (TaggedEdge V) :=
  edges.map fun e => (copy, e)

def taggedBlocks (events : List (Event V)) : List (List (TaggedEdge V)) :=
  events.filterMap fun
    | .edges copy block => some (tagGroup copy block)
    | _ => none

theorem taggedBlocks_append (es fs : List (Event V)) :
    taggedBlocks (es ++ fs) = taggedBlocks es ++ taggedBlocks fs :=
  List.filterMap_append

@[simp] theorem taggedBlocks_inject (i : Nat) (v : V) :
    taggedBlocks [Event.inject i v] = [] := rfl

@[simp] theorem taggedBlocks_read (i : Nat) (v : V) :
    taggedBlocks [Event.read i v] = [] := rfl

@[simp] theorem taggedBlocks_edges (copy : Bool) (block : List (Edge V)) :
    taggedBlocks [Event.edges copy block] = [tagGroup copy block] := rfl

theorem taggedBlocks_flatten (events : List (Event V)) :
    (taggedBlocks events).flatten = taggedEdges events := by
  induction events with
  | nil => rfl
  | cons e es ih =>
    change (taggedBlocks ([e] ++ es)).flatten = taggedEdges ([e] ++ es)
    rw [taggedBlocks_append, taggedEdges_append, List.flatten_append, ih]
    cases e <;> simp [tagGroup, taggedEdges]

theorem taggedBlocks_layout {n r : Nat} (marks : Fin r → Mark n) (copy : Bool)
    (items : List (TurnItem n r)) :
    taggedBlocks (items.map (TurnItem.toEvent marks copy)) =
      (items.filterMap TurnItem.edges?).map (tagGroup copy) := by
  induction items with
  | nil => rfl
  | cons item items ih =>
    change taggedBlocks ([item.toEvent marks copy] ++ items.map (TurnItem.toEvent marks copy)) = _
    rw [taggedBlocks_append, ih]
    cases item <;> cases copy <;>
      simp [TurnItem.toEvent, TurnItem.edges?, List.filterMap_cons]

theorem taggedBlocks_twoCopyEvents {n r : Nat} (P : Input n) (marks : Fin r → Mark n) :
    taggedBlocks (twoCopyEvents P marks) =
      (Directions.schedule P).map (tagGroup false) ++ (Directions.schedule P).map (tagGroup true) := by
  simp only [twoCopyEvents, taggedBlocks_append, taggedBlocks_layout, turnLayout,
    (mergeLayout_projections P marks (Directions.schedule P) (orderedMarks marks)).1]

private def exposeCopy (e : TaggedEdge V) : Edge (Bool × V) :=
  ((e.1, e.2.1), (e.1, e.2.2))

private theorem exposeCopy_injective : Function.Injective (exposeCopy (V := V)) := by
  intro a b h
  exact Prod.ext (congrArg (fun x => x.1.1) h)
    (Prod.ext (congrArg (fun x => x.1.2) h) (congrArg (fun x => x.2.2) h))

def TraceSelected (blocks : List (List (TaggedEdge V))) (trace : History V) : Prop :=
  Selected (blocks.map (List.map exposeCopy)) (trace.map exposeCopy)

namespace TraceSelected

theorem skip {blocks : List (List (TaggedEdge V))} {b : List (TaggedEdge V)} {trace : History V}
    (h : TraceSelected blocks trace) : TraceSelected (blocks ++ [b]) trace := by
  unfold TraceSelected
  simpa only [List.map_append, List.map_cons, List.map_nil] using Selected.skip h

theorem take {blocks : List (List (TaggedEdge V))} {b : List (TaggedEdge V)} {trace : History V}
    {e : TaggedEdge V} (he : e ∈ b) (h : TraceSelected blocks trace) :
    TraceSelected (blocks ++ [b]) (trace ++ [e]) := by
  unfold TraceSelected
  simpa only [List.map_append, List.map_cons, List.map_nil] using
    Selected.take (List.mem_map_of_mem (f := exposeCopy) he) h

theorem empty (blocks : List (List (TaggedEdge V))) : TraceSelected blocks ([] : History V) := by
  induction blocks using List.reverseRecOn with
  | nil => exact Selected.nil
  | append_singleton bs b ih => exact ih.skip

theorem append_skip {blocks : List (List (TaggedEdge V))} {trace : History V}
    (h : TraceSelected blocks trace) (tail : List (List (TaggedEdge V))) :
    TraceSelected (blocks ++ tail) trace := by
  induction tail using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton bs b ih => simpa only [List.append_assoc] using ih.skip (b := b)

theorem snoc_iff {blocks : List (List (TaggedEdge V))} {b : List (TaggedEdge V)} {trace : History V} :
    TraceSelected (blocks ++ [b]) trace ↔
      TraceSelected blocks trace ∨ ∃ e ∈ b, ∃ old, trace = old ++ [e] ∧ TraceSelected blocks old := by
  constructor
  · intro h
    have hencoded : Selected (blocks.map (List.map exposeCopy) ++ [b.map exposeCopy]) (trace.map exposeCopy) := by
      simpa only [TraceSelected, List.map_append, List.map_cons, List.map_nil] using h
    rcases Selected.snoc_iff.mp hencoded with hOld | ⟨tag, htag, old, heq, hOld⟩
    · exact Or.inl hOld
    · obtain ⟨e, hblock, rfl⟩ := List.mem_map.mp htag
      cases trace using List.reverseRecOn with
      | nil => simp at heq
      | append_singleton rest z =>
        simp only [List.map_append, List.map_cons, List.map_nil, List.append_singleton_inj] at heq
        obtain ⟨rfl, het⟩ := heq
        have hze : z = e := exposeCopy_injective het
        subst z
        exact Or.inr ⟨e, hblock, rest, rfl, hOld⟩
  · rintro (h | ⟨e, he, old, rfl, h⟩)
    · exact h.skip
    · exact h.take he

theorem split {first second : List (List (TaggedEdge V))} {trace : History V}
    (h : TraceSelected (first ++ second) trace) :
    ∃ a b, trace = a ++ b ∧ TraceSelected first a ∧ TraceSelected second b := by
  induction second using List.reverseRecOn generalizing trace with
  | nil =>
    exact ⟨trace, [], by simp, by simpa using h, empty []⟩
  | append_singleton bs next ih =>
    rw [← List.append_assoc] at h
    rcases snoc_iff.mp h with h | ⟨e, he, old, rfl, h⟩
    · obtain ⟨a, b, rfl, ha, hb⟩ := ih h
      exact ⟨a, b, rfl, ha, hb.skip⟩
    · obtain ⟨a, b, heq, ha, hb⟩ := ih ‹TraceSelected (first ++ bs) old›
      exact ⟨a, b ++ [e], by rw [heq, List.append_assoc], ha, hb.take he⟩

private theorem selected_map {W Z : Type} (f : Edge W → Edge Z)
    {gs : List (List (Edge W))} {path : List (Edge W)} (h : Selected gs path) :
    Selected (gs.map (List.map f)) (path.map f) := by
  induction gs using List.reverseRecOn generalizing path with
  | nil =>
    obtain rfl := Selected.nil_iff.mp h
    exact Selected.nil
  | append_singleton gs g ih =>
    simp only [List.map_append, List.map_cons, List.map_nil]
    rcases Selected.snoc_iff.mp h with hp | ⟨e, he, old, rfl, hp⟩
    · exact (ih hp).skip
    · rw [List.map_append, List.map_cons, List.map_nil]
      exact (ih hp).take (List.mem_map_of_mem (f := f) he)

theorem erase_all_tags {blocks : List (List (TaggedEdge V))} {trace : History V}
    (h : TraceSelected blocks trace) :
    Selected (blocks.map (List.map Prod.snd)) (trace.map Prod.snd) := by
  let erase : Edge (Bool × V) → Edge V := fun e => (e.1.2, e.2.2)
  have he := selected_map erase h
  simpa [erase, exposeCopy, List.map_map, Function.comp_def] using he

theorem erase_tags {blocks : List (List (Edge V))} {trace : History V} {copy : Bool}
    (h : TraceSelected (blocks.map (tagGroup copy)) trace) :
    Selected blocks (trace.map Prod.snd) := by
  simpa [tagGroup, List.map_map, Function.comp_def] using h.erase_all_tags

theorem lift {blocks : List (List (TaggedEdge V))} {path : List (Edge V)}
    (h : Selected (blocks.map (List.map Prod.snd)) path) :
    ∃ trace, trace.map Prod.snd = path ∧ TraceSelected blocks trace := by
  induction blocks using List.reverseRecOn generalizing path with
  | nil =>
    obtain rfl := Selected.nil_iff.mp h
    exact ⟨[], rfl, empty []⟩
  | append_singleton bs b ih =>
    simp only [List.map_append, List.map_cons, List.map_nil] at h
    rcases Selected.snoc_iff.mp h with hOld | ⟨e, he, old, rfl, hOld⟩
    · obtain ⟨trace, he, hs⟩ := ih hOld
      exact ⟨trace, he, hs.skip⟩
    · obtain ⟨tag, ht, rfl⟩ := List.mem_map.mp he
      obtain ⟨trace, hmap, hs⟩ := ih hOld
      exact ⟨trace ++ [tag], by simp [hmap], hs.take ht⟩

private theorem selected_subset {W : Type} {bs : List (List (Edge W))} {es : List (Edge W)}
    (h : Selected bs es) : es ⊆ bs.flatten := by
  induction bs using List.reverseRecOn generalizing es with
  | nil => rw [Selected.nil_iff.mp h]; exact List.nil_subset _
  | append_singleton bs b ih =>
    rcases Selected.snoc_iff.mp h with hOld | ⟨e, he, old, rfl, hOld⟩
    · intro a ha
      simp [ih hOld ha]
    · intro a ha
      rcases List.mem_append.mp ha with ho | hnew
      · simp [ih hOld ho]
      · obtain rfl := List.mem_singleton.mp hnew
        simp [he]

theorem subset {blocks : List (List (TaggedEdge V))} {trace : History V}
    (h : TraceSelected blocks trace) : trace ⊆ blocks.flatten := by
  intro e he
  have he' := selected_subset h (List.mem_map_of_mem (f := exposeCopy) he)
  rw [← List.map_flatten] at he'
  obtain ⟨f, hf, hef⟩ := List.mem_map.mp he'
  exact exposeCopy_injective hef ▸ hf

end TraceSelected

structure TraceCellValid (start stop : V) (length : Nat) (blocks : List (List (TaggedEdge V)))
    (cell : List (History V)) : Prop where
  nodup : cell.Nodup
  valid : ∀ trace ∈ cell, trace.length = length ∧ Path start stop (trace.map Prod.snd) ∧
    TraceSelected blocks trace

theorem TraceCellValid.skip {start stop : V} {length : Nat}
    {blocks : List (List (TaggedEdge V))} {cell : List (History V)}
    (h : TraceCellValid start stop length blocks cell) (next : List (TaggedEdge V)) :
    TraceCellValid start stop length (blocks ++ [next]) cell :=
  ⟨h.nodup, fun trace hm =>
    let old := h.valid trace hm
    ⟨old.1, old.2.1, old.2.2.skip⟩⟩

theorem historyBlock_valid (start : Nat → V) (blocks : List (List (TaggedEdge V)))
    (copy : Bool) (edges : List (Edge V)) (src : HistoryTable V)
    (hprev : ∀ v i length, TraceCellValid (start i) v length blocks (src v i length))
    (hunique : (blocks.flatten ++ tagGroup copy edges).Nodup)
    (v : V) (i length : Nat) :
    TraceCellValid (start i) v length (blocks ++ [tagGroup copy edges])
      (historyBlock copy src edges v i length) := by
  obtain ⟨_, htag, hdisjoint⟩ := List.nodup_append'.mp hunique
  rw [historyBlock_out]
  constructor
  · apply (hprev v i length).nodup.append
    · apply List.nodup_flatMap.mpr
      constructor
      · intro e _
        unfold historyExtension
        split
        · exact (hprev e.1 i (length - 1)).nodup.map (fun _ _ he => List.append_cancel_right he)
        · exact List.nodup_nil
      · have hn : edges.reverse.Nodup := List.nodup_reverse.mpr (htag.of_map _)
        exact hn.imp (by
          intro e f hne trace he hf
          obtain ⟨_, _, a, _, ha⟩ := (mem_historyExtension copy src e v i length trace).mp he
          obtain ⟨_, _, b, _, hb⟩ := (mem_historyExtension copy src f v i length trace).mp hf
          exact hne (congrArg Prod.snd (List.append_singleton_inj.mp (ha.trans hb.symm)).2))
    · intro trace hOld hNew
      obtain ⟨e, he, htrace⟩ := List.mem_flatMap.mp hNew
      obtain ⟨_, _, prev, _, rfl⟩ := (mem_historyExtension copy src e v i length trace).mp htrace
      have hfrom := (hprev v i length).valid _ hOld
      exact hdisjoint (hfrom.2.2.subset (by simp))
        (List.mem_map_of_mem (f := fun e => (copy, e)) (List.mem_reverse.mp he))
  · intro trace h
    rcases List.mem_append.mp h with hOld | hNew
    · exact ((hprev v i length).skip (tagGroup copy edges)).valid trace hOld
    · obtain ⟨e, he, htrace⟩ := List.mem_flatMap.mp hNew
      obtain ⟨rfl, hlen, prev, hp, rfl⟩ := (mem_historyExtension copy src e v i length trace).mp htrace
      obtain ⟨hsize, hpath, hsel⟩ := (hprev e.1 i (length - 1)).valid prev hp
      refine ⟨?_, ?_, hsel.take (List.mem_map_of_mem (f := fun e => (copy, e)) (List.mem_reverse.mp he))⟩
      · rw [List.length_append, List.length_singleton, hsize]
        omega
      · simpa only [List.map_append, List.map_cons, List.map_nil] using hpath.take (e := e)

@[simp] theorem cutIds_inject_singleton (copy : Bool) (i : Nat) (v : V) :
    cutIds copy [Event.inject i v] = if copy then [] else [i] := by cases copy <;> rfl

@[simp] theorem cutIds_read_singleton (copy : Bool) (i : Nat) (v : V) :
    cutIds copy [Event.read i v] = if copy then [i] else [] := by cases copy <;> rfl

@[simp] theorem cutIds_edges_singleton (copy copy' : Bool) (block : List (Edge V)) :
    cutIds copy [Event.edges copy' block] = [] := rfl

structure HistoryRunValid (start : Nat → V) (events : List (Event V)) (s : HistoryState V) : Prop where
  table : ∀ v i length,
    TraceCellValid (start i) v length (taggedBlocks events) (s.table v i length)
  beforeStart : ∀ i ∉ cutIds false events, ∀ v length, s.table v i length = []
  returned : ∀ i j length,
    TraceCellValid (start i) (start j) length (taggedBlocks events) (s.returned i j length)
  beforeRead : ∀ j ∉ cutIds true events, ∀ i length, s.returned i j length = []

private theorem HistoryRunValid.inject {start : Nat → V} {es : List (Event V)}
    {s : HistoryState V} (h : HistoryRunValid start es s) (i : Nat) (p : V)
    (hpoint : start i = p) (hfresh : i ∉ cutIds false es) :
    HistoryRunValid start (es ++ [Event.inject i p]) (historyStep (Event.inject i p) s) := by
  constructor
  · intro v j length
    by_cases hnew : v = p ∧ j = i ∧ length = 0
    · obtain ⟨hv, hj, hl⟩ := hnew
      subst v
      subst j
      subst length
      simp [historyStep, historyInject, h.beforeStart i hfresh, taggedBlocks_append]
      refine ⟨by simp, ?_⟩
      intro trace htrace
      obtain rfl := List.mem_singleton.mp htrace
      exact ⟨rfl, Path.nil_iff.mpr hpoint.symm, TraceSelected.empty _⟩
    · simpa [taggedBlocks_append, historyStep, historyInject, hnew] using h.table v j length
  · intro j hj v length
    simp only [cutIds_append, cutIds_inject_singleton, Bool.false_eq_true, ite_false, List.mem_append,
      List.mem_singleton] at hj
    have hOld : j ∉ cutIds false es := fun hm => hj (Or.inl hm)
    have hNe : j ≠ i := fun he => hj (Or.inr he)
    simp [historyStep, historyInject, h.beforeStart j hOld, hNe]
  · simpa [historyStep, taggedBlocks_append] using h.returned
  · simpa [historyStep, cutIds_append] using h.beforeRead

private theorem HistoryRunValid.read {start : Nat → V} {es : List (Event V)}
    {s : HistoryState V} (h : HistoryRunValid start es s) (j : Nat) (p : V)
    (hpoint : start j = p) (hfresh : j ∉ cutIds true es) :
    HistoryRunValid start (es ++ [Event.read j p]) (historyStep (Event.read j p) s) := by
  constructor
  · simpa [historyStep, taggedBlocks_append] using h.table
  · simpa [historyStep, cutIds_append] using h.beforeStart
  · intro i k length
    by_cases hk : k = j
    · subst k
      simpa [historyStep, historyRead, taggedBlocks_append, h.beforeRead j hfresh, hpoint] using
        h.table p i length
    · simpa [historyStep, historyRead, taggedBlocks_append, hk] using h.returned i k length
  · intro k hk i length
    simp only [cutIds_append, cutIds_read_singleton, ite_true, List.mem_append, List.mem_singleton] at hk
    have hOld : k ∉ cutIds true es := fun hm => hk (Or.inl hm)
    have hNe : k ≠ j := fun he => hk (Or.inr he)
    simp [historyStep, historyRead, h.beforeRead k hOld, hNe]

private theorem HistoryRunValid.edges {start : Nat → V} {es : List (Event V)}
    {s : HistoryState V} (h : HistoryRunValid start es s) (copy : Bool) (edges : List (Edge V))
    (hunique : (taggedEdges (es ++ [Event.edges copy edges])).Nodup) :
    HistoryRunValid start (es ++ [Event.edges copy edges]) (historyStep (Event.edges copy edges) s) := by
  constructor
  · intro v i length
    have htag : ((taggedBlocks es).flatten ++ tagGroup copy edges).Nodup := by
      simpa [taggedEdges_append, taggedBlocks_flatten, tagGroup,
        show taggedEdges ([] : List (Event V)) = [] from rfl] using hunique
    simpa [taggedBlocks_append, historyStep] using
      historyBlock_valid start (taggedBlocks es) copy edges s.table h.table htag v i length
  · intro i hi v length
    have hi' : i ∉ cutIds false es := by simpa [cutIds_append] using hi
    have hnil (u : V) (len : Nat) := h.beforeStart i hi' u len
    simp only [historyStep, historyBlock_out, hnil, List.nil_append]
    have he (e : Edge V) : historyExtension copy s.table e v i length = [] := by
      simp [historyExtension, hnil]
    simp [he]
  · intro i j length
    simpa [historyStep, taggedBlocks_append] using (h.returned i j length).skip (tagGroup copy edges)
  · simpa [historyStep, cutIds_append] using h.beforeRead

theorem historyRun_valid (start : Nat → V) (marks : Nat) (events : List (Event V))
    (hunique : (taggedEdges events).Nodup)
    (hinject : (cutIds false events).Nodup) (hread : (cutIds true events).Nodup)
    (hpoints : ∀ e ∈ events, e.MarkPoint start marks) :
    HistoryRunValid start events (historyRun events) := by
  induction events using List.reverseRecOn with
  | nil =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v i length
      exact ⟨List.nodup_nil, by simp [historyRun, zeroHistory]⟩
    · intros
      rfl
    · intro i j length
      exact ⟨List.nodup_nil, by simp [historyRun, zeroHistory]⟩
    · intros
      rfl
  | append_singleton es e ih =>
    have hprev := ih
      ((taggedEdges_append es [e] ▸ hunique).of_append_left)
      ((cutIds_append false es [e] ▸ hinject).of_append_left)
      ((cutIds_append true es [e] ▸ hread).of_append_left)
      (fun f hf => hpoints f (List.mem_append_left _ hf))
    have hpoint := hpoints e (List.mem_append_right _ (List.mem_singleton_self e))
    have hstep : historyRun (es ++ [e]) = historyStep e (historyRun es) := by
      simp [historyRun, List.foldl_append]
    rw [hstep]
    cases e with
    | inject i v =>
      have hcut : (cutIds false es ++ [i]).Nodup := by simpa [cutIds_append] using hinject
      exact hprev.inject i v hpoint.2 (fun hm =>
        (List.nodup_append'.mp hcut).2.2 hm (List.mem_singleton_self i))
    | edges copy block => exact hprev.edges copy block hunique
    | read j v =>
      have hcut : (cutIds true es ++ [j]).Nodup := by simpa [cutIds_append] using hread
      exact hprev.read j v hpoint.2 (fun hm =>
        (List.nodup_append'.mp hcut).2.2 hm (List.mem_singleton_self j))

theorem twoCopy_historyRun_valid {n r : Nat} (P : Input n) (marks : Fin r → Mark n)
    (default : Fin n) :
    HistoryRunValid (indexedPoint marks default) (twoCopyEvents P marks) (historyRun (twoCopyEvents P marks)) :=
  historyRun_valid (indexedPoint marks default) r (twoCopyEvents P marks)
    (taggedEdges_twoCopyEvents_nodup P marks) (cutIds_twoCopyEvents_nodup false P marks)
    (cutIds_twoCopyEvents_nodup true P marks) (fun _ h => twoCopyEvents_markPoint P marks default h)

theorem twoCopy_historyRun_valid_prefix {n r : Nat} (P : Input n) (marks : Fin r → Mark n)
    (default : Fin n) {pre post : List (Event (Fin n))} (he : twoCopyEvents P marks = pre ++ post) :
    HistoryRunValid (indexedPoint marks default) pre (historyRun pre) := by
  have htag := taggedEdges_twoCopyEvents_nodup P marks
  have hstart := cutIds_twoCopyEvents_nodup false P marks
  have hstop := cutIds_twoCopyEvents_nodup true P marks
  rw [he, taggedEdges_append] at htag
  rw [he, cutIds_append] at hstart hstop
  apply historyRun_valid (indexedPoint marks default) r pre
    htag.of_append_left hstart.of_append_left hstop.of_append_left
  intro e hm
  exact twoCopyEvents_markPoint P marks default (by rw [he]; exact List.mem_append_left _ hm)

theorem twoCopy_pairCount_le {n r : Nat} (P : Input n) (marks : Fin r → Mark n)
    (default : Fin n) (i j length : Nat) :
    (coefficientRun (twoCopyEvents P marks)).returned i j length ≤ (2 * n) ^ length := by
  let histories := (historyRun (twoCopyEvents P marks)).returned i j length
  have hvalid := (twoCopy_historyRun_valid P marks default).returned i j length
  have hN := HistoryBound.card_twoCopy_histories (start := indexedPoint marks default i)
    length histories.toFinset
    (fun trace h => (hvalid.valid trace (List.mem_toFinset.mp h)).1)
    (fun trace h => ⟨_, (hvalid.valid trace (List.mem_toFinset.mp h)).2.1⟩)
  rw [List.toFinset_card_of_nodup hvalid.nodup] at hN
  rw [← historyRun_counts]
  exact hN

end ConvexLean.PackedCounts
