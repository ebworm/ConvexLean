import ConvexLean.PackedBatchCorrectness

/-! A marked return uses exactly the interval between its injection and read.
These lemmas identify enumeration membership with one choice per block in
that interval. -/

namespace ConvexLean.PackedCounts

open Scan (Edge Path)

variable {V : Type} [DecidableEq V]

def ExactRows (start : V) (i : Nat) (blocks : List (List (TaggedEdge V)))
    (rows : HistoryTable V) : Prop :=
  ∀ v length trace, trace ∈ rows v i length ↔
    trace.length = length ∧ Path start v (trace.map Prod.snd) ∧ TraceSelected blocks trace

theorem historyBlock_exact {start : V} {i : Nat} {blocks : List (List (TaggedEdge V))}
    {src : HistoryTable V} (h : ExactRows start i blocks src) (copy : Bool) (edges : List (Edge V)) :
    ExactRows start i (blocks ++ [tagGroup copy edges]) (historyBlock copy src edges) := by
  intro v length trace
  rw [historyBlock_out]
  constructor
  · intro htrace
    rcases List.mem_append.mp htrace with hOld | hNew
    · obtain ⟨hl, hp, hs⟩ := (h v length trace).mp hOld
      exact ⟨hl, hp, hs.skip⟩
    · obtain ⟨e, he, hm⟩ := List.mem_flatMap.mp hNew
      obtain ⟨rfl, hlen, prev, hp, rfl⟩ := (mem_historyExtension copy src e v i length trace).mp hm
      obtain ⟨hsize, hpath, hsel⟩ := (h e.1 (length - 1) prev).mp hp
      refine ⟨?_, ?_, hsel.take (List.mem_map_of_mem (f := fun e => (copy, e)) (List.mem_reverse.mp he))⟩
      · rw [List.length_append, List.length_singleton, hsize]
        omega
      · simpa only [List.map_append, List.map_cons, List.map_nil] using hpath.take (e := e)
  · rintro ⟨hlen, hp, hsel⟩
    rcases TraceSelected.snoc_iff.mp hsel with hOld | ⟨e, hem, old, rfl, hOld⟩
    · exact List.mem_append_left _ ((h v length trace).mpr ⟨hlen, hp, hOld⟩)
    · obtain ⟨edge, hedge, rfl⟩ := List.mem_map.mp hem
      rw [List.map_append, List.map_cons, List.map_nil] at hp
      obtain ⟨rfl, hpOld⟩ := Scan.Path.snoc_iff.mp hp
      simp only [List.length_append, List.length_singleton] at hlen
      have hi := (h edge.1 (length - 1) old).mpr ⟨by omega, hpOld, hOld⟩
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨edge, List.mem_reverse.mpr hedge,
        (mem_historyExtension copy src edge edge.2 i length _).mpr ⟨rfl, by omega, old, hi, rfl⟩⟩

theorem TraceSelected.nil_iff {trace : History V} : TraceSelected [] trace ↔ trace = [] := by
  constructor
  · intro h
    exact List.map_eq_nil_iff.mp (Scan.Selected.nil_iff.mp h)
  · rintro rfl
    exact TraceSelected.empty []

theorem historyInject_exact (s : HistoryState V) (i : Nat) (p : V)
    (hclear : ∀ v length, s.table v i length = []) :
    ExactRows p i [] (historyStep (Event.inject i p) s).table := by
  intro v length trace
  simp only [historyStep, historyInject, hclear, List.nil_append, true_and, TraceSelected.nil_iff]
  constructor
  · intro h
    by_cases hnew : v = p ∧ length = 0
    · simp [hnew] at h
      obtain rfl := h
      exact ⟨hnew.2.symm, Scan.Path.nil_iff.mpr hnew.1, rfl⟩
    · simp [hnew] at h
  · rintro ⟨hlen, hp, rfl⟩
    simp [← hlen, Scan.Path.nil_iff.mp hp]

theorem historyFold_exact_noInject {start : V} {i : Nat} {blocks : List (List (TaggedEdge V))}
    {s : HistoryState V} (h : ExactRows start i blocks s.table) (events : List (Event V))
    (hnone : i ∉ cutIds false events) :
    ExactRows start i (blocks ++ taggedBlocks events)
      (events.foldl (fun s e => historyStep e s) s).table := by
  induction events generalizing blocks s with
  | nil => simpa [taggedBlocks] using h
  | cons e es ih =>
    have hcuts : cutIds false (e :: es) = cutIds false [e] ++ cutIds false es :=
      cutIds_append false [e] es
    rw [hcuts] at hnone
    have hfirst : ExactRows start i (blocks ++ taggedBlocks [e]) (historyStep e s).table := by
      cases e with
      | inject j v =>
        have hne : i ≠ j := fun he => hnone (List.mem_append_left _ (by simpa [he]))
        intro w length trace
        simpa [historyStep, historyInject, hne] using h w length trace
      | edges copy es => simpa [historyStep] using historyBlock_exact h copy es
      | read j v => simpa [historyStep] using h
    have hgroups : taggedBlocks (e :: es) = taggedBlocks [e] ++ taggedBlocks es :=
      taggedBlocks_append [e] es
    rw [hgroups, ← List.append_assoc, List.foldl_cons]
    exact ih hfirst (fun hm => hnone (List.mem_append_right _ hm))

theorem historyFold_noRead (events : List (Event V)) (s : HistoryState V) (i j length : Nat)
    (hnone : j ∉ cutIds true events) :
    (events.foldl (fun s e => historyStep e s) s).returned i j length = s.returned i j length := by
  induction events generalizing s with
  | nil => rfl
  | cons e es ih =>
    have hcuts : cutIds true (e :: es) = cutIds true [e] ++ cutIds true es :=
      cutIds_append true [e] es
    rw [hcuts] at hnone
    rw [List.foldl_cons, ih _ (fun hm => hnone (List.mem_append_right _ hm))]
    cases e with
    | inject k v => rfl
    | edges copy block => rfl
    | read k v =>
      have hne : j ≠ k := fun he => hnone (List.mem_append_left _ (by simp [he]))
      simp [historyStep, historyRead, hne]

theorem history_window_exact (before middle after : List (Event V)) (i j : Nat) (p q : V)
    (hstart : ∀ v length, (historyRun before).table v i length = [])
    (hread : ∀ length, (historyRun (before ++ Event.inject i p :: middle)).returned i j length = [])
    (hmid : i ∉ cutIds false middle) (hend : j ∉ cutIds true after)
    (length : Nat) (trace : History V) :
    trace ∈ (historyRun (before ++ Event.inject i p :: (middle ++ Event.read j q :: after))).returned i j length ↔
      trace.length = length ∧ Path p q (trace.map Prod.snd) ∧ TraceSelected (taggedBlocks middle) trace := by
  let active := historyStep (Event.inject i p) (historyRun before)
  let atRead := middle.foldl (fun s e => historyStep e s) active
  have hcount (length : Nat) : atRead.returned i j length = [] := by
    simpa only [historyRun, List.foldl_append, List.foldl_cons, active, atRead] using hread length
  have hexact : ExactRows p i (taggedBlocks middle) atRead.table := by
    simpa only [atRead, List.nil_append] using
      historyFold_exact_noInject (historyInject_exact (historyRun before) i p hstart) middle hmid
  simp only [historyRun, List.foldl_append, List.foldl_cons]
  change trace ∈ (after.foldl (fun s e => historyStep e s) (historyStep (Event.read j q) atRead)).returned i j length ↔ _
  rw [historyFold_noRead after _ i j length hend]
  simpa [historyStep, historyRead, hcount length] using hexact q length trace

noncomputable def markedGroups {n : Nat} (P : Input n) (mark : Mark n) : List (List (Edge (Fin n))) :=
  (Directions.schedule P).dropWhile (blockBefore P mark.slope) ++
    (Directions.schedule P).takeWhile (blockBefore P mark.slope)

theorem twoCopyEvents_window {n r : Nat} (P : Input n) (marks : Fin r → Mark n) (i : Fin r) :
    ∃ before middle after,
      twoCopyEvents P marks = before ++ Event.inject i.val (marks i).point ::
        (middle ++ Event.read i.val (marks i).point :: after) ∧
      (taggedBlocks middle).map (List.map Prod.snd) = markedGroups P (marks i) := by
  obtain ⟨pre, post, he, hpre, hpost⟩ := turnLayout_split_cut P marks i
  refine ⟨pre.map (TurnItem.toEvent marks false),
    post.map (TurnItem.toEvent marks false) ++ pre.map (TurnItem.toEvent marks true),
    post.map (TurnItem.toEvent marks true), ?_, ?_⟩
  · simp [twoCopyEvents, he, TurnItem.toEvent, List.map_append, List.append_assoc]
  · simp [taggedBlocks_append, taggedBlocks_layout, hpre, hpost, markedGroups, tagGroup,
      List.map_map, Function.comp_def]

private theorem cutIds_fresh_around (copy : Bool) (before after : List (Event V))
    (event : Event V) (i : Nat) (hi : cutIds copy [event] = [i])
    (h : (cutIds copy (before ++ event :: after)).Nodup) :
    i ∉ cutIds copy before ∧ i ∉ cutIds copy after := by
  have he : cutIds copy (before ++ event :: after) =
      cutIds copy before ++ i :: cutIds copy after := by
    change cutIds copy (before ++ ([event] ++ after)) = _
    rw [cutIds_append, cutIds_append, hi]
    rfl
  rw [he] at h
  exact ⟨fun hm => (List.nodup_append'.mp h).2.2 hm (List.mem_cons_self ..),
    (List.nodup_cons.mp h.of_append_right).1⟩

theorem twoCopy_self_count_positive_iff {n r : Nat} (P : Input n) (marks : Fin r → Mark n) (i : Fin r)
    (length : Nat) :
    0 < (coefficientRun (twoCopyEvents P marks)).returned i.val i.val length ↔
      ∃ path, Scan.Walk (marks i).point (markedGroups P (marks i)) (marks i).point path ∧
        path.length = length := by
  obtain ⟨before, middle, after, he, hblocks⟩ := twoCopyEvents_window P marks i
  let p := (marks i).point
  let atRead := before ++ Event.inject i.val p :: middle
  have hCut := cutIds_twoCopyEvents_nodup false P marks
  have hRead := cutIds_twoCopyEvents_nodup true P marks
  have hReadSplit : twoCopyEvents P marks = atRead ++ Event.read i.val p :: after := by
    simpa [atRead, p, List.append_assoc] using he
  rw [he] at hCut
  rw [hReadSplit] at hRead
  obtain ⟨hFresh, hNoLaterInject⟩ := cutIds_fresh_around false before
    (middle ++ Event.read i.val p :: after) (Event.inject i.val p) i.val rfl hCut
  obtain ⟨hFreshRead, hNoLaterRead⟩ := cutIds_fresh_around true atRead after
    (Event.read i.val p) i.val rfl hRead
  have hMid : i.val ∉ cutIds false middle := fun hm => hNoLaterInject (by
    rw [cutIds_append]
    exact List.mem_append_left _ hm)
  have hBefore := twoCopy_historyRun_valid_prefix P marks p he
  have hAtRead := twoCopy_historyRun_valid_prefix P marks p hReadSplit
  have hWindow (trace : History (Fin n)) := history_window_exact before middle after i.val i.val p p
    (hBefore.beforeStart i.val hFresh) (hAtRead.beforeRead i.val hFreshRead i.val)
    hMid hNoLaterRead length trace
  rw [← historyRun_counts]
  change 0 < ((historyRun (twoCopyEvents P marks)).returned i.val i.val length).length ↔ _
  rw [he, List.length_pos_iff_exists_mem]
  constructor
  · rintro ⟨trace, ht⟩
    obtain ⟨hl, hp, hs⟩ := (hWindow trace).mp ht
    exact ⟨trace.map Prod.snd, ⟨hblocks ▸ hs.erase_all_tags, hp⟩, by simpa using hl⟩
  · rintro ⟨path, ⟨hs, hp⟩, hl⟩
    obtain ⟨trace, hmap, htrace⟩ := TraceSelected.lift (hblocks.symm ▸ hs)
    have hlen : trace.length = length := by
      simpa [List.length_map, hl] using congrArg List.length hmap
    exact ⟨trace, (hWindow trace).mpr ⟨hlen, hmap.symm ▸ hp, htrace⟩⟩

end ConvexLean.PackedCounts
