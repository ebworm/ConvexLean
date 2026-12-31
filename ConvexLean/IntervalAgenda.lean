import ConvexLean.IntervalEndpoints
import ConvexLean.SlopeDepth

/-! seen semantics of a sorted endpoint schedule. The active set contains
    exactly the intervals whose opening endpoint has appeared and whose
    closing endpoint has yet to appear. -/
noncomputable section
namespace ConvexLean.IntervalEndpoints

open Cost (Counted)
open IntervalActive (Id)
open IntervalPass (Change ValidChanges)
open StartWindows (sortedGroups)

variable {m n : Nat}

structure WellFormed (intervals : List (Interval m n)) : Prop where
  strict : ∀ a ∈ intervals, a.low < a.high
  unique : ∀ a ∈ intervals, ∀ b ∈ intervals,
    a.occurrence = b.occurrence → a.point = b.point → a = b
  nodup : intervals.Nodup

def Endpoint.occurrence (e : Endpoint m n) : Id m :=
  match e.change with
  | .opening id | .closing id => id

@[simp] theorem Interval.opening_occurrence (a : Interval m n) : a.opening.occurrence = a.occurrence := rfl

@[simp] theorem Interval.closing_occurrence (a : Interval m n) : a.closing.occurrence = a.occurrence := rfl

private theorem Interval.opening_ne_closing (a b : Interval m n) : a.opening ≠ b.closing := by
  intro h
  cases congrArg Endpoint.change h

private theorem endpoints_nodup {intervals : List (Interval m n)} (h : WellFormed intervals) :
    (endpoints intervals).out.Nodup := by
  rw [endpoints_out, List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro a _
    exact List.nodup_cons.mpr ⟨by simpa using a.opening_ne_closing a, by simp⟩
  · apply List.Pairwise.imp_of_mem _ h.nodup
    intro a b ha hb hNe e he hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he hf
    rcases he with rfl | rfl
    · rcases hf with hOpen | hClose
      · exact hNe (h.unique a ha b hb (congrArg Endpoint.occurrence hOpen) (congrArg Endpoint.point hOpen))
      · exact (a.opening_ne_closing b hClose).elim
    · rcases hf with hOpen | hClose
      · exact (b.opening_ne_closing a hOpen.symm).elim
      · exact hNe (h.unique a ha b hb (congrArg Endpoint.occurrence hClose) (congrArg Endpoint.point hClose))

private theorem endpoint_key_lt_of_point {a b : Endpoint m n} (h : a.point < b.point) :
    endpointKey a < endpointKey b := Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)

private theorem opening_key_lt_closing {a : Interval m n} (h : a.low < a.high) :
    endpointKey a.opening < endpointKey a.closing := Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, h⟩)

def inventory (intervals : List (Interval m n)) (seen : List (Endpoint m n)) : Finset (Id m) := by
  classical
  exact Finset.univ.filter fun id => ∃ a ∈ intervals, a.occurrence = id ∧ a.opening ∈ seen ∧ a.closing ∉ seen

theorem mem_inventory {intervals : List (Interval m n)} {seen : List (Endpoint m n)} {id : Id m} :
    id ∈ inventory intervals seen ↔ ∃ a ∈ intervals, a.occurrence = id ∧ a.opening ∈ seen ∧ a.closing ∉ seen := by
  classical
  simp [inventory]

@[simp] theorem inventory_nil (intervals : List (Interval m n)) : inventory intervals [] = ∅ := by
  classical
  ext id
  simp [mem_inventory]

private theorem opening_mem_endpoints {intervals : List (Interval m n)} {a : Interval m n} (ha : a ∈ intervals) :
    a.opening ∈ (endpoints intervals).out := by
  rw [endpoints_out]
  exact List.mem_flatMap.mpr ⟨a, ha, by simp⟩

private theorem closing_mem_endpoints {intervals : List (Interval m n)} {a : Interval m n} (ha : a ∈ intervals) :
    a.closing ∈ (endpoints intervals).out := by
  rw [endpoints_out]
  exact List.mem_flatMap.mpr ⟨a, ha, by simp⟩

theorem inventory_full {intervals : List (Interval m n)} {all : List (Endpoint m n)}
    (perm : all.Perm (endpoints intervals).out) : inventory intervals all = ∅ := by
  ext id
  simp only [mem_inventory, Finset.notMem_empty, iff_false]
  rintro ⟨a, ha, _, _, hNo⟩
  exact hNo (perm.mem_iff.mpr (closing_mem_endpoints ha))

private theorem earlier_in_prefix {seen suffix : List (Endpoint m n)} {e f : Endpoint m n}
    (hSorted : (seen ++ e :: suffix).Pairwise (fun a b => endpointKey a ≤ endpointKey b))
    (hMem : f ∈ seen ++ e :: suffix) (hKey : endpointKey f < endpointKey e) : f ∈ seen := by
  rcases List.mem_append.mp hMem with h | h
  · exact h
  · rcases List.mem_cons.mp h with rfl | hs
    · exact (lt_irrefl _ hKey).elim
    · have hTail := (List.pairwise_append.mp hSorted).2.1
      exact (((List.pairwise_cons.mp hTail).1 f hs).not_gt hKey).elim

private theorem later_not_in_prefix {seen suffix : List (Endpoint m n)} {e f : Endpoint m n}
    (hSorted : (seen ++ e :: suffix).Pairwise (fun a b => endpointKey a ≤ endpointKey b))
    (hKey : endpointKey e < endpointKey f) : f ∉ seen := by
  intro hf
  exact ((List.pairwise_append.mp hSorted).2.2 f hf e List.mem_cons_self).not_gt hKey

private theorem inventory_point {intervals : List (Interval m n)} {seen suffix : List (Endpoint m n)}
    {e : Endpoint m n} {a : Interval m n} (ha : a ∈ intervals)
    (hPerm : (seen ++ e :: suffix).Perm (endpoints intervals).out)
    (hSorted : (seen ++ e :: suffix).Pairwise (fun a b => endpointKey a ≤ endpointKey b))
    (hOpen : a.opening ∈ seen) (hClose : a.closing ∉ seen) : a.point = e.point := by
  rcases lt_trichotomy a.point e.point with hl | he | hr
  · exact (hClose (earlier_in_prefix hSorted (hPerm.mem_iff.mpr (closing_mem_endpoints ha))
      (endpoint_key_lt_of_point hl))).elim
  · exact he
  · exact (later_not_in_prefix hSorted (endpoint_key_lt_of_point hr) hOpen).elim

private theorem inventory_other {intervals : List (Interval m n)} {seen : List (Endpoint m n)}
    {e : Endpoint m n} {id : Id m} (hne : id ≠ e.occurrence) :
    id ∈ inventory intervals (seen ++ [e]) ↔ id ∈ inventory intervals seen := by
  simp only [mem_inventory, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨a, ha, hId, ho, hc⟩
    rcases ho with ho | ho
    · exact ⟨a, ha, hId, ho, fun hm => hc (Or.inl hm)⟩
    · exact (hne (hId.symm.trans (congrArg Endpoint.occurrence ho))).elim
  · rintro ⟨a, ha, hId, ho, hc⟩
    exact ⟨a, ha, hId, Or.inl ho, fun hm => hm.elim hc
      (fun he => hne (hId.symm.trans (congrArg Endpoint.occurrence he)))⟩

theorem event_transition {intervals : List (Interval m n)} (hf : WellFormed intervals)
    {seen suffix : List (Endpoint m n)} {e : Endpoint m n}
    (hPerm : (seen ++ e :: suffix).Perm (endpoints intervals).out)
    (hSorted : (seen ++ e :: suffix).Pairwise (fun a b => endpointKey a ≤ endpointKey b)) :
    e.change.Ready (inventory intervals seen) ∧
      e.change.apply (inventory intervals seen) = inventory intervals (seen ++ [e]) := by
  have hNodup := hPerm.nodup_iff.mpr (endpoints_nodup hf)
  have hNo : e ∉ seen := fun he => (List.nodup_append'.mp hNodup).2.2 he List.mem_cons_self
  have hEm : e ∈ (endpoints intervals).out := hPerm.mem_iff.mp (List.mem_append_right _ List.mem_cons_self)
  rw [endpoints_out] at hEm
  obtain ⟨a, ha, he⟩ := List.mem_flatMap.mp hEm
  rcases List.mem_cons.mp he with rfl | he
  · have hAbsent : a.occurrence ∉ inventory intervals seen := by
      intro hm
      obtain ⟨b, hb, hi, ho, hc⟩ := mem_inventory.mp hm
      have hp : b.point = a.point := inventory_point hb hPerm hSorted ho hc
      obtain rfl := hf.unique a ha b hb hi.symm hp.symm
      exact hNo ho
    have hPresent : a.occurrence ∈ inventory intervals (seen ++ [a.opening]) := by
      refine mem_inventory.mpr ⟨a, ha, rfl, by simp, ?_⟩
      intro hm
      rcases List.mem_append.mp hm with hBefore | hEqual
      · exact later_not_in_prefix hSorted (opening_key_lt_closing (hf.strict a ha)) hBefore
      · exact a.opening_ne_closing a (List.mem_singleton.mp hEqual).symm
    refine ⟨hAbsent, ?_⟩
    ext id
    by_cases he : id = a.occurrence
    · subst id
      exact ⟨fun _ => hPresent, fun _ => Finset.mem_insert_self ..⟩
    · have hOld := inventory_other (e := a.opening) (seen := seen) (intervals := intervals) he
      simpa [Change.apply, Interval.opening, he] using hOld.symm
  · obtain rfl := List.mem_singleton.mp he
    have hPresent : a.occurrence ∈ inventory intervals seen :=
      mem_inventory.mpr ⟨a, ha, rfl, earlier_in_prefix hSorted
        (hPerm.mem_iff.mpr (opening_mem_endpoints ha)) (opening_key_lt_closing (hf.strict a ha)), hNo⟩
    have hAbsent : a.occurrence ∉ inventory intervals (seen ++ [a.closing]) := by
      intro hm
      obtain ⟨b, hb, hi, ho, hc⟩ := mem_inventory.mp hm
      have ho' : b.opening ∈ seen := by
        rcases List.mem_append.mp ho with ho | ho
        · exact ho
        · exact (b.opening_ne_closing a (List.mem_singleton.mp ho)).elim
      have hp : b.point = a.point := inventory_point hb hPerm hSorted ho' (fun hm => hc (List.mem_append_left _ hm))
      obtain rfl := hf.unique a ha b hb hi.symm hp.symm
      exact hc (by simp)
    refine ⟨hPresent, ?_⟩
    ext id
    by_cases he : id = a.occurrence
    · subst id
      exact ⟨fun h => ((Finset.mem_erase.mp h).1 rfl).elim, fun h => (hAbsent h).elim⟩
    · have hOld := inventory_other (e := a.closing) (seen := seen) (intervals := intervals) he
      simpa [Change.apply, Interval.closing, he] using hOld.symm

theorem consume_events {intervals : List (Interval m n)} (hf : WellFormed intervals)
    {seen group suffix : List (Endpoint m n)}
    (hPerm : (seen ++ group ++ suffix).Perm (endpoints intervals).out)
    (hSorted : (seen ++ group ++ suffix).Pairwise (fun a b => endpointKey a ≤ endpointKey b)) :
    ValidChanges (inventory intervals seen) (group.map Endpoint.change) ∧
      IntervalPass.changesOut (group.map Endpoint.change) (inventory intervals seen) = inventory intervals (seen ++ group) := by
  induction group generalizing seen with
  | nil => exact ⟨ValidChanges.nil _, by simp [IntervalPass.changesOut]⟩
  | cons e group ih =>
    have hEq : seen ++ (e :: group) ++ suffix = seen ++ e :: (group ++ suffix) := by simp
    have hStage : (seen ++ e :: (group ++ suffix)).Perm (endpoints intervals).out := hEq ▸ hPerm
    have hOrder : (seen ++ e :: (group ++ suffix)).Pairwise (fun a b => endpointKey a ≤ endpointKey b) := hEq ▸ hSorted
    obtain ⟨hReady, hNext⟩ := event_transition hf hStage hOrder
    have hReassociate : (seen ++ [e]) ++ group ++ suffix = seen ++ e :: (group ++ suffix) := by
      simp [List.append_assoc]
    obtain ⟨hRest, hEnd⟩ := ih (seen := seen ++ [e]) (hReassociate.symm ▸ hStage) (hReassociate.symm ▸ hOrder)
    refine ⟨ValidChanges.cons hReady (hNext.symm ▸ hRest), ?_⟩
    simp only [List.map_cons, IntervalPass.changesOut, List.foldl_cons]
    rw [hNext]
    simpa [IntervalPass.changesOut, List.append_assoc] using hEnd

theorem grouped_flatten_order {groups : List (List (Endpoint m n))}
    (h : Directions.Grouped endpointKey groups) : groups.flatten.Pairwise (fun a b => endpointKey a ≤ endpointKey b) := by
  induction groups with
  | nil => exact List.Pairwise.nil
  | cons g gs ih =>
    have hTail : Directions.Grouped endpointKey gs :=
      ⟨fun he => h.nonempty (List.mem_cons_of_mem _ he), fun b hb => h.homogeneous b (List.mem_cons_of_mem _ hb),
        (List.pairwise_cons.mp h.ordered).2⟩
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_iff_getElem.mpr ?_, ih hTail, ?_⟩
    · intro i j hi hj _
      exact (h.homogeneous g List.mem_cons_self _ (List.getElem_mem hi) _ (List.getElem_mem hj)).le
    · intro a ha b hb
      obtain ⟨other, ho, hOther⟩ := List.mem_flatten.mp hb
      exact ((List.pairwise_cons.mp h.ordered).1 other ho a ha b hOther).le

theorem agenda_of_model {intervals : List (Interval m n)} (hf : WellFormed intervals)
    (sorted : Array ℝ) {groups : List (List (Endpoint m n))} {hits : StartWindows.Mark n → Finset (Id m)}
    (hPerm : groups.flatten.Perm (endpoints intervals).out)
    (hGrouped : Directions.Grouped endpointKey groups)
    (hMark : ∀ before group after, groups = before ++ group :: after →
      ∀ mark, (atGroup sorted group).out.mark = some mark → hits mark = inventory intervals (before.flatten ++ group)) :
    IntervalPass.Agenda hits ∅ (agendaFromGroups sorted groups).out := by
  have hSorted := grouped_flatten_order hGrouped
  have adapt (seen : List (Endpoint m n)) (gs : List (List (Endpoint m n)))
      (hP : (seen ++ gs.flatten).Perm (endpoints intervals).out)
      (hS : (seen ++ gs.flatten).Pairwise (fun a b => endpointKey a ≤ endpointKey b))
      (hM : ∀ before group after, gs = before ++ group :: after →
        ∀ mark, (atGroup sorted group).out.mark = some mark →
          hits mark = inventory intervals (seen ++ before.flatten ++ group)) :
      IntervalPass.Agenda hits (inventory intervals seen) (agendaFromGroups sorted gs).out := by
    induction gs generalizing seen with
    | nil =>
      have hFull : inventory intervals seen = ∅ := inventory_full (by simpa using hP)
      rw [hFull]
      exact IntervalPass.Agenda.nil
    | cons g gs ih =>
      have hpr : (seen ++ g ++ gs.flatten).Perm (endpoints intervals).out := by
        simpa [List.append_assoc] using hP
      have hsr : (seen ++ g ++ gs.flatten).Pairwise (fun a b => endpointKey a ≤ endpointKey b) := by
        simpa [List.append_assoc] using hS
      obtain ⟨hChanges, hNext⟩ := consume_events hf hpr hsr
      change IntervalPass.Agenda hits (inventory intervals seen)
        ((atGroup sorted g).out :: (agendaFromGroups sorted gs).out)
      rw [← atGroup_changes sorted g] at hChanges hNext
      refine IntervalPass.Agenda.cons hChanges ?_ ?_
      · intro mark hm
        have h := hM [] g gs rfl mark hm
        rw [hNext]
        simpa using h
      · rw [hNext]
        apply ih (seen ++ g) hpr hsr
        intro before group after hEq mark hm
        have h := hM (g :: before) group after (congrArg (g :: ·) hEq) mark hm
        simpa [List.append_assoc] using h
  have hModel (before after : List (List (Endpoint m n))) (group : List (Endpoint m n))
      (hEq : groups = before ++ group :: after) (mark : StartWindows.Mark n)
      (hm : (atGroup sorted group).out.mark = some mark) :
      hits mark = inventory intervals ([] ++ before.flatten ++ group) := hMark before group after hEq mark hm
  simpa using adapt [] groups (by simpa using hPerm) (by simpa using hSorted)
    (fun before group after => hModel before after group)

def covers (intervals : List (Interval m n)) (mark : StartWindows.Mark n) : Finset (Id m) := by
  classical
  exact Finset.univ.filter fun id => ∃ a ∈ intervals,
    a.occurrence = id ∧ a.point = mark.point ∧ a.low < mark.slope ∧ mark.slope < a.high

theorem mem_covers {intervals : List (Interval m n)} {mark : StartWindows.Mark n} {id : Id m} :
    id ∈ covers intervals mark ↔ ∃ a ∈ intervals,
      a.occurrence = id ∧ a.point = mark.point ∧ a.low < mark.slope ∧ mark.slope < a.high := by
  classical
  simp [covers]

private theorem seen_at_group {before after : List (List (Endpoint m n))} {group : List (Endpoint m n)} {e f : Endpoint m n}
    (he : e ∈ group) (hGroup : Directions.Grouped endpointKey (before ++ group :: after))
    (hf : f ∈ (before ++ group :: after).flatten) :
    f ∈ before.flatten ++ group ↔ endpointKey f ≤ endpointKey e := by
  obtain ⟨_, hTail, hOrder⟩ := List.pairwise_append.mp hGroup.ordered
  constructor
  · intro hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨b, hb, hbf⟩ := List.mem_flatten.mp hm
      exact (hOrder b hb group List.mem_cons_self f hbf e he).le
    · exact (hGroup.homogeneous group (List.mem_append_right _ List.mem_cons_self) f hm e he).le
  · intro hLe
    rw [List.flatten_append, List.flatten_cons, ← List.append_assoc] at hf
    rcases List.mem_append.mp hf with hf | hf
    · exact hf
    · obtain ⟨b, hb, hbf⟩ := List.mem_flatten.mp hf
      exact (hLe.not_gt ((List.pairwise_cons.mp hTail).1 b hb e he f hbf)).elim

private theorem same_point_endpoint_le {a e : Endpoint m n} (h : a.point = e.point) :
    endpointKey a ≤ endpointKey e ↔ a.slope ≤ e.slope := by
  simp [endpointKey, Prod.Lex.toLex_le_toLex, h]

private theorem mark_covers_inventory {S : Finset ℝ} {intervals : List (Interval m n)}
    (hSlopes : ∀ a ∈ intervals, a.low ∈ S ∧ a.high ∈ S)
    {before after : List (List (Endpoint m n))} {group : List (Endpoint m n)}
    (hPerm : (before ++ group :: after).flatten.Perm (endpoints intervals).out)
    (hGroup : Directions.Grouped endpointKey (before ++ group :: after))
    {mark : StartWindows.Mark n} (hMark : (atGroup (RayRank.sortedMarks S) group).out.mark = some mark) :
    covers intervals mark = inventory intervals (before.flatten ++ group) := by
  cases group with
  | nil => simp [atGroup] at hMark
  | cons e es =>
    rw [atGroup_mark] at hMark
    cases hGap : (StartWindows.firstGap (RayRank.sortedMarks S) e.slope).out with
    | none => simp [hGap] at hMark
    | some cut =>
      have hEq : StartWindows.Mark.mk e.point cut = mark := by simpa [hGap] using hMark
      subst mark
      obtain ⟨next, _, hAbove, hCut, hMin⟩ := StartWindows.firstGap_characterize S hGap
      have hGapAbove : e.slope < cut := by linarith
      have hGapBelow (v : ℝ) (hv : v ∈ S) : cut < v ↔ e.slope < v := by
        refine ⟨hGapAbove.trans, fun he => ?_⟩
        have hLower := hMin v hv he
        linarith
      have hGapFrom (v : ℝ) (hv : v ∈ S) : v < cut ↔ v ≤ e.slope := by
        exact ⟨fun hV => le_of_not_gt (fun he => hV.not_ge ((hGapBelow v hv).mpr he).le),
          fun hv => hv.trans_lt hGapAbove⟩
      have hOpen (a : Interval m n) (ha : a ∈ intervals) :
          a.opening ∈ before.flatten ++ e :: es ↔ endpointKey a.opening ≤ endpointKey e :=
        seen_at_group List.mem_cons_self hGroup (hPerm.mem_iff.mpr (opening_mem_endpoints ha))
      have hClose (a : Interval m n) (ha : a ∈ intervals) :
          a.closing ∉ before.flatten ++ e :: es ↔ endpointKey e < endpointKey a.closing := by
        rw [seen_at_group List.mem_cons_self hGroup (hPerm.mem_iff.mpr (closing_mem_endpoints ha))]
        exact not_le
      ext id
      rw [mem_covers, mem_inventory]
      constructor
      · rintro ⟨a, ha, hId, hPoint, hLo, hHi⟩
        have hPt : a.point = e.point := hPoint
        have hL := (hGapFrom a.low (hSlopes a ha).1).mp hLo
        have hH := (hGapBelow a.high (hSlopes a ha).2).mp hHi
        refine ⟨a, ha, hId, (hOpen a ha).mpr ((same_point_endpoint_le hPt).mpr hL), (hClose a ha).mpr ?_⟩
        exact lt_of_not_ge (fun hh => hH.not_ge ((same_point_endpoint_le hPt).mp hh))
      · rintro ⟨a, ha, hId, hLo, hHi⟩
        have hL := (hOpen a ha).mp hLo
        have hH := (hClose a ha).mp hHi
        have hPoint : a.point = e.point := by
          rcases lt_trichotomy a.point e.point with hl | he | hr
          · exact (hH.not_ge (endpoint_key_lt_of_point hl).le).elim
          · exact he
          · exact (hL.not_gt (endpoint_key_lt_of_point hr)).elim
        have hA : a.low ≤ e.slope := (same_point_endpoint_le hPoint).mp hL
        have hB : e.slope < a.high := lt_of_not_ge (fun he => hH.not_ge ((same_point_endpoint_le hPoint).mpr he))
        exact ⟨a, ha, hId, hPoint, (hGapFrom a.low (hSlopes a ha).1).mpr hA,
          (hGapBelow a.high (hSlopes a ha).2).mpr hB⟩

theorem buildAgenda_valid {intervals : List (Interval m n)} (hf : WellFormed intervals)
    (S : Finset ℝ) (hSlopes : ∀ a ∈ intervals, a.low ∈ S ∧ a.high ∈ S) :
    IntervalPass.Agenda (covers intervals) ∅ (buildAgenda (RayRank.sortedMarks S) intervals).out := by
  obtain ⟨hPerm, hGrouped⟩ := StartWindows.sortedGroups_spec endpointKey 24 (endpoints intervals).out
  apply agenda_of_model hf (RayRank.sortedMarks S) hPerm hGrouped
  intro before group after he mark hm
  rw [he] at hPerm hGrouped
  exact mark_covers_inventory hSlopes hPerm hGrouped hm

theorem agenda_dominates {intervals : List (Interval m n)}
    (S : Finset ℝ) (hSlopes : ∀ a ∈ intervals, a.low ∈ S ∧ a.high ∈ S) (mark : StartWindows.Mark n)
    (hHit : (covers intervals mark).Nonempty) :
    ∃ chosen ∈ IntervalPass.marks (buildAgenda (RayRank.sortedMarks S) intervals).out,
      covers intervals mark ⊆ covers intervals chosen := by
  classical
  let candidates := intervals.toFinset.filter fun a => a.point = mark.point ∧ a.low < mark.slope ∧ mark.slope < a.high
  obtain ⟨id, hid⟩ := hHit
  obtain ⟨a, ha, _, hPoint, hLow, hHigh⟩ := mem_covers.mp hid
  have hCand : candidates.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ha, hPoint, hLow, hHigh⟩⟩
  obtain ⟨best, hBest, hMax⟩ := candidates.exists_max_image Interval.low hCand
  obtain ⟨hBestIn, hPoint', hLo, hHi⟩ := Finset.mem_filter.mp hBest
  have hBIn := List.mem_toFinset.mp hBestIn
  obtain ⟨cut, hCut, hAbove, _⟩ := StartWindows.firstGap_between S (hSlopes best hBIn).2 (hLo.trans hHi)
  let groups := (sortedGroups endpointKey 24 (endpoints intervals).out).out
  obtain ⟨hPerm, hGroups⟩ := StartWindows.sortedGroups_spec endpointKey 24 (endpoints intervals).out
  have hOpening := hPerm.mem_iff.mpr (opening_mem_endpoints hBIn)
  obtain ⟨g, hg, hOpen⟩ := List.mem_flatten.mp hOpening
  cases g with
  | nil => simp at hOpen
  | cons e rest =>
    have hKey := hGroups.homogeneous _ hg e List.mem_cons_self best.opening hOpen
    have hPair : (e.point, e.slope) = (best.point, best.low) := toLex_inj.mp hKey
    obtain ⟨hV, hSlope⟩ := Prod.mk.inj hPair
    let chosen : StartWindows.Mark n := ⟨e.point, cut⟩
    have hComputed : (atGroup (RayRank.sortedMarks S) (e :: rest)).out.mark = some chosen := by
      rw [atGroup_mark, hSlope, hCut]
      rfl
    have hPresent : chosen ∈ IntervalPass.marks (buildAgenda (RayRank.sortedMarks S) intervals).out := by
      simp only [IntervalPass.marks, buildAgenda, agendaFromGroups_out]
      exact List.mem_filterMap.mpr ⟨(atGroup (RayRank.sortedMarks S) (e :: rest)).out,
        List.mem_map.mpr ⟨e :: rest, hg, rfl⟩, hComputed⟩
    refine ⟨chosen, hPresent, ?_⟩
    intro id hid
    obtain ⟨b, hb, hId, hp, hlo, hhi⟩ := mem_covers.mp hid
    have hLower : b.low ≤ best.low := hMax b (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hb, hp, hlo, hhi⟩)
    obtain ⟨another, hAnother, _, hUpper⟩ := StartWindows.firstGap_between S (hSlopes b hb).2 (hLo.trans hhi)
    have hEq : cut = another := Option.some.inj (hCut.symm.trans hAnother)
    exact mem_covers.mpr ⟨b, hb, hId, hp.trans (hPoint'.symm.trans hV.symm), hLower.trans_lt hAbove,
      by simpa only [chosen, hEq] using hUpper⟩

theorem packing_for_agenda {intervals : List (Interval m n)} (S : Finset ℝ)
    (hSlopes : ∀ a ∈ intervals, a.low ∈ S ∧ a.high ∈ S)
    {candidates : List (StartWindows.Mark n)} {initial : Finset (Id m)} {cap : Nat}
    (packing : HittingPasses.Packing (covers intervals) candidates initial cap) :
    HittingPasses.Packing (covers intervals)
      (IntervalPass.marks (buildAgenda (RayRank.sortedMarks S) intervals).out) initial cap := by
  intro live hLive hNonempty
  obtain ⟨mark, _, hCard⟩ := packing live hLive hNonempty
  have hHit : (covers intervals mark).Nonempty := by
    by_contra hn
    have hEmpty := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [HittingPasses.covered, hEmpty] at hCard
    exact hNonempty.ne_empty hCard
  obtain ⟨chosen, hc, hh⟩ := agenda_dominates S hSlopes mark hHit
  have hm : live ∩ covers intervals mark ⊆ live ∩ covers intervals chosen := by
    intro i hi
    obtain ⟨hLive, hFound⟩ := Finset.mem_inter.mp hi
    exact Finset.mem_inter.mpr ⟨hLive, hh hFound⟩
  exact ⟨chosen, hc, hCard.trans (Nat.mul_le_mul_left cap (Finset.card_le_card hm))⟩

theorem agenda_marks_valid {intervals : List (Interval m n)} (S : Finset ℝ)
    (hSlopes : ∀ a ∈ intervals, a.low ∈ S ∧ a.high ∈ S) {mark : StartWindows.Mark n}
    (h : mark ∈ IntervalPass.marks (buildAgenda (RayRank.sortedMarks S) intervals).out) :
    CrossingBound.GapMidpoint S mark.slope := by
  simp only [IntervalPass.marks, buildAgenda, agendaFromGroups_out] at h
  obtain ⟨checkpoint, hMem, hMark⟩ := List.mem_filterMap.mp h
  obtain ⟨group, hGroup, rfl⟩ := List.mem_map.mp hMem
  cases group with
  | nil => simp [atGroup] at hMark
  | cons e es =>
    obtain ⟨hPerm, _⟩ := StartWindows.sortedGroups_spec endpointKey 24 (endpoints intervals).out
    have hm : e ∈ (endpoints intervals).out := hPerm.mem_iff.mp
      (List.mem_flatten.mpr ⟨e :: es, hGroup, List.mem_cons_self⟩)
    rw [endpoints_out] at hm
    obtain ⟨a, ha, he⟩ := List.mem_flatMap.mp hm
    have hStart : e.slope ∈ S := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact (hSlopes a ha).1
      · exact (hSlopes a ha).2
    rw [atGroup_mark] at hMark
    cases hGap : (StartWindows.firstGap (RayRank.sortedMarks S) e.slope).out with
    | none => simp [hGap] at hMark
    | some cut =>
      have hEq : StartWindows.Mark.mk e.point cut = mark := by simpa [hGap] using hMark
      subst mark
      obtain ⟨next, hNext, hLess, hCut, hMin⟩ := StartWindows.firstGap_characterize S hGap
      exact ⟨e.slope, hStart, next, hNext, hLess, fun a ha hBetween => hBetween.2.not_ge (hMin a ha hBetween.1), hCut⟩

def fastSelect (sorted : Array ℝ) (intervals : List (Interval m n)) : Counted (List (StartWindows.Mark n)) :=
  let plan := buildAgenda sorted intervals
  let run := IntervalPass.selectIntervals plan.out
  ⟨run.out, plan.steps + run.steps + 12⟩

theorem fastSelect_verified {intervals : List (Interval m n)} (hf : WellFormed intervals) (S : Finset ℝ)
    (hSlopes : ∀ a ∈ intervals, a.low ∈ S ∧ a.high ∈ S)
    {candidates : List (StartWindows.Mark n)} {cap : Nat}
    (packing : HittingPasses.Packing (covers intervals) candidates Finset.univ cap)
    (hHit : ∀ i : Id m, ∃ mark ∈ candidates, i ∈ covers intervals mark) :
    let E := 2 * intervals.length
    let out := fastSelect (RayRank.sortedMarks S) intervals
    (∀ mark ∈ out.out, CrossingBound.GapMidpoint S mark.slope) ∧
    (∀ i : Id m, ∃ mark ∈ out.out, i ∈ covers intervals mark) ∧
    out.out.length ≤ 2 * cap * (m.log2 + 1) ∧
    out.steps ≤ (120 * (E.log2 + 2)) * max 1 E + (24 * (S.card.log2 + 1) + 108) * E +
       (80 * E + 36) * (m.log2 + 1) + 52 * m + 68 := by
  let plan := buildAgenda (RayRank.sortedMarks S) intervals
  let out := fastSelect (RayRank.sortedMarks S) intervals
  let E := 2 * intervals.length
  have hPlan := buildAgenda_valid hf S hSlopes
  obtain ⟨hOut, hCost⟩ := IntervalPass.selectIntervals_exact hPlan
  have hPack := packing_for_agenda S hSlopes packing
  have hHit' : ∀ i ∈ (Finset.univ : Finset (Id m)),
      ∃ mark ∈ IntervalPass.marks plan.out, i ∈ covers intervals mark := by
    intro i _
    obtain ⟨old, _, hi⟩ := hHit i
    obtain ⟨chosen, hc, hSubset⟩ := agenda_dominates S hSlopes old ⟨i, hi⟩
    exact ⟨chosen, hc, hSubset hi⟩
  obtain ⟨hAllowed, hCovered, hLen⟩ := HittingPasses.select_verified hPack hHit'
  have hLength : out.out.length ≤ 2 * cap * (m.log2 + 1) := by
    change (IntervalPass.selectIntervals plan.out).out.length ≤ _
    rw [hOut]
    simpa only [Finset.card_univ, Fintype.card_fin] using hLen
  have hResult : out.out = HittingPasses.select (covers intervals) (IntervalPass.marks plan.out) Finset.univ := hOut
  refine ⟨fun m hm => agenda_marks_valid S hSlopes (hAllowed m (hResult ▸ hm)),
    fun i => by rw [show (fastSelect (RayRank.sortedMarks S) intervals).out = _ from hResult]; exact hCovered i (Finset.mem_univ _),
    hLength, ?_⟩
  obtain ⟨hE, hGroups, hPlanCost⟩ := buildAgenda_cost (RayRank.sortedMarks S) intervals
  have hPass : IntervalPass.passBudget plan.out + 32 ≤ 80 * E + 36 := by
    simp only [IntervalPass.passBudget]
    change IntervalPass.eventCount plan.out = E at hE
    change plan.out.length ≤ E at hGroups
    rw [hE]
    omega
  have hRound : (IntervalPass.selectIntervals plan.out).steps ≤ (80 * E + 36) * (m.log2 + 1) + 52 * m + 24 :=
    hCost.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ hPass) _) _)
  rw [RayRank.sortedMarks_size] at hPlanCost
  change plan.steps + (IntervalPass.selectIntervals plan.out).steps + 12 ≤ _
  have hb := Nat.add_le_add_right (Nat.add_le_add hPlanCost hRound) 12
  convert hb using 1
  ring

end ConvexLean.IntervalEndpoints
