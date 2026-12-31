import ConvexLean.OrdinaryMarkedActivation
import ConvexLean.OrdinaryWordCache

/-! Compare pending events and search the active status in integer registers.
    Rebuild the adjacency caches in integers during balanced status edits. -/
namespace ConvexLean.OrdinaryDynamicWord

open Cost (Counted)
open GeometricWordSize
open ChainReplacement (Edge Layer Entry Threshold get lineAt)
open ShortWordBridge (PreparedRank Cut CutSpells activeFrame signed signedLess originEdge)
open DynamicSweep (Event Machine Activation Invariant)
open MeetingTree (Meeting)

noncomputable section

variable {n : ℕ}

private def predecessor (t : Layer n) (q : Fin n) : Option (Edge n) :=
  (get t q).bind fun a => a.prev.map (·,q)

private def slopeOperand {P : Input n} (R : PreparedRank P) (tag : Bool) (cut : Cut n) (e : Edge n) : Operand n :=
  .markedSlope tag cut (originEdge R e)

private def rayOperand {P : Input n} (R : PreparedRank P) (tag : Bool) (cut : Cut n) (e : Edge n) (q : Fin n) : Operand n :=
  .markedRay tag cut (originEdge R e) (R.origin q)

private def pick (d : Coordinates n) {P : Input n} (R : PreparedRank P) (tag upper : Bool) (cut : Cut n)
    (t : Layer n) (s : Machine n) : Counted (Option (Event n)) :=
  match s.status.active.root.next, s.pending with
  | none, [] => ⟨none, 8⟩
  | some m, [] => ⟨some (.meet m), 8⟩
  | none, a :: _ => ⟨some (.activate a), 8⟩
  | some m, a :: _ =>
    match predecessor t a.vertex with
    | none => ⟨none, 12⟩
    | some edge =>
      let early := signedLess upper d (slopeOperand R tag cut edge) (slopeOperand R tag cut m.pair)
      ⟨(if early.out then some (.activate a) else some (.meet m)), early.steps + 16⟩

private theorem pick_steps (d : Coordinates n) {P : Input n} (R : PreparedRank P) (tag upper : Bool) (cut : Cut n)
    (t : Layer n) (s : Machine n) : (pick d R tag upper cut t s).steps ≤ 1179656 := by
  unfold pick
  split
  · change 8 ≤ 1179656; decide
  · change 8 ≤ 1179656; decide
  · change 8 ≤ 1179656; decide
  · split
    · change 12 ≤ 1179656; decide
    · exact Nat.add_le_add_right (ShortWordBridge.signedLess_steps _ _ _ _) 16

private theorem meeting_time {Q : Input n} {t : Layer n} {s : Machine n} (inv : Invariant Q Finset.univ t s)
    (m : Meeting n) (h : s.status.active.root.next = some m) : m.time = Directions.edgeSlope Q m.pair :=
  (ShortWordBridge.meeting_edge Q m.pair m ((MeetingTree.root_spec inv.balanced.valid).2.2.2 m h).2).2

private theorem activation_edge {P : Input n} (R : PreparedRank P) (d : Coordinates n) (hd : d.Realizes P)
    (tag upper : Bool) (mark : PackedCounts.Mark n) (cut : Cut n) (hCut : CutSpells d tag cut mark)
    (t : Layer n) (hSpelled : OrdinaryMarkedActivation.Spelled d R tag upper cut t)
    {s : Machine n} (inv : Invariant (activeFrame R tag mark upper) Finset.univ t s) (a : Activation n) (ha : a ∈ s.pending) :
    ∃ e, predecessor t a.vertex = some e ∧ a.time = Directions.edgeSlope (activeFrame R tag mark upper) e := by
  obtain ⟨entry, hEntry, hTime⟩ := DynamicSweep.threshold_iff.mp (inv.waiting_threshold a ha)
  obtain ⟨u, hu, hLast⟩ := hSpelled a.vertex entry hEntry
  refine ⟨(u,a.vertex), by simp only [predecessor, hEntry, Option.bind_some, hu, Option.map_some], ?_⟩
  rw [ShortWordBridge.marked_slope_reference P R d hd tag upper mark cut hCut]
  exact WithBot.coe_injective (hTime.symm.trans hLast)

private theorem pick_ref (P : Input n) (d : Coordinates n) (hd : d.Realizes P) (R : PreparedRank P)
    (tag upper : Bool) (mark : PackedCounts.Mark n) (cut : Cut n) (hCut : CutSpells d tag cut mark)
    (t : Layer n) (hSpelled : OrdinaryMarkedActivation.Spelled d R tag upper cut t)
    (s : Machine n) (inv : Invariant (activeFrame R tag mark upper) Finset.univ t s) :
    (pick d R tag upper cut t s).out = DynamicSweep.pick s := by
  cases hM : s.status.active.root.next with
  | none => cases hP : s.pending <;> simp only [pick, DynamicSweep.pick, hM, hP]
  | some m =>
    cases hP : s.pending with
    | nil => simp only [pick, DynamicSweep.pick, hM, hP]
    | cons a rest =>
      have ha : a ∈ s.pending := hP.symm ▸ List.mem_cons_self
      obtain ⟨e, hPred, hTime⟩ := activation_edge R d hd tag upper mark cut hCut t hSpelled inv a ha
      have hm := meeting_time inv m hM
      have hCmp : (signedLess upper d (slopeOperand R tag cut e) (slopeOperand R tag cut m.pair)).out = true ↔ a.time < m.time := by
        rw [ShortWordBridge.signedLess_spec, hTime, hm,
          ShortWordBridge.marked_slope_reference P R d hd tag upper mark cut hCut e,
          ShortWordBridge.marked_slope_reference P R d hd tag upper mark cut hCut m.pair] <;> rfl
      by_cases h : m.time ≤ a.time
      · simp only [pick, DynamicSweep.pick, hM, hP, hPred, ite_eq_left h, ite_eq_right (mt hCmp.mp h.not_gt)]
      · simp only [pick, DynamicSweep.pick, hM, hP, hPred, ite_eq_right h, ite_eq_left (hCmp.mpr (lt_of_not_ge h))]

private def insertTest (d : Coordinates n) {P : Input n} (R : PreparedRank P) (tag upper : Bool) (cut : Cut n)
    (e : Edge n) (u v : Fin n) : Bool :=
  (ShortWordBridge.statusCompare upper true d (rayOperand R tag cut e v) (rayOperand R tag cut e u)
    (.markedX tag cut (R.origin v)) (.markedX tag cut (R.origin u))).out

private def lessHeight (d : Coordinates n) {P : Input n} (R : PreparedRank P) (tag upper : Bool) (cut : Cut n)
    (e : Edge n) (v : Fin n) : Bool :=
  (signedLess upper d (rayOperand R tag cut e v) (rayOperand R tag cut e e.1)).out

private def leHeight (d : Coordinates n) {P : Input n} (R : PreparedRank P) (tag upper : Bool) (cut : Cut n)
    (e : Edge n) (v : Fin n) : Bool :=
  !(signedLess upper d (rayOperand R tag cut e e.1) (rayOperand R tag cut e v)).out

private def dispatch (_Q : Input n) (d : Coordinates n) {P : Input n} (R : PreparedRank P)
    (tag upper : Bool) (cut : Cut n) (t : Layer n) (s : Machine n) : Event n → Counted (Machine n)
  | .meet m =>
    let out := StatusEvents.collideWithEdits (OrdinaryWordCache.join d R tag upper cut) m s.status (lessHeight d R tag upper cut m.pair) (leHeight d R tag upper cut m.pair)
      1179640 1179648
    ⟨⟨out.out, s.pending, some ⟨m.time,.meetings⟩⟩, out.steps + 16⟩
  | .activate a =>
    match predecessor t a.vertex with
    | none => ⟨s, 12⟩
    | some e =>
      let edited := StatusEvents.insertWithEdits (OrdinaryWordCache.join d R tag upper cut) a.vertex (insertTest d R tag upper cut e a.vertex) 3538932 s.status.active
      ⟨⟨⟨edited.out, s.status.answers⟩, s.pending.tail, some ⟨a.time,.activations⟩⟩, edited.steps + 24⟩

private theorem dispatch_ref (P : Input n) (d : Coordinates n) (hd : d.Realizes P) (R : PreparedRank P)
    (tag upper : Bool) (mark : PackedCounts.Mark n) (cut : Cut n) (hCut : CutSpells d tag cut mark)
    (t : Layer n) (hSpelled : OrdinaryMarkedActivation.Spelled d R tag upper cut t)
    (s : Machine n) (inv : Invariant (activeFrame R tag mark upper) Finset.univ t s) {e : Event n}
    (he : DynamicSweep.pick s = some e) :
    let Q := activeFrame R tag mark upper
    (dispatch Q d R tag upper cut t s e).out = (DynamicSweep.dispatch Q s e).out ∧
      (dispatch Q d R tag upper cut t s e).steps ≤ 100000 * (DynamicSweep.dispatch Q s e).steps := by
  let Q := activeFrame R tag mark upper
  let rebuild := OrdinaryWordCache.join d R tag upper cut
  have hJoin {a b : MeetingTree.Tree n} (ha : MeetingTree.Valid Q a) (hb : MeetingTree.Valid Q b) :
      (rebuild a b).out = MeetingTree.join Q a b :=
    OrdinaryWordCache.join_ref P d hd R tag upper mark cut hCut ha hb
  have hJoinFee : ∀ a b, (rebuild a b).steps ≤ 4200000 := OrdinaryWordCache.join_steps d R tag upper cut
  cases e with
  | meet m =>
    have hm := meeting_time inv m (DynamicSweep.pick_meeting he).1
    have hRay (v : Fin n) : lineAt Q v m.time = signed upper ((rayOperand R tag cut m.pair v).formula.value d) := by
      rw [hm]
      exact ShortWordBridge.marked_line_reference P R d hd tag upper mark cut hCut m.pair v
    have hL (v : Fin n) : lessHeight d R tag upper cut m.pair v = true ↔ lineAt Q v m.time < lineAt Q m.pair.1 m.time := by
      rw [hRay, hRay]
      exact ShortWordBridge.signedLess_spec upper d _ _
    have hH (v : Fin n) : leHeight d R tag upper cut m.pair v = true ↔ lineAt Q v m.time ≤ lineAt Q m.pair.1 m.time := by
      let cmp := signedLess upper d (rayOperand R tag cut m.pair m.pair.1) (rayOperand R tag cut m.pair v)
      have hCmp : cmp.out = true ↔ lineAt Q m.pair.1 m.time < lineAt Q v m.time := by
        rw [hRay, hRay]
        exact ShortWordBridge.signedLess_spec upper d _ _
      change (!cmp.out) = true ↔ _
      rw [← not_lt, ← hCmp]
      cases cmp.out <;> decide
    obtain ⟨hOut, hFee⟩ := StatusEvents.collideWithEdits_ref rebuild hJoin hJoinFee m s.status _ _ 1179640 1179648 hL hH inv.balanced.valid
      (by decide) (by decide)
    let updated := StatusEvents.collideWithEdits rebuild m s.status
      (lessHeight d R tag upper cut m.pair) (leHeight d R tag upper cut m.pair) 1179640 1179648
    let old := StatusEvents.collide Q m s.status
    have hUpdated : updated.out = old.out := hOut
    have hSteps : updated.steps ≤ 100000 * old.steps := hFee
    change (⟨updated.out, s.pending, some ⟨m.time, .meetings⟩⟩ : Machine n) =
        ⟨old.out, s.pending, some ⟨m.time, .meetings⟩⟩ ∧
      updated.steps + 16 ≤ 100000 * (old.steps + 16)
    exact ⟨by rw [hUpdated], by omega⟩
  | activate a =>
    obtain ⟨rest, hPending, _⟩ := DynamicSweep.pick_activation he
    have ha : a ∈ s.pending := hPending.symm ▸ List.mem_cons_self
    obtain ⟨edge, hPred, hTime⟩ := activation_edge R d hd tag upper mark cut hCut t hSpelled inv a ha
    have hTest (v : Fin n) : insertTest d R tag upper cut edge a.vertex v = true ↔ MeetingTree.After Q a.time v a.vertex := by
      rw [hTime]
      exact ShortWordBridge.actual_status_word P R d hd tag upper true mark cut hCut edge v a.vertex
    obtain ⟨hOut, hFee⟩ := StatusEvents.insertWithEdits_ref rebuild hJoin hJoinFee a.time a.vertex _ 3538932 s.status.active inv.balanced.valid hTest (by decide)
    let updated := StatusEvents.insertWithEdits rebuild a.vertex
      (insertTest d R tag upper cut edge a.vertex) 3538932 s.status.active
    let old := StatusEvents.insertActive Q a.time a.vertex s.status.active
    have hUpdated : updated.out = old.out := hOut
    have hSteps : updated.steps ≤ 100000 * old.steps := hFee
    change (dispatch Q d R tag upper cut t s (.activate a)).out = (DynamicSweep.dispatch Q s (.activate a)).out ∧ _
    simp only [dispatch, DynamicSweep.dispatch, hPred]
    change (⟨⟨updated.out, s.status.answers⟩, s.pending.tail, some ⟨a.time, .activations⟩⟩ : Machine n) =
        ⟨⟨old.out, s.status.answers⟩, s.pending.tail, some ⟨a.time, .activations⟩⟩ ∧
      updated.steps + 24 ≤ 100000 * (old.steps + 16)
    exact ⟨by rw [hUpdated], by omega⟩

private def execute (Q : Input n) (d : Coordinates n) {P : Input n} (R : PreparedRank P)
    (tag upper : Bool) (cut : Cut n) (t : Layer n) : ℕ → Machine n → Counted (Machine n)
  | 0, s => ⟨s, 8⟩
  | fuel + 1, s =>
    let selected := pick d R tag upper cut t s
    match selected.out with
    | none => ⟨s, selected.steps + 16⟩
    | some e =>
      let advanced := dispatch Q d R tag upper cut t s e
      let rest := execute Q d R tag upper cut t fuel advanced.out
      ⟨rest.out, selected.steps + advanced.steps + rest.steps + 24⟩

private theorem execute_ref (P : Input n) (d : Coordinates n) (hd : d.Realizes P) (R : PreparedRank P)
    (tag upper : Bool) (mark : PackedCounts.Mark n) (cut : Cut n) (hCut : CutSpells d tag cut mark)
    (hX : Function.Injective fun i => ((activeFrame R tag mark upper).pt i).1)
    (t : Layer n) (hSpelled : OrdinaryMarkedActivation.Spelled d R tag upper cut t) (fuel : ℕ) (s : Machine n)
    (inv : Invariant (activeFrame R tag mark upper) Finset.univ t s) :
    let Q := activeFrame R tag mark upper
    (execute Q d R tag upper cut t fuel s).out = (DynamicSweep.execute Q fuel s).out ∧
      (execute Q d R tag upper cut t fuel s).steps ≤ 100000 * (DynamicSweep.execute Q fuel s).steps := by
  let Q := activeFrame R tag mark upper
  induction fuel generalizing s with
  | zero => exact ⟨rfl, by change 8 ≤ 100000*8; decide⟩
  | succ fuel ih =>
    let p := pick d R tag upper cut t s
    have hPick : p.out = DynamicSweep.pick s := pick_ref P d hd R tag upper mark cut hCut t hSpelled s inv
    have hPickFee : p.steps ≤ 1179656 := pick_steps d R tag upper cut t s
    cases he : DynamicSweep.pick s with
    | none =>
      have hNone : p.out = none := hPick.trans he
      change (execute Q d R tag upper cut t (fuel+1) s).out = _ ∧ _
      rw [execute, DynamicSweep.execute]
      dsimp only
      rw [show (pick d R tag upper cut t s).out = none from hNone, he]
      exact ⟨rfl, by change p.steps+16 ≤ 100000*16; omega⟩
    | some e =>
      let advanced := dispatch Q d R tag upper cut t s e
      let refAdvanced := DynamicSweep.dispatch Q s e
      have hSome : p.out = some e := hPick.trans he
      have hDispatch := dispatch_ref P d hd R tag upper mark cut hCut t hSpelled s inv he
      have hState : advanced.out = refAdvanced.out := hDispatch.1
      have hAdvanceFee : advanced.steps ≤ 100000*refAdvanced.steps := hDispatch.2
      have hAllow : DynamicSweep.AllowedLayer Finset.univ t := fun u _ _ => Finset.mem_univ u
      have hInv := (DynamicSweep.dispatch_transition hX hAllow inv he).invariant
      obtain ⟨hOut, hFee⟩ := ih refAdvanced.out hInv
      have hFeeQ : (execute Q d R tag upper cut t fuel refAdvanced.out).steps ≤
          100000 * (DynamicSweep.execute Q fuel refAdvanced.out).steps := hFee
      change (execute Q d R tag upper cut t (fuel+1) s).out = _ ∧ _
      rw [execute, DynamicSweep.execute]
      dsimp only
      rw [show (pick d R tag upper cut t s).out = some e from hSome, he]
      change (execute Q d R tag upper cut t fuel advanced.out).out = (DynamicSweep.execute Q fuel refAdvanced.out).out ∧
        p.steps + advanced.steps + (execute Q d R tag upper cut t fuel advanced.out).steps + 24 ≤
          100000*(refAdvanced.steps + (DynamicSweep.execute Q fuel refAdvanced.out).steps + 24)
      rw [hState]
      exact ⟨hOut, by omega⟩

def run (Q : Input n) (d : Coordinates n) {P : Input n} (R : PreparedRank P)
    (tag upper : Bool) (cut : Cut n) (t : Layer n) : Counted (Layer n) :=
  let activation := OrdinaryMarkedActivation.prepare d R tag upper cut t
  let done := execute Q d R tag upper cut t (2*n+1) (DynamicSweep.initial activation.out)
  ⟨done.out.status.answers, activation.steps + done.steps + 4*n + 16⟩

theorem run_ref (P : Input n) (d : Coordinates n) (hd : d.Realizes P) (R : PreparedRank P)
    (tag upper : Bool) (mark : PackedCounts.Mark n) (cut : Cut n) (hCut : CutSpells d tag cut mark)
    (hX : Function.Injective fun i => ((activeFrame R tag mark upper).pt i).1)
    (t : Layer n) (hSpelled : OrdinaryMarkedActivation.Spelled d R tag upper cut t) :
    let Q := activeFrame R tag mark upper
    (run Q d R tag upper cut t).out = (DynamicSweep.run Q t).out ∧
      (run Q d R tag upper cut t).steps ≤ 100000 * (DynamicSweep.run Q t).steps := by
  let Q := activeFrame R tag mark upper
  let oldPrep := DynamicSweep.prepare t
  let prep := OrdinaryMarkedActivation.prepare d R tag upper cut t
  obtain ⟨hPrep, hPrepCost⟩ := OrdinaryMarkedActivation.prepare_ref d R tag upper cut t hSpelled
  have hp : prep.out = oldPrep.out := hPrep
  have hc : prep.steps ≤ 100000*oldPrep.steps := hPrepCost
  let oldStart := DynamicSweep.initial oldPrep.out
  have hInit : Invariant Q Finset.univ t oldStart := DynamicSweep.initial_invariant Q Finset.univ t
  obtain ⟨hOut, hCost⟩ := execute_ref P d hd R tag upper mark cut hCut hX t hSpelled (2*n+1) oldStart hInit
  have hExecute : (execute Q d R tag upper cut t (2*n+1) oldStart).steps ≤
      100000 * (DynamicSweep.execute Q (2*n+1) oldStart).steps := hCost
  change (execute Q d R tag upper cut t (2*n+1) (DynamicSweep.initial prep.out)).out.status.answers =
      (DynamicSweep.execute Q (2*n+1) oldStart).out.status.answers ∧
    prep.steps + (execute Q d R tag upper cut t (2*n+1) (DynamicSweep.initial prep.out)).steps + 4*n+16 ≤
      100000*(oldPrep.steps + (DynamicSweep.execute Q (2*n+1) oldStart).steps + 4*n+16)
  rw [hp]
  change (execute Q d R tag upper cut t (2*n+1) oldStart).out.status.answers = _ ∧
    prep.steps + (execute Q d R tag upper cut t (2*n+1) oldStart).steps + 4*n+16 ≤
      100000 * (oldPrep.steps + (DynamicSweep.execute Q (2*n+1) oldStart).steps + 4*n+16)
  exact ⟨congrArg (fun s : Machine n => s.status.answers) hOut, by omega⟩

theorem actualLayer_ref (P : Input n) (d : Coordinates n) (hd : d.Realizes P) (R : PreparedRank P)
    (tag upper : Bool) (mark : PackedCounts.Mark n) (cut : Cut n) (hCut : CutSpells d tag cut mark)
    (level : ℕ) (hX : Function.Injective fun i => ((activeFrame R tag mark upper).pt i).1) :
    let Q := activeFrame R tag mark upper
    let t := (FastChains.tables Q Finset.univ mark.point ⊥ (level+1)).out.1
    (run Q d R tag upper cut t).out = (DynamicSweep.run Q t).out ∧
      (run Q d R tag upper cut t).steps ≤ 100000 * (DynamicSweep.run Q t).steps := by
  apply run_ref P d hd R tag upper mark cut hCut hX
  intro q e he
  exact ShortWordBridge.actual_layer_last_word P R d hd tag upper mark cut hCut q level hX he

end
end ConvexLean.OrdinaryDynamicWord
