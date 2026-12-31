import ConvexLean.OrdinaryProjectedActivation
import ConvexLean.OrdinaryProjectedCache

/-! Compare pending events and search the active status in integer registers.
    Rebuild the adjacency caches in integers during balanced status edits. -/
namespace ConvexLean.OrdinaryProjectedSweep

open Cost (Counted)
open GeometricWordSize
open ChainReplacement (Edge Layer Entry Threshold get lineAt)
open ShortWordBridge (signed signedLess)
open DynamicSweep (Event Machine Activation Invariant)
open MeetingTree (Meeting)

noncomputable section

open OrdinaryProjectedGeometry (Operands Realizes)

variable {k n : ℕ}

private def predecessor (t : Layer k) (q : Fin k) : Option (Edge k) :=
  (get t q).bind fun a => a.prev.map (·,q)

private def pick (d : Coordinates n) (G : Operands k n)
    (t : Layer k) (s : Machine k) : Counted (Option (Event k)) :=
  match s.status.active.root.next, s.pending with
  | none, [] => ⟨none, 8⟩
  | some m, [] => ⟨some (.meet m), 8⟩
  | none, a :: _ => ⟨some (.activate a), 8⟩
  | some m, a :: _ =>
    match predecessor t a.vertex with
    | none => ⟨none, 12⟩
    | some edge =>
      let early := signedLess G.upper d (G.slope edge) (G.slope m.pair)
      ⟨(if early.out then some (.activate a) else some (.meet m)), early.steps + 16⟩

private theorem pick_steps (d : Coordinates n) (G : Operands k n)
    (t : Layer k) (s : Machine k) : (pick d G t s).steps ≤ 1179656 := by
  unfold pick
  split
  · change 8 ≤ 1179656; decide
  · change 8 ≤ 1179656; decide
  · change 8 ≤ 1179656; decide
  · split
    · change 12 ≤ 1179656; decide
    · exact Nat.add_le_add_right (ShortWordBridge.signedLess_steps _ _ _ _) 16

private theorem meeting_time {Q : Input k} {t : Layer k} {s : Machine k} (inv : Invariant Q Finset.univ t s)
    (m : Meeting k) (h : s.status.active.root.next = some m) : m.time = Directions.edgeSlope Q m.pair :=
  (ShortWordBridge.meeting_edge Q m.pair m ((MeetingTree.root_spec inv.balanced.valid).2.2.2 m h).2).2

private theorem activation_edge {Q : Input k} (d : Coordinates n) (G : Operands k n) (hG : Realizes G d Q)
    (t : Layer k) (hSpelled : OrdinaryProjectedActivation.Spelled d G t)
    {s : Machine k} (inv : Invariant Q Finset.univ t s) (a : Activation k) (ha : a ∈ s.pending) :
    ∃ e, predecessor t a.vertex = some e ∧ a.time = Directions.edgeSlope Q e := by
  obtain ⟨entry, hEntry, hTime⟩ := DynamicSweep.threshold_iff.mp (inv.waiting_threshold a ha)
  obtain ⟨u, hu, hLast⟩ := hSpelled a.vertex entry hEntry
  refine ⟨(u,a.vertex), by simp only [predecessor, hEntry, Option.bind_some, hu, Option.map_some], ?_⟩
  rw [← hG.slope]
  exact WithBot.coe_injective (hTime.symm.trans hLast)

private theorem pick_ref (Q : Input k) (d : Coordinates n) (G : Operands k n) (hG : Realizes G d Q)
    (t : Layer k) (hSpelled : OrdinaryProjectedActivation.Spelled d G t)
    (s : Machine k) (inv : Invariant Q Finset.univ t s) :
    (pick d G t s).out = DynamicSweep.pick s := by
  cases hM : s.status.active.root.next with
  | none => cases hP : s.pending <;> simp only [pick, DynamicSweep.pick, hM, hP]
  | some m =>
    cases hP : s.pending with
    | nil => simp only [pick, DynamicSweep.pick, hM, hP]
    | cons a rest =>
      have ha : a ∈ s.pending := hP.symm ▸ List.mem_cons_self
      obtain ⟨e, hPred, hTime⟩ := activation_edge d G hG t hSpelled inv a ha
      have hm := meeting_time inv m hM
      have hCmp : (signedLess G.upper d (G.slope e) (G.slope m.pair)).out = true ↔ a.time < m.time := by
        rw [ShortWordBridge.signedLess_spec, hTime, hm,
          ← hG.slope e,
          ← hG.slope m.pair] <;> rfl
      by_cases h : m.time ≤ a.time
      · simp only [pick, DynamicSweep.pick, hM, hP, hPred, ite_eq_left h, ite_eq_right (mt hCmp.mp h.not_gt)]
      · simp only [pick, DynamicSweep.pick, hM, hP, hPred, ite_eq_right h, ite_eq_left (hCmp.mpr (lt_of_not_ge h))]

private def insertTest (d : Coordinates n) (G : Operands k n)
    (e : Edge k) (u v : Fin k) : Bool :=
  (ShortWordBridge.statusCompare G.upper true d (G.ray e v) (G.ray e u)
    (G.x v) (G.x u)).out

private def lessHeight (d : Coordinates n) (G : Operands k n)
    (e : Edge k) (v : Fin k) : Bool :=
  (signedLess G.upper d (G.ray e v) (G.ray e e.1)).out

private def leHeight (d : Coordinates n) (G : Operands k n)
    (e : Edge k) (v : Fin k) : Bool :=
  !(signedLess G.upper d (G.ray e e.1) (G.ray e v)).out

private def dispatch (_Q : Input k) (d : Coordinates n) (G : Operands k n) (t : Layer k) (s : Machine k) : Event k → Counted (Machine k)
  | .meet m =>
    let out := StatusEvents.collideWithEdits (OrdinaryProjectedCache.join d G) m s.status (lessHeight d G m.pair) (leHeight d G m.pair)
      1179640 1179648
    ⟨⟨out.out, s.pending, some ⟨m.time,.meetings⟩⟩, out.steps + 16⟩
  | .activate a =>
    match predecessor t a.vertex with
    | none => ⟨s, 12⟩
    | some e =>
      let edited := StatusEvents.insertWithEdits (OrdinaryProjectedCache.join d G) a.vertex (insertTest d G e a.vertex) 3538932 s.status.active
      ⟨⟨⟨edited.out, s.status.answers⟩, s.pending.tail, some ⟨a.time,.activations⟩⟩, edited.steps + 24⟩

private theorem dispatch_ref (Q : Input k) (d : Coordinates n) (G : Operands k n) (hG : Realizes G d Q)
    (t : Layer k) (hSpelled : OrdinaryProjectedActivation.Spelled d G t)
    (s : Machine k) (inv : Invariant Q Finset.univ t s) {e : Event k}
    (he : DynamicSweep.pick s = some e) :

    (dispatch Q d G t s e).out = (DynamicSweep.dispatch Q s e).out ∧
      (dispatch Q d G t s e).steps ≤ 100000 * (DynamicSweep.dispatch Q s e).steps := by

  let rebuild := OrdinaryProjectedCache.join d G
  have hJoin {a b : MeetingTree.Tree k} (ha : MeetingTree.Valid Q a) (hb : MeetingTree.Valid Q b) :
      (rebuild a b).out = MeetingTree.join Q a b :=
    OrdinaryProjectedCache.join_ref Q d G hG ha hb
  have hJoinFee : ∀ a b, (rebuild a b).steps ≤ 4200000 := OrdinaryProjectedCache.join_steps d G
  cases e with
  | meet m =>
    have hm := meeting_time inv m (DynamicSweep.pick_meeting he).1
    have hRay (v : Fin k) : lineAt Q v m.time = signed G.upper ((G.ray m.pair v).formula.value d) := by
      rw [hm]
      exact (hG.ray m.pair v).symm
    have hL (v : Fin k) : lessHeight d G m.pair v = true ↔ lineAt Q v m.time < lineAt Q m.pair.1 m.time := by
      rw [hRay, hRay]
      exact ShortWordBridge.signedLess_spec G.upper d _ _
    have hH (v : Fin k) : leHeight d G m.pair v = true ↔ lineAt Q v m.time ≤ lineAt Q m.pair.1 m.time := by
      let cmp := signedLess G.upper d (G.ray m.pair m.pair.1) (G.ray m.pair v)
      have hCmp : cmp.out = true ↔ lineAt Q m.pair.1 m.time < lineAt Q v m.time := by
        rw [hRay, hRay]
        exact ShortWordBridge.signedLess_spec G.upper d _ _
      change (!cmp.out) = true ↔ _
      rw [← not_lt, ← hCmp]
      cases cmp.out <;> decide
    obtain ⟨hOut, hFee⟩ := StatusEvents.collideWithEdits_ref rebuild hJoin hJoinFee m s.status _ _ 1179640 1179648 hL hH inv.balanced.valid
      (by decide) (by decide)
    let updated := StatusEvents.collideWithEdits rebuild m s.status
      (lessHeight d G m.pair) (leHeight d G m.pair) 1179640 1179648
    let old := StatusEvents.collide Q m s.status
    have hUpdated : updated.out = old.out := hOut
    have hSteps : updated.steps ≤ 100000 * old.steps := hFee
    change (⟨updated.out, s.pending, some ⟨m.time, .meetings⟩⟩ : Machine k) =
        ⟨old.out, s.pending, some ⟨m.time, .meetings⟩⟩ ∧
      updated.steps + 16 ≤ 100000 * (old.steps + 16)
    exact ⟨by rw [hUpdated], by omega⟩
  | activate a =>
    obtain ⟨rest, hPending, _⟩ := DynamicSweep.pick_activation he
    have ha : a ∈ s.pending := hPending.symm ▸ List.mem_cons_self
    obtain ⟨edge, hPred, hTime⟩ := activation_edge d G hG t hSpelled inv a ha
    have hTest (v : Fin k) : insertTest d G edge a.vertex v = true ↔ MeetingTree.After Q a.time v a.vertex := by
      rw [hTime]
      unfold insertTest
      rw [ShortWordBridge.statusCompare_spec]
      dsimp only
      rw [hG.ray edge v, hG.ray edge a.vertex, hG.x v, hG.x a.vertex] <;> rfl
    obtain ⟨hOut, hFee⟩ := StatusEvents.insertWithEdits_ref rebuild hJoin hJoinFee a.time a.vertex _ 3538932 s.status.active inv.balanced.valid hTest (by decide)
    let updated := StatusEvents.insertWithEdits rebuild a.vertex
      (insertTest d G edge a.vertex) 3538932 s.status.active
    let old := StatusEvents.insertActive Q a.time a.vertex s.status.active
    have hUpdated : updated.out = old.out := hOut
    have hSteps : updated.steps ≤ 100000 * old.steps := hFee
    change (dispatch Q d G t s (.activate a)).out = (DynamicSweep.dispatch Q s (.activate a)).out ∧ _
    simp only [dispatch, DynamicSweep.dispatch, hPred]
    change (⟨⟨updated.out, s.status.answers⟩, s.pending.tail, some ⟨a.time, .activations⟩⟩ : Machine k) =
        ⟨⟨old.out, s.status.answers⟩, s.pending.tail, some ⟨a.time, .activations⟩⟩ ∧
      updated.steps + 24 ≤ 100000 * (old.steps + 16)
    exact ⟨by rw [hUpdated], by omega⟩

private def execute (Q : Input k) (d : Coordinates n) (G : Operands k n) (t : Layer k) : ℕ → Machine k → Counted (Machine k)
  | 0, s => ⟨s, 8⟩
  | fuel + 1, s =>
    let selected := pick d G t s
    match selected.out with
    | none => ⟨s, selected.steps + 16⟩
    | some e =>
      let advanced := dispatch Q d G t s e
      let rest := execute Q d G t fuel advanced.out
      ⟨rest.out, selected.steps + advanced.steps + rest.steps + 24⟩

private theorem execute_ref (Q : Input k) (d : Coordinates n) (G : Operands k n) (hG : Realizes G d Q)
    (hX : Function.Injective fun i => (Q.pt i).1)
    (t : Layer k) (hSpelled : OrdinaryProjectedActivation.Spelled d G t) (fuel : ℕ) (s : Machine k)
    (inv : Invariant Q Finset.univ t s) :

    (execute Q d G t fuel s).out = (DynamicSweep.execute Q fuel s).out ∧
      (execute Q d G t fuel s).steps ≤ 100000 * (DynamicSweep.execute Q fuel s).steps := by

  induction fuel generalizing s with
  | zero => exact ⟨rfl, by change 8 ≤ 100000*8; decide⟩
  | succ fuel ih =>
    let p := pick d G t s
    have hPick : p.out = DynamicSweep.pick s := pick_ref Q d G hG t hSpelled s inv
    have hPickFee : p.steps ≤ 1179656 := pick_steps d G t s
    cases he : DynamicSweep.pick s with
    | none =>
      have hNone : p.out = none := hPick.trans he
      change (execute Q d G t (fuel+1) s).out = _ ∧ _
      rw [execute, DynamicSweep.execute]
      dsimp only
      rw [show (pick d G t s).out = none from hNone, he]
      exact ⟨rfl, by change p.steps+16 ≤ 100000*16; omega⟩
    | some e =>
      let advanced := dispatch Q d G t s e
      let refAdvanced := DynamicSweep.dispatch Q s e
      have hSome : p.out = some e := hPick.trans he
      have hDispatch := dispatch_ref Q d G hG t hSpelled s inv he
      have hState : advanced.out = refAdvanced.out := hDispatch.1
      have hAdvanceFee : advanced.steps ≤ 100000*refAdvanced.steps := hDispatch.2
      have hAllow : DynamicSweep.AllowedLayer Finset.univ t := fun u _ _ => Finset.mem_univ u
      have hInv := (DynamicSweep.dispatch_transition hX hAllow inv he).invariant
      obtain ⟨hOut, hFee⟩ := ih refAdvanced.out hInv
      have hFeeQ : (execute Q d G t fuel refAdvanced.out).steps ≤
          100000 * (DynamicSweep.execute Q fuel refAdvanced.out).steps := hFee
      change (execute Q d G t (fuel+1) s).out = _ ∧ _
      rw [execute, DynamicSweep.execute]
      dsimp only
      rw [show (pick d G t s).out = some e from hSome, he]
      change (execute Q d G t fuel advanced.out).out = (DynamicSweep.execute Q fuel refAdvanced.out).out ∧
        p.steps + advanced.steps + (execute Q d G t fuel advanced.out).steps + 24 ≤
          100000*(refAdvanced.steps + (DynamicSweep.execute Q fuel refAdvanced.out).steps + 24)
      rw [hState]
      exact ⟨hOut, by omega⟩

def run (Q : Input k) (d : Coordinates n) (G : Operands k n) (t : Layer k) : Counted (Layer k) :=
  let activation := OrdinaryProjectedActivation.prepare d G t
  let done := execute Q d G t (2*k+1) (DynamicSweep.initial activation.out)
  ⟨done.out.status.answers, activation.steps + done.steps + 4*k + 16⟩

theorem run_ref (Q : Input k) (d : Coordinates n) (G : Operands k n) (hG : Realizes G d Q)
    (hX : Function.Injective fun i => (Q.pt i).1)
    (t : Layer k) (hSpelled : OrdinaryProjectedActivation.Spelled d G t) :

    (run Q d G t).out = (DynamicSweep.run Q t).out ∧
      (run Q d G t).steps ≤ 100000 * (DynamicSweep.run Q t).steps := by

  let oldPrep := DynamicSweep.prepare t
  let prep := OrdinaryProjectedActivation.prepare d G t
  obtain ⟨hPrep, hPrepCost⟩ := OrdinaryProjectedActivation.prepare_ref d G t hSpelled
  have hp : prep.out = oldPrep.out := hPrep
  have hc : prep.steps ≤ 100000*oldPrep.steps := hPrepCost
  let oldStart := DynamicSweep.initial oldPrep.out
  have hInit : Invariant Q Finset.univ t oldStart := DynamicSweep.initial_invariant Q Finset.univ t
  obtain ⟨hOut, hCost⟩ := execute_ref Q d G hG hX t hSpelled (2*k+1) oldStart hInit
  have hExecute : (execute Q d G t (2*k+1) oldStart).steps ≤
      100000 * (DynamicSweep.execute Q (2*k+1) oldStart).steps := hCost
  change (execute Q d G t (2*k+1) (DynamicSweep.initial prep.out)).out.status.answers =
      (DynamicSweep.execute Q (2*k+1) oldStart).out.status.answers ∧
    prep.steps + (execute Q d G t (2*k+1) (DynamicSweep.initial prep.out)).steps + 4*k+16 ≤
      100000*(oldPrep.steps + (DynamicSweep.execute Q (2*k+1) oldStart).steps + 4*k+16)
  rw [hp]
  change (execute Q d G t (2*k+1) oldStart).out.status.answers = _ ∧
    prep.steps + (execute Q d G t (2*k+1) oldStart).steps + 4*k+16 ≤
      100000 * (oldPrep.steps + (DynamicSweep.execute Q (2*k+1) oldStart).steps + 4*k+16)
  exact ⟨congrArg (fun s : Machine k => s.status.answers) hOut, by omega⟩

end
open StartWindows (Slice inRun)
open ShortWordBridge (PreparedRank)

theorem localLayer_ref (P : Input n) (R : PreparedRank P) (d : Coordinates n) (hd : d.Realizes P)
    (tag : Bool) (W : Slice n) (start : Fin W.count) (threshold : Threshold) (level : ℕ) :
    let Q := W.input (inRun R.input tag)
    let layer := (FastChains.tables Q Finset.univ start threshold (level+1)).out.1
    let next := run Q d (OrdinaryProjectedGeometry.localFrame R tag W) layer
    next.out = (DynamicSweep.run Q layer).out ∧ next.steps ≤ 100000*(DynamicSweep.run Q layer).steps := by
  let Q := W.input (inRun R.input tag)
  let G := OrdinaryProjectedGeometry.localFrame R tag W
  have hFrame : OrdinaryProjectedGeometry.Realizes G d Q := OrdinaryProjectedGeometry.localFrame_realizes P R d hd tag W
  have hParent : Function.Injective fun i => ((inRun R.input tag).pt i).1 := by
    simpa only [StartWindows.inRun_x] using R.input_x_injective
  have hX : Function.Injective fun i => (Q.pt i).1 := W.input_x_injective _ hParent
  apply run_ref Q d G hFrame hX
  intro q entry hEntry
  exact OrdinaryWordCoverage.windowLayer_word P R d hd tag W start q threshold hEntry

end ConvexLean.OrdinaryProjectedSweep
