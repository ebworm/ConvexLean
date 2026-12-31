import ConvexLean.OrdinaryWordAgenda
import ConvexLean.OrdinaryMarkedFirstLayer

/-! A finite candidate carries the two edge pairs of its cut into the
    integer frame comparison of the first marked layer. -/
namespace ConvexLean.OrdinaryCutTrials

open Cost (Counted)
open GeometricWordSize
open ShortWordBridge (PreparedRank)
open OrdinaryWordAgenda (CutMark)

variable {n : ℕ}

structure TaggedCutMark (n : ℕ) where
  tag : Bool
  mark : CutMark n

inductive Trial (n : ℕ) where
  | initial (point : Fin n)
  | finite (mark : TaggedCutMark n)

noncomputable section

def TaggedCutMark.decode (d : Coordinates n) (m : TaggedCutMark n) : StartWindows.RunMark n :=
  ⟨m.tag, m.mark.decode d m.tag⟩

def Trial.decode (d : Coordinates n) : Trial n → ShortStarts.Trial n
  | .initial p => .initial p
  | .finite m => .finite (m.decode d)

def Trial.run (P : Input n) (d : Coordinates n) (R : PreparedRank P) (U : ℕ) (t : Trial n) :
    Counted (Option (List (Fin n))) :=
  match t with
  | .initial p => OrdinaryMarkedFirstLayer.testTrial P d R (.initial p) none U
  | .finite m => OrdinaryMarkedFirstLayer.testTrial P d R (.finite (m.decode d)) (some (m.mark.left,m.mark.right)) U

theorem Trial.run_ref (P : Input n) (d : Coordinates n) (hd : d.Realizes P) (R : PreparedRank P)
    (U : ℕ) (t : Trial n) :
    (t.run P d R U).out = ((t.decode d).run R.input U).out ∧
      (t.run P d R U).steps ≤ ((t.decode d).run R.input U).steps + (3539000 * n + 32) := by
  cases t with
  | initial p =>
    let mark : PackedCounts.Mark n := ⟨p, none⟩
    let new := OrdinaryMarkedFirstLayer.test P d R false mark none U
    let old := ShortMark.run R.input mark U
    obtain ⟨hOut, hSteps⟩ := OrdinaryMarkedFirstLayer.test_ref P d hd R false mark none rfl U
    have hs : new.steps ≤ old.steps + 3539000 * n + 32 := hSteps
    change new.out = old.out ∧ new.steps ≤ old.steps + (3539000 * n + 32)
    exact ⟨hOut, by omega⟩
  | finite m =>
    let cut := some (m.mark.left,m.mark.right)
    let new := OrdinaryMarkedFirstLayer.test P d R m.tag (ShortMark.finite (m.mark.decode d m.tag)) cut U
    let old := ShortMark.run (StartWindows.inRun R.input m.tag) (ShortMark.finite (m.mark.decode d m.tag)) U
    obtain ⟨hOut, hSteps⟩ := OrdinaryMarkedFirstLayer.test_ref P d hd R m.tag _ cut (CutMark.spells d m.tag m.mark) U
    have hh : new.out = old.out := hOut
    have hs : new.steps ≤ old.steps + 3539000 * n + 32 := hSteps
    change new.out.map (ShortMark.restore m.tag) = old.out.map (ShortMark.restore m.tag) ∧
      new.steps + 8 * (new.out.map List.length).getD 0 + 8 ≤
        old.steps + 8 * (old.out.map List.length).getD 0 + 8 + (3539000 * n + 32)
    rw [hh]
    exact ⟨rfl, by omega⟩

private theorem run_min_charge (Q : Input n) (m : PackedCounts.Mark n) (U : ℕ) :
    8 * n + 24 ≤ (ShortMark.run Q m U).steps := by
  unfold ShortMark.run
  dsimp only
  split
  · dsimp only; omega
  · split <;> dsimp only <;> omega

private theorem trial_min_charge (Q : Input n) (U : ℕ) (t : ShortStarts.Trial n) :
    8 * n + 24 ≤ (t.run Q U).steps := by
  cases t with
  | initial p => exact run_min_charge Q ⟨p, none⟩ U
  | finite m =>
    have h := run_min_charge (StartWindows.inRun Q m.tag) (ShortMark.finite m.mark) U
    simp only [ShortStarts.Trial.run, ShortMark.runTagged]
    omega

theorem Trial.run_scale (P : Input n) (d : Coordinates n) (hd : d.Realizes P) (R : PreparedRank P)
    (U : ℕ) (t : Trial n) :
    (t.run P d R U).out = ((t.decode d).run R.input U).out ∧
      (t.run P d R U).steps ≤ 500000 * ((t.decode d).run R.input U).steps := by
  have h := t.run_ref P d hd R U
  have hFee := h.2
  have hMin := trial_min_charge R.input U (t.decode d)
  exact ⟨h.1, by omega⟩

def scan (P : Input n) (d : Coordinates n) (R : PreparedRank P) (U : ℕ) :
    List (Trial n) → Counted (Option (List (Fin n)))
  | [] => ⟨none, 4⟩
  | t :: ts =>
    let first := t.run P d R U
    let rest := scan P d R U ts
    let a := ShortStarts.outputSize first.out
    let b := ShortStarts.outputSize rest.out
    ⟨(if b ≤ a then first.out else rest.out), first.steps + rest.steps + 4 * (a + b) + 12⟩

theorem scan_ref (P : Input n) (d : Coordinates n) (hd : d.Realizes P) (R : PreparedRank P)
    (U : ℕ) (ts : List (Trial n)) :
    let ref := ShortStarts.scan R.input U (ts.map (Trial.decode d))
    (scan P d R U ts).out = ref.out ∧ (scan P d R U ts).steps ≤ 500000 * ref.steps := by
  induction ts with
  | nil => exact ⟨rfl, by change 4 ≤ 500000 * 4; decide⟩
  | cons t ts ih =>
    obtain ⟨hOut, hSteps⟩ := t.run_scale P d hd R U
    simp only [scan, ShortStarts.scan, List.map_cons, hOut, ih.1, true_and]
    have hTail : (scan P d R U ts).steps ≤ 500000 * (ShortStarts.scan R.input U (ts.map (Trial.decode d))).steps := ih.2
    omega

end
end ConvexLean.OrdinaryCutTrials
