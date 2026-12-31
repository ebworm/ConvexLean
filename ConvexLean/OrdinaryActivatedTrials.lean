import ConvexLean.OrdinaryActivatedMark
import ConvexLean.OrdinaryCutTrials

/-! Dispatch cut-marked trials through the integer activation queues. -/
namespace ConvexLean.OrdinaryActivatedTrials

open Cost (Counted)
open GeometricWordSize
open ShortWordBridge (PreparedRank)
open OrdinaryCutTrials (Trial)
open OrdinaryWordAgenda (CutMark)

noncomputable section

variable {n : ℕ}

def run (P : Input n) (d : Coordinates n) (R : PreparedRank P) (U : ℕ) (trial : Trial n) :
    Counted (Option (List (Fin n))) :=
  match trial with
  | .initial p => OrdinaryActivatedMark.test P d R false ⟨p,none⟩ none U
  | .finite m =>
    let test := OrdinaryActivatedMark.test P d R m.tag (ShortMark.finite (m.mark.decode d m.tag)) (some (m.mark.left,m.mark.right)) U
    ⟨test.out.map (ShortMark.restore m.tag), test.steps + 8 * ((test.out.map List.length).getD 0) + 8⟩

theorem run_ref (P : Input n) (d : Coordinates n) (hd : d.Realizes P) (R : PreparedRank P)
    (U : ℕ) (t : Trial n) (hValid : (t.decode d).Valid R.input) :
    (run P d R U t).out = ((t.decode d).run R.input U).out ∧
      (run P d R U t).steps ≤ 100000 * ((t.decode d).run R.input U).steps + 3539000*n+32 := by
  cases t with
  | initial p =>
    have hv : (⟨p,none⟩ : PackedCounts.Mark n).Valid (StartWindows.inRun R.input false) := by
      simp [PackedCounts.Mark.Valid]
    exact OrdinaryActivatedMark.test_ref P d hd R false ⟨p,none⟩ none rfl hv U
  | finite m =>
    let cut := some (m.mark.left,m.mark.right)
    let new := OrdinaryActivatedMark.test P d R m.tag (ShortMark.finite (m.mark.decode d m.tag)) cut U
    let ref := ShortMark.run (StartWindows.inRun R.input m.tag) (ShortMark.finite (m.mark.decode d m.tag)) U
    have hv : (ShortMark.finite (m.mark.decode d m.tag)).Valid (StartWindows.inRun R.input m.tag) := hValid
    have hh := OrdinaryActivatedMark.test_ref P d hd R m.tag _ cut (CutMark.spells d m.tag m.mark) hv U
    have hOut : new.out = ref.out := hh.1
    have hSteps : new.steps ≤ 100000 * ref.steps + 3539000*n+32 := hh.2
    change new.out.map (ShortMark.restore m.tag) = ref.out.map (ShortMark.restore m.tag) ∧
      new.steps + 8 * ((new.out.map List.length).getD 0) + 8 ≤
        100000 * (ref.steps + 8 * ((ref.out.map List.length).getD 0) + 8) + 3539000*n+32
    rw [hOut]
    exact ⟨rfl, by omega⟩

private theorem layers_min (Q : Input n) (p : Fin n) (limit : ℕ) : 20*n+20 ≤ (ShortLayers.layers Q p limit).steps := by
  have hTables : ∀ k, 20*n+16 ≤ (FastChains.tables Q Finset.univ p ⊥ k).steps := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ l ih =>
      simp only [FastChains.tables]
      omega
  have hFee := hTables limit
  change 20*n+20 ≤ (FastChains.tables Q Finset.univ p ⊥ limit).steps + 4
  omega

private theorem mark_min (Q : Input n) (m : PackedCounts.Mark n) (U : ℕ) : 48*n+64 ≤ (ShortMark.run Q m U).steps := by
  have hl := layers_min (m.frame Q) m.point (2*U)
  have hu := layers_min (ShortMark.reflected (m.frame Q)) m.point (2*U)
  unfold ShortMark.run
  dsimp only
  split
  · dsimp only; omega
  · split <;> dsimp only <;> omega

private theorem trial_min (Q : Input n) (t : ShortStarts.Trial n) (U : ℕ) : 48*n+64 ≤ (t.run Q U).steps := by
  cases t with
  | initial p => exact mark_min Q ⟨p,none⟩ U
  | finite m =>
    have h := mark_min (StartWindows.inRun Q m.tag) (ShortMark.finite m.mark) U
    simp only [ShortStarts.Trial.run, ShortMark.runTagged]
    omega

theorem run_scale (P : Input n) (d : Coordinates n) (hd : d.Realizes P) (R : PreparedRank P)
    (U : ℕ) (t : Trial n) (hValid : (t.decode d).Valid R.input) :
    (run P d R U t).out = ((t.decode d).run R.input U).out ∧
      (run P d R U t).steps ≤ 500000 * ((t.decode d).run R.input U).steps := by
  have h := run_ref P d hd R U t hValid
  have hFee := h.2
  have hMin := trial_min R.input (t.decode d) U
  exact ⟨h.1, by omega⟩

def scan (P : Input n) (d : Coordinates n) (R : PreparedRank P) (U : ℕ) :
    List (Trial n) → Counted (Option (List (Fin n)))
  | [] => ⟨none, 4⟩
  | t :: ts =>
    let first := run P d R U t
    let rest := scan P d R U ts
    let a := ShortStarts.outputSize first.out
    let b := ShortStarts.outputSize rest.out
    ⟨(if b ≤ a then first.out else rest.out), first.steps + rest.steps + 4 * (a + b) + 12⟩

theorem scan_ref (P : Input n) (d : Coordinates n) (hd : d.Realizes P) (R : PreparedRank P)
    (U : ℕ) (ts : List (Trial n)) (hValid : ∀ t ∈ ts, (t.decode d).Valid R.input) :
    let ref := ShortStarts.scan R.input U (ts.map (Trial.decode d))
    (scan P d R U ts).out = ref.out ∧ (scan P d R U ts).steps ≤ 500000 * ref.steps := by
  induction ts with
  | nil => exact ⟨rfl, by change 4 ≤ 500000*4; decide⟩
  | cons t ts ih =>
    obtain ⟨hOut, hFee⟩ := run_scale P d hd R U t (hValid t List.mem_cons_self)
    have hh := ih (fun a ha => hValid a (List.mem_cons_of_mem _ ha))
    have hTail : (scan P d R U ts).steps ≤ 500000 * (ShortStarts.scan R.input U (ts.map (Trial.decode d))).steps := hh.2
    simp only [scan, ShortStarts.scan, List.map_cons, hOut, hh.1, true_and]
    omega

end
end ConvexLean.OrdinaryActivatedTrials
