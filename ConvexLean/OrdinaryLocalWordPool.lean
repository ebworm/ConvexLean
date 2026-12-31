import ConvexLean.OrdinaryProjectedSweep
import ConvexLean.OrdinaryWindowFirstLayer
import ConvexLean.LocalStartRound

/-! The actual endpoint pool on a local slice, with a finite integer first layer
    followed by integer dynamic layers and the standard predecessor recovery. -/
noncomputable section
namespace ConvexLean.OrdinaryLocalWordPool

open Cost (Counted)
open GeometricWordSize
open ChainReplacement (Layer Threshold)
open StartWindows (Slice inRun)
open ShortWordBridge (PreparedRank)
open OrdinaryWordAgenda (CutMark)

variable {m n : ℕ}

private def tables (p : Fin m) (θ : Threshold) (first : Unit → Counted (Layer m))
    (positive : Layer m → Counted (Layer m)) : ℕ → Counted (Layer m × List (Layer m))
  | 0 => ⟨(ChainReplacement.initial Finset.univ p θ, []), 20*m+16⟩
  | l+1 =>
    let before := tables p θ first positive l
    let next := if l = 0 then first () else positive before.out.1
    ⟨(next.out, before.out.1 :: before.out.2), before.steps + next.steps + 12⟩

private theorem tables_ref (Q : Input m) (p : Fin m) (θ : Threshold) (first : Unit → Counted (Layer m))
    (positive : Layer m → Counted (Layer m))
    (hFirst : (first ()).out = ChainReplacement.firstLayer Q Finset.univ p θ)
    (hFirstSteps : (first ()).steps ≤ 100000*(64*m+32))
    (hPositive : ∀ level, let layer := (FastChains.tables Q Finset.univ p θ (level+1)).out.1
      (positive layer).out = (DynamicSweep.run Q layer).out ∧
        (positive layer).steps ≤ 100000*(DynamicSweep.run Q layer).steps)
    (l : ℕ) :
    let old := FastChains.tables Q Finset.univ p θ l
    (tables p θ first positive l).out = old.out ∧ (tables p θ first positive l).steps ≤ 100000*old.steps := by
  induction l with
  | zero => exact ⟨rfl, by change 20*m+16 ≤ 100000*(20*m+16); omega⟩
  | succ l ih =>
    let new := tables p θ first positive l
    let old := FastChains.tables Q Finset.univ p θ l
    have hPrev : new.out = old.out := ih.1
    have hCost : new.steps ≤ 100000*old.steps := ih.2
    change (tables p θ first positive (l+1)).out = (FastChains.tables Q Finset.univ p θ (l+1)).out ∧ _
    rw [tables, FastChains.tables]
    change ((if l = 0 then first () else positive new.out.1).out, new.out.1 :: new.out.2) =
        ((DynamicSweep.nextLayer Q Finset.univ p θ l old.out.1).out, old.out.1 :: old.out.2) ∧
      new.steps + (if l = 0 then first () else positive new.out.1).steps + 12 ≤
        100000 * (old.steps + (DynamicSweep.nextLayer Q Finset.univ p θ l old.out.1).steps + 12)
    rw [hPrev]
    cases l with
    | zero =>
      simp only [ite_true, hFirst, DynamicSweep.nextLayer, true_and]
      change 20*m+16+(first ()).steps+12 ≤ 100000*(20*m+16+(64*m+32)+12)
      omega
    | succ l =>
      have hp := hPositive l
      have hPos : (positive old.out.1).out = (DynamicSweep.run Q old.out.1).out := hp.1
      have hPosSteps : (positive old.out.1).steps ≤ 100000*(DynamicSweep.run Q old.out.1).steps := hp.2
      simp only [Nat.succ_ne_zero, ite_false, DynamicSweep.nextLayer, hPos, true_and]
      omega

def sliceHistory (d : Coordinates n) {P : Input n} (R : PreparedRank P) (tag : Bool)
    (mark : CutMark n) (l : ℕ) (W : Slice n) (start : Fin W.count) : Counted (Layer W.count × List (Layer W.count)) :=
  let Q := W.input (inRun R.input tag)
  let first := fun _ : Unit => OrdinaryWindowFirstLayer.run d tag (fun q => R.origin (W.embed q)) mark.left mark.right start
  let positive := OrdinaryProjectedSweep.run Q d (OrdinaryProjectedGeometry.localFrame R tag W)
  tables start (mark.decode d tag).slope first positive l

theorem sliceHistory_ref (P : Input n) (R : PreparedRank P) (d : Coordinates n) (hd : d.Realizes P)
    (tag : Bool) (mark : CutMark n) (l : ℕ) (W : Slice n) (start : Fin W.count) :
    let old := FastChains.tables (W.input (inRun R.input tag)) Finset.univ start (mark.decode d tag).slope l
    (sliceHistory d R tag mark l W start).out = old.out ∧
      (sliceHistory d R tag mark l W start).steps ≤ 100000*old.steps := by
  let Q := W.input (inRun R.input tag)
  let origin := fun q => R.origin (W.embed q)
  let first := fun _ : Unit => OrdinaryWindowFirstLayer.run d tag origin mark.left mark.right start
  let positive := OrdinaryProjectedSweep.run Q d (OrdinaryProjectedGeometry.localFrame R tag W)
  have hFirst := OrdinaryWindowFirstLayer.run_out P R d hd tag W mark start
  have hFirstSteps := OrdinaryWindowFirstLayer.run_steps d tag origin mark.left mark.right start
  have hPositive := OrdinaryProjectedSweep.localLayer_ref P R d hd tag W start (mark.decode d tag).slope
  exact tables_ref Q start (mark.decode d tag).slope first positive hFirst hFirstSteps hPositive l

theorem sliceHistory_length (d : Coordinates n) {P : Input n} (R : PreparedRank P) (tag : Bool)
    (mark : CutMark n) (l : ℕ) (W : Slice n) (start : Fin W.count) :
    (sliceHistory d R tag mark l W start).out.2.length = l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    change ((sliceHistory d R tag mark l W start).out.1 :: (sliceHistory d R tag mark l W start).out.2).length = l+1
    rw [List.length_cons, ih]

def slicePool (d : Coordinates n) {P : Input n} (R : PreparedRank P) (tag : Bool)
    (mark : CutMark n) (l : ℕ) (W : Slice n) (start : Fin W.count) : Counted (List (FastChains.Chosen W.count)) :=
  FastChains.poolFrom start (sliceHistory d R tag mark l W start)

theorem slicePool_ref (P : Input n) (R : PreparedRank P) (d : Coordinates n) (hd : d.Realizes P)
    (tag : Bool) (mark : CutMark n) (l : ℕ) (W : Slice n) (start : Fin W.count) :
    let old := FastChains.pool (W.input (inRun R.input tag)) Finset.univ start (mark.decode d tag).slope l
    (slicePool d R tag mark l W start).out = old.out ∧ (slicePool d R tag mark l W start).steps ≤ 100000*old.steps := by
  obtain ⟨hOut, hSteps⟩ := sliceHistory_ref P R d hd tag mark l W start
  exact FastChains.poolFrom_ref (W.input (inRun R.input tag)) start (mark.decode d tag).slope l _ hOut hSteps

def localPool (d : Coordinates n) {P : Input n} (R : PreparedRank P) (tag : Bool)
    (width l : ℕ) (hWidth : 0 < width) (mark : CutMark n) : Counted (List (FastChains.Chosen n)) :=
  StartWindows.localPoolWith width mark.point hWidth (slicePool d R tag mark l)

theorem localPool_ref (P : Input n) (R : PreparedRank P) (d : Coordinates n) (hd : d.Realizes P)
    (tag : Bool) (width l : ℕ) (hWidth : 0 < width) (mark : CutMark n) :
    let old := StartWindows.localPool (inRun R.input tag) width mark.point (mark.decode d tag).slope l hWidth
    (localPool d R tag width l hWidth mark).out = old.out ∧ (localPool d R tag width l hWidth mark).steps ≤ 100000*old.steps :=
  StartWindows.localPoolWith_ref (inRun R.input tag) width mark.point (mark.decode d tag).slope l hWidth
    (slicePool d R tag mark l) (slicePool_ref P R d hd tag mark l)

def roundPool (d : Coordinates n) {P : Input n} (R : PreparedRank P) (tag : Bool)
    (width l : ℕ) (hWidth : 0 < width) (marks : List (CutMark n)) : Counted (List (StartWindows.RoundChoice n)) :=
  StartWindows.roundPoolWith (CutMark.decode d tag) (localPool d R tag width l hWidth) marks

theorem roundPool_ref (P : Input n) (R : PreparedRank P) (d : Coordinates n) (hd : d.Realizes P) (tag : Bool)
    (width l : ℕ) (hWidth : 0 < width) (marks : List (CutMark n)) :
    let old := StartWindows.roundPool (inRun R.input tag) width l hWidth (marks.map (CutMark.decode d tag))
    (roundPool d R tag width l hWidth marks).out = old.out ∧
      (roundPool d R tag width l hWidth marks).steps ≤ 100000*old.steps :=
  StartWindows.roundPoolWith_ref (inRun R.input tag) width l hWidth (CutMark.decode d tag)
    (localPool d R tag width l hWidth) (localPool_ref P R d hd tag width l hWidth) marks

end ConvexLean.OrdinaryLocalWordPool
