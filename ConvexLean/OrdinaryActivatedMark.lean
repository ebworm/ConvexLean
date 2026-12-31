import ConvexLean.OrdinaryMarkedFirstLayer
import ConvexLean.OrdinaryDynamicWord

/-! Use integer activation ordering on every positive layer of a marked test. -/
namespace ConvexLean.OrdinaryActivatedMark

open Cost (Counted)
open GeometricWordSize
open ChainReplacement (Layer)
open ShortWordBridge (PreparedRank Cut CutSpells activeFrame)

noncomputable section

variable {n : ℕ}

private def tables (Q : Input n) (p : Fin n) (first : Unit → Counted (Layer n)) (positive : Layer n → Counted (Layer n)) :
    ℕ → Counted (Layer n × List (Layer n))
  | 0 => ⟨(ChainReplacement.initial Finset.univ p ⊥, []), 20 * n + 16⟩
  | l + 1 =>
    let before := tables Q p first positive l
    let next := if l = 0 then first () else positive before.out.1
    ⟨(next.out, before.out.1 :: before.out.2), before.steps + next.steps + 12⟩

private theorem tables_ref (Q : Input n) (p : Fin n) (first : Unit → Counted (Layer n)) (positive : Layer n → Counted (Layer n))
    (hFirst : (first ()).out = ChainReplacement.firstLayer Q Finset.univ p ⊥)
    (hPositive : ∀ level, let state := (FastChains.tables Q Finset.univ p ⊥ (level+1)).out.1
      (positive state).out = (DynamicSweep.run Q state).out ∧ (positive state).steps ≤ 100000 * (DynamicSweep.run Q state).steps)
    (limit : ℕ) :
    let old := FastChains.tables Q Finset.univ p ⊥ limit
    (tables Q p first positive limit).out = old.out ∧
      (tables Q p first positive limit).steps ≤ 100000 * old.steps + (first ()).steps := by
  induction limit with
  | zero =>
    constructor
    · rfl
    · change 20*n+16 ≤ 100000 * (20*n+16) + (first ()).steps
      omega
  | succ l ih =>
    let new := tables Q p first positive l
    let old := FastChains.tables Q Finset.univ p ⊥ l
    have hPrev : new.out = old.out := ih.1
    have hCost : new.steps ≤ 100000 * old.steps + (first ()).steps := ih.2
    change (tables Q p first positive (l + 1)).out = (FastChains.tables Q Finset.univ p ⊥ (l + 1)).out ∧ _
    rw [tables, FastChains.tables]
    change ((if l = 0 then first () else positive new.out.1).out, new.out.1 :: new.out.2) =
        ((DynamicSweep.nextLayer Q Finset.univ p ⊥ l old.out.1).out, old.out.1 :: old.out.2) ∧
      new.steps + (if l = 0 then first () else positive new.out.1).steps + 12 ≤
        100000 * (old.steps + (DynamicSweep.nextLayer Q Finset.univ p ⊥ l old.out.1).steps + 12) + (first ()).steps
    rw [hPrev]
    cases l with
    | zero =>
      simp only [ite_true, hFirst, DynamicSweep.nextLayer, true_and]
      change 20*n+16+(first ()).steps+12 ≤ 100000*(20*n+16+(64*n+32)+12)+(first ()).steps
      omega
    | succ l =>
      have hp := hPositive l
      change (positive old.out.1).out = (DynamicSweep.run Q old.out.1).out ∧
        (positive old.out.1).steps ≤ 100000 * (DynamicSweep.run Q old.out.1).steps at hp
      have hpCost := hp.2
      simp only [Nat.succ_ne_zero, ite_false, DynamicSweep.nextLayer, hp.1, true_and]
      omega

private def layers (d : Coordinates n) {P : Input n} (R : PreparedRank P) (tag upper : Bool)
    (mark : PackedCounts.Mark n) (cut : Cut n) (limit : ℕ) : Counted (List (Layer n)) :=
  let Q := activeFrame R tag mark upper
  let t := tables Q mark.point (fun _ => OrdinaryMarkedFirstLayer.run d R tag upper cut mark.point)
    (OrdinaryDynamicWord.run Q d R tag upper cut) limit
  ⟨t.out.1 :: t.out.2, t.steps + 4⟩

private theorem layers_ref (P : Input n) (d : Coordinates n) (hd : d.Realizes P) (R : PreparedRank P)
    (tag upper : Bool) (mark : PackedCounts.Mark n) (cut : Cut n) (hCut : CutSpells d tag cut mark)
    (hX : Function.Injective (fun i => ((activeFrame R tag mark upper).pt i).1)) (limit : ℕ) :
    let ref := ShortLayers.layers (activeFrame R tag mark upper) mark.point limit
    (layers d R tag upper mark cut limit).out = ref.out ∧
      (layers d R tag upper mark cut limit).steps ≤ 100000 * ref.steps + 1769500 * n + 16 := by
  let Q := activeFrame R tag mark upper
  let p := mark.point
  let first := fun _ : Unit => OrdinaryMarkedFirstLayer.run d R tag upper cut p
  let positive := OrdinaryDynamicWord.run Q d R tag upper cut
  have h := tables_ref Q p first positive (OrdinaryMarkedFirstLayer.run_out P d hd R tag upper mark cut hCut)
    (fun level => OrdinaryDynamicWord.actualLayer_ref P d hd R tag upper mark cut hCut level hX) limit
  have hOut : (tables Q p first positive limit).out = (FastChains.tables Q Finset.univ p ⊥ limit).out := h.1
  have hFee : (tables Q p first positive limit).steps ≤ 100000 * (FastChains.tables Q Finset.univ p ⊥ limit).steps + (1769500*n+16) := h.2
  change (tables Q p first positive limit).out.1 :: (tables Q p first positive limit).out.2 =
      (FastChains.tables Q Finset.univ p ⊥ limit).out.1 :: (FastChains.tables Q Finset.univ p ⊥ limit).out.2 ∧
    (tables Q p first positive limit).steps + 4 ≤ 100000 * ((FastChains.tables Q Finset.univ p ⊥ limit).steps + 4) + 1769500*n+16
  rw [hOut]
  exact ⟨rfl, by omega⟩

private theorem finish_min (p : Fin n) (limit : ℕ) (lower upper : Counted (List (Layer n))) :
    lower.steps + upper.steps ≤ (OrdinaryMarkedFirstLayer.finish p limit lower upper).steps := by
  unfold OrdinaryMarkedFirstLayer.finish
  dsimp only
  split
  · dsimp only; omega
  · split <;> dsimp only <;> omega

def test (P : Input n) (d : Coordinates n) (R : PreparedRank P) (tag : Bool)
    (mark : PackedCounts.Mark n) (cut : Cut n) (U : ℕ) : Counted (Option (List (Fin n))) :=
  OrdinaryMarkedFirstLayer.finish mark.point (2*U) (layers d R tag false mark cut (2*U)) (layers d R tag true mark cut (2*U))

theorem test_ref (P : Input n) (d : Coordinates n) (hd : d.Realizes P) (R : PreparedRank P) (tag : Bool)
    (mark : PackedCounts.Mark n) (cut : Cut n) (hCut : CutSpells d tag cut mark)
    (hValid : mark.Valid (StartWindows.inRun R.input tag)) (U : ℕ) :
    let ref := ShortMark.run (StartWindows.inRun R.input tag) mark U
    (test P d R tag mark cut U).out = ref.out ∧
      (test P d R tag mark cut U).steps ≤ 100000 * ref.steps + 3539000 * n + 32 := by
  let p := mark.point
  let limit := 2*U
  let fee := 1769500*n+16
  let lower := layers d R tag false mark cut limit
  let upper := layers d R tag true mark cut limit
  let refLower := ShortLayers.layers (activeFrame R tag mark false) p limit
  let refUpper := ShortLayers.layers (activeFrame R tag mark true) p limit
  let ref := OrdinaryMarkedFirstLayer.finish p limit refLower refUpper
  have hX : Function.Injective fun i => ((StartWindows.inRun R.input tag).pt i).1 := by
    simpa only [StartWindows.inRun_x] using R.input_x_injective
  have hFrame : ∀ upper, Function.Injective fun i => ((activeFrame R tag mark upper).pt i).1 := by
    have hh := ShortMark.frame_x_injective (StartWindows.inRun R.input tag) mark hX hValid
    intro b
    cases b <;> exact hh
  have hl := layers_ref P d hd R tag false mark cut hCut (hFrame false) limit
  have hu := layers_ref P d hd R tag true mark cut hCut (hFrame true) limit
  have hL : lower.steps ≤ refLower.steps + (99999 * refLower.steps + fee) := by
    have hh : lower.steps ≤ 100000 * refLower.steps + fee := by simpa only [fee, Nat.add_assoc] using hl.2
    omega
  have hU : upper.steps ≤ refUpper.steps + (99999 * refUpper.steps + fee) := by
    have hh : upper.steps ≤ 100000 * refUpper.steps + fee := by simpa only [fee, Nat.add_assoc] using hu.2
    omega
  have hf := OrdinaryMarkedFirstLayer.finish_ref p limit lower upper refLower refUpper _ _ hl.1 hu.1 hL hU
  have hSum : refLower.steps + refUpper.steps ≤ ref.steps := finish_min p limit refLower refUpper
  change (OrdinaryMarkedFirstLayer.finish p limit lower upper).out = ref.out ∧
    (OrdinaryMarkedFirstLayer.finish p limit lower upper).steps ≤ 100000 * ref.steps + 3539000*n+32
  have hFee : (OrdinaryMarkedFirstLayer.finish p limit lower upper).steps ≤
      ref.steps + (99999 * refLower.steps + fee) + (99999 * refUpper.steps + fee) := hf.2
  exact ⟨hf.1, by dsimp only [fee] at hFee; omega⟩

end
end ConvexLean.OrdinaryActivatedMark
