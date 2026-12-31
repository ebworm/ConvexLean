import ConvexLean.AreaUpperQuietWrite
import ConvexLean.AreaUpperSegmentPair

/-! Every event has a right neighborhood of ordinary bridge points.
The strictly increasing segment chain also covers the negative seed. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

theorem fullUpperBridgeAt_line {n : Nat} (lift : Fin n → Lift) (run : FullUpperSweep n) (y : ℝ) :
    (fullUpperBridgeAt lift run y).abscissa =
      (bridgeLine (lift (fullUpperBridgeAt lift run y).left) (lift (fullUpperBridgeAt lift run y).right)).eval y := rfl

theorem fullUpperBridgeAt_ordinary_near {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (sites : List (Fin n)) (L R : Finset (Fin n)) (hSet : sites.toFinset = L ∪ R) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r)
    (run : FullUpperSweep n) (hChain : BridgeChain run.sweep.segments run.seed.ordinate) (last : BridgeSegment n)
    (hLast : run.sweep.segments.getLast? = some last) (hTop : last.top = none)
    (hValid : ∀ t, SpatialBridge.Valid lift t sites L R (some (fullUpperBridgeAt lift run t)))
    (hTurn : ∀ a b w, a ∈ L → b ∈ R → w ∈ L ∪ R → w ≠ a → w ≠ b → orient (lift a).1 (lift b).1 (lift w).1 ≠ 0)
    (y : ℝ) :
    ∃ radius > 0, ∀ t ∈ Set.Ioo y (y + radius),
      let bridge := fullUpperBridgeAt lift run t
      ∀ w ∈ L ∪ R, value (bridge.abscissa, t) (lift w) = value (bridge.abscissa, t) (lift bridge.left) →
        w = bridge.left ∨ w = bridge.right := by
  let pair := upperSegmentPairAfter y run.sweep.segments (run.seed.left, run.seed.right)
  obtain ⟨radius, hRadius, hPair⟩ := fullUpperPairAfter_near lift run hChain last hLast hTop y
  refine ⟨radius, hRadius, fun t ht => ?_⟩
  have hLeft (s : ℝ) (hs : s ∈ Set.Ioo y (y + radius)) : (fullUpperBridgeAt lift run s).left = pair.1 :=
    congrArg Prod.fst (hPair s hs)
  have hRight (s : ℝ) (hs : s ∈ Set.Ioo y (y + radius)) : (fullUpperBridgeAt lift run s).right = pair.2 :=
    congrArg Prod.snd (hPair s hs)
  have hL : pair.1 ∈ L := hLeft t ht ▸ (hValid t).1
  have hR : pair.2 ∈ R := hRight t ht ▸ (hValid t).2.1
  have hBest (s : ℝ) (hs : s ∈ Set.Ioo y (y + radius)) : upperPairAt lift (L ∪ R) pair.1 pair.2 s := by
    intro w hw
    have hSite : w ∈ sites := List.mem_toFinset.mp (hSet.symm ▸ hw)
    have hOpt := (hValid s).2.2.2 w hSite
    rw [fullUpperBridgeAt_line, hLeft s hs, hRight s hs] at hOpt
    exact hOpt
  let a := (y + t) / 2
  let b := (y + radius + t) / 2
  have ha : a ∈ Set.Ioo y (y + radius) := ⟨by dsimp [a]; linarith only [ht.1], by dsimp [a]; linarith only [ht.2, hRadius]⟩
  have hb : b ∈ Set.Ioo y (y + radius) := ⟨by dsimp [b]; linarith only [ht.1, hRadius], by dsimp [b]; linarith only [ht.2]⟩
  have ht' : t ∈ Set.Ioo a b := ⟨by dsimp [a]; linarith only [ht.1], by dsimp [b]; linarith only [ht.2]⟩
  have hOrdinary := upperBridge_ordinary_inside lift hX L R hSep pair.1 pair.2 hL hR a b t ht' (hBest a ha) (hBest b hb)
    (fun w hw hl hr => hTurn pair.1 pair.2 w hL hR hw hl hr)
  dsimp only
  rw [fullUpperBridgeAt_line, hLeft t ht, hRight t ht]
  exact hOrdinary

end ConvexLean.AreaEnvelope
