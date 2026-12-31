import ConvexLean.AreaIndexedUpperTransition
import ConvexLean.AreaUpperNegativeSeed

/-! The computed unbounded seed initializes the exact invariant of the
indexed sweep. Its strict contacts persist immediately above the seed. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped Classical

theorem upperNegativeSeed_initialInvariant {n : Nat} (lift : Fin n → Lift)
    (hX : StrictMono fun v => (lift v).1.1) (sites : List (Fin n)) (L R : Finset (Fin n))
    (hSet : sites.toFinset = L ∪ R) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r)
    (rows : Array (BoundaryCursorData (Fin n))) (hRows : rows.size = n)
    (seed : UpperNegativeSeed (Fin n)) (hSeed : UpperNegativeSeed.Valid lift sites L R (some seed)) :
    IndexedUpperInvariant lift L R rows
      ⟨rows, Array.replicate n [], Array.replicate n 0, 1, seed.ordinate, seed.left, seed.right⟩ := by
  refine ⟨hRows, by simp, by simp, ?_, hSeed.1, hSeed.2.1, fun _ _ _ => rfl, ?_⟩
  · intro i
    simp [Array.getD_eq_getD_getElem?, i.isLt]
  · let line := bridgeLine (lift seed.left) (lift seed.right)
    let other := ((L ∪ R).erase seed.left).erase seed.right
    let good := ⋂ i ∈ (other : Set (Fin n)),
      {y : ℝ | value (line.eval y, y) (lift i) < value (line.eval y, y) (lift seed.left)}
    have hOpen : IsOpen good := by
      apply (Finset.finite_toSet other).isOpen_biInter
      intro i hi
      have hc (w : Fin n) : Continuous (fun y => value (line.eval y, y) (lift w)) := by
        unfold value AffineLine.eval
        fun_prop
      exact isOpen_lt (hc i) (hc seed.left)
    have hIn : seed.ordinate ∈ good := by
      simp only [good, Set.mem_iInter, Set.mem_ofPred_eq]
      intro i hi
      have hRight := Finset.mem_erase.mp hi
      have hLeft := Finset.mem_erase.mp hRight.2
      have hSite : i ∈ sites := List.mem_toFinset.mp (hSet.symm ▸ hLeft.2)
      obtain ⟨hLe, hEq⟩ := hSeed.2.2 seed.ordinate le_rfl i hSite
      exact hLe.lt_of_ne (fun he => (hEq.mp he).elim hLeft.1 hRight.1)
    obtain ⟨δ, hδ, hBall⟩ := Metric.isOpen_iff.mp hOpen seed.ordinate hIn
    refine ⟨δ, hδ, fun y hy i hi => ?_⟩
    rcases eq_or_ne i seed.left with rfl | hLeft
    · exact le_rfl
    rcases eq_or_ne i seed.right with rfl | hRight
    · exact (bridgeLine_tie _ _ (hX (hSep _ hSeed.1 _ hSeed.2.1)).ne y).ge
    have hNear : y ∈ Metric.ball seed.ordinate δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1)]
      linarith only [hy.2]
    have hGood := hBall hNear
    simp only [good, Set.mem_iInter, Set.mem_ofPred_eq] at hGood
    exact (hGood i (Finset.mem_erase.mpr ⟨hRight, Finset.mem_erase.mpr ⟨hLeft, hi⟩⟩)).le

end ConvexLean.AreaEnvelope
