import ConvexLean.AreaPlanarSupport

/-! A single prepared intercept lookup determines the winning affine line
on a closed interval between consecutive envelope marks. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open RaySearch (Terrain intercept)
open RayOracle (rank WinnerSpec)
open Cost (Counted)
open scoped Classical

private theorem rank_eq_on_open_interval (marks : Finset ℝ) {lo hi x y : ℝ}
    (hGap : ∀ t ∈ marks, t ≤ lo ∨ hi ≤ t)
    (hx : x ∈ Set.Ioo lo hi) (hy : y ∈ Set.Ioo lo hi) : rank marks x = rank marks y := by
  unfold rank
  congr 1
  ext t
  simp only [Finset.mem_filter]
  constructor <;> rintro ⟨ht, h⟩ <;> refine ⟨ht, ?_⟩
  · rcases hGap t ht with hl | hh
    · exact hl.trans hy.1.le
    · exact (hx.2.not_ge (hh.trans h)).elim
  · rcases hGap t ht with hl | hh
    · exact hl.trans hx.1.le
    · exact (hy.2.not_ge (hh.trans h)).elim

def envelopeSlabWinner {V : Type*} [LinearOrder V] {T : Terrain V} {sites : Finset V}
    (plan : RayRank.Prepared T sites) (lo hi : ℝ) : Counted (Option V) :=
  let middle := (lo + hi) / 2
  let search := RayRank.probe plan.rootMarks middle
  ⟨plan.table.lookup search.out, 8 * search.steps + 16⟩

theorem envelopeSlabWinner_steps {V : Type*} [LinearOrder V] {T : Terrain V} {sites : Finset V}
    (plan : RayRank.Prepared T sites) (lo hi : ℝ) :
    (envelopeSlabWinner plan lo hi).steps ≤ 8 * plan.rootMarks.size.log2 + 24 := by
  have h := RayRank.probe_steps_le plan.rootMarks ((lo + hi) / 2)
  change 8 * (RayRank.probe plan.rootMarks ((lo + hi) / 2)).steps + 16 ≤ _
  omega

theorem envelopeSlabWinner_correct {V : Type*} [LinearOrder V] {T : Terrain V} {sites : Finset V}
    (plan : RayRank.Prepared T sites) {lo hi : ℝ} (hRange : lo < hi)
    (hGap : ∀ t ∈ plan.table.marks, t ≤ lo ∨ hi ≤ t) :
    ∀ x ∈ Set.Icc lo hi, WinnerSpec T sites x (envelopeSlabWinner plan lo hi).out := by
  let middle := (lo + hi) / 2
  let chosen := (envelopeSlabWinner plan lo hi).out
  have hMid : middle ∈ Set.Ioo lo hi := ⟨by dsimp [middle]; linarith, by dsimp [middle]; linarith⟩
  have hOpen (x : ℝ) (hx : x ∈ Set.Ioo lo hi) : WinnerSpec T sites x chosen := by
    change WinnerSpec T sites x (plan.table.lookup (RayRank.probe plan.rootMarks middle).out)
    rw [plan.rootMarks_eq, RayRank.probe_out, rank_eq_on_open_interval plan.table.marks hGap hMid hx]
    have h := RayOracle.Table.lookup_spec T plan.table plan.valid x
    rwa [plan.vertices_eq] at h
  intro x hx
  change WinnerSpec T sites x chosen
  cases hChosen : chosen with
  | none =>
    have h := hOpen middle hMid
    rwa [hChosen] at h
  | some v =>
    have hVertex : v ∈ sites := by
      have h := hOpen middle hMid
      rw [hChosen] at h
      exact h.1
    refine ⟨hVertex, fun u hu => ?_⟩
    let allowed := {s : ℝ | intercept s (T.pt u) ≤ intercept s (T.pt v)}
    have hClosed : IsClosed allowed := by
      dsimp only [allowed]
      unfold intercept
      exact isClosed_le (by fun_prop) (by fun_prop)
    have hSubset : Set.Ioo lo hi ⊆ allowed := by
      intro s hs
      have h := hOpen s hs
      rw [hChosen] at h
      exact h.2 u hu
    have hx' : x ∈ closure (Set.Ioo lo hi) := by
      rwa [closure_Ioo hRange.ne]
    exact closure_minimal hSubset hClosed hx'

end ConvexLean.AreaEnvelope
