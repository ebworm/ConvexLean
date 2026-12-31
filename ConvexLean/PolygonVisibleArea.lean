import ConvexLean.PolygonReportedEvaluate
import ConvexLean.AreaExhaustive

/-! Area maximization restricted to vertices of a simple polygon. -/
namespace ConvexLean.PolygonVisibility.FanPrepare

open Cost (Counted)
open EmptyDagSolve (WeightedCandidate MatchesScores)
open PolygonArea (boundaryScore)
open AreaExhaustive (Feasible permits)

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

def containedFeasible (P : Input n) (R : Set Point) (size : Option ℕ) (vs : List (Fin n)) : Prop :=
  Feasible P size vs ∧ convexHull ℝ (pts P vs.toFinset) ⊆ R

def ContainedBest (P : Input n) (R : Set Point) (size : Option ℕ) : Option (WeightedCandidate n) → Prop
  | none => ¬ ∃ vs, containedFeasible P R size vs
  | some (word, score) => containedFeasible P R size word ∧ score = boundaryScore P word ∧
      ∀ other, containedFeasible P R size other → boundaryScore P other ≤ score

private theorem feasible_from_word (F : FanModel P R) (hCompact : IsCompact R) {vs : List (Fin n)}
    (hv : CanonicalVisibilityWord P R vs) (hLen : 3 ≤ vs.length) {size : Option ℕ} (hSize : permits size vs.length) :
    containedFeasible P R size vs := by
  have hC := F.visible_of_word hv
  have ⟨hEmpty, hInside⟩ := (compact_clique_iff_empty_convex_contained F.generalPosition F.boundary.vertices hCompact
    F.exterior).mp hC
  have hNo := CanonicalVisibilityWord.nodup hv
  have hOrd : CCW P vs := by
    rcases hv with rfl | ⟨p, qs, rfl, _, hPair⟩
    · simp at hLen
    · exact Projection.clique_ccw (Projection.clique_of_empty_hull F.generalPosition (hPair.imp And.left) hEmpty.2)
  exact ⟨⟨hNo, hOrd, hLen, hSize, hEmpty⟩, hInside⟩

private theorem word_from_feasible (F : FanModel P R) (hCompact : IsCompact R) {vs : List (Fin n)} {size : Option ℕ}
    (hv : containedFeasible P R size vs) : ∃ canonical, CanonicalVisibilityWord P R canonical ∧
      3 ≤ canonical.length ∧ permits size canonical.length ∧ boundaryScore P canonical = boundaryScore P vs := by
  have hC := (compact_clique_iff_empty_convex_contained F.generalPosition F.boundary.vertices hCompact
    F.exterior).mpr ⟨hv.1.empty, hv.2⟩
  obtain ⟨p, tail, hTerrain, _, hSame, hSameSet, hScore⟩ := PolygonArea.boundary_is_anchored_word_set
    P F.horizontal F.generalPosition vs hv.1.distinct hv.1.ordered hv.1.polygon hv.1.empty
  refine ⟨p :: Projection.indices tail, ?_, hSame.symm ▸ hv.1.polygon, hSame.symm ▸ hv.1.requested, (hScore P).symm⟩
  have hCanonical : CanonicalVisibilityWord P R (p :: Projection.indices tail) := by
    have hMem (u : Projection.RightVertex P p) (hu : u ∈ tail) : u.val ∈ vs.toFinset := by
      rw [← hSameSet, List.mem_toFinset]
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨u, hu, rfl⟩)
    have hp : p ∈ vs.toFinset := by rw [← hSameSet]; simp
    refine Or.inr ⟨p, tail, rfl, fun u hu => hC p hp _ (hMem u hu), ?_⟩
    apply List.Pairwise.imp_of_mem _ (Projection.clique_angular hTerrain)
    intro u v hu hv hLt
    exact ⟨hLt, hC _ (hMem u hu) _ (hMem v hv)⟩
  exact hCanonical

theorem containedBest_of_areaWords (F : FanModel P R) (hCompact : IsCompact R) (size : Option ℕ)
    (output : Option (WeightedCandidate n))
    (hBest : MatchesScores output (fun a => CanonicalVisibilityWord P R a.1 ∧ 3 ≤ a.1.length ∧
      permits size a.1.length ∧ a.2 = boundaryScore P a.1)) : ContainedBest P R size output := by
  cases output with
  | none =>
    rintro ⟨word, hw⟩
    obtain ⟨vs, hWord, hLen, hSize, _⟩ := word_from_feasible F hCompact hw
    exact hBest ⟨(vs, boundaryScore P vs), hWord, hLen, hSize, rfl⟩
  | some winner =>
    obtain ⟨word, score⟩ := winner
    obtain ⟨⟨hWord, hLen, hSize, hScore⟩, hMax⟩ := hBest
    refine ⟨feasible_from_word F hCompact hWord hLen hSize, hScore, fun other hOther => ?_⟩
    obtain ⟨vs, hV, hN, hK, he⟩ := word_from_feasible F hCompact hOther
    exact he ▸ hMax (vs, boundaryScore P vs) ⟨hV, hN, hK, rfl⟩

private def enumeratePart {F : FanModel P R} {p : Fin n} {j : Bool} (B : PartGraphResult F p j) :
    Counted (List (List (Fin n))) :=
  let paths := AreaExhaustive.enumerate B.index B.unfiltered.sink B.size B.unfiltered.source
  ⟨paths.out.map B.unfiltered.read, paths.steps + (paths.out.map fun xs => 24 * xs.length + 4).sum + 2⟩

private theorem enumeratePart_out {F : FanModel P R} {p : Fin n} {j : Bool} (B : PartGraphResult F p j) :
    (enumeratePart B).out = B.words := by
  have h := AreaExhaustive.enumerate_out B.index B.unfiltered.sink B.unfiltered.source (fuel := B.size) (Nat.sub_le ..)
  simp [enumeratePart, PartGraphResult.words, h]

def ReportedDAG.areaWords {F : FanModel P R} (D : ReportedDAG F) : Counted (List (List (Fin n))) :=
  let parts := (List.finRange (n * 2)).map fun i =>
    let A := enumeratePart (D.part i)
    let kept := A.out.filter fun tail => decide (2 ≤ tail.length)
    (⟨kept.map (List.cons (fanAddress n i).1), A.steps + (A.out.map fun xs => 4 * xs.length + 12).sum + 4⟩ :
      Counted (List (List (Fin n))))
  ⟨parts.flatMap Counted.out, (parts.map fun A => A.steps + 8 * A.out.length + 4).sum + 4⟩

theorem ReportedDAG.mem_areaWords {F : FanModel P R} (D : ReportedDAG F) (w : List (Fin n)) :
    w ∈ D.areaWords.out ↔ CanonicalVisibilityWord P R w ∧ 3 ≤ w.length := by
  simp only [ReportedDAG.areaWords, List.flatMap_map, Function.comp_def, List.mem_flatMap,
    List.mem_finRange, true_and, List.mem_map, List.mem_filter, enumeratePart_out, PartGraphResult.mem_words,
    decide_eq_true_eq]
  constructor
  · rintro ⟨i, tail, ⟨hTail, hSize⟩, rfl⟩
    exact ⟨F.fanWord_cons _ _ tail hTail, Nat.succ_le_succ hSize⟩
  · rintro ⟨rfl | ⟨p, qs, rfl, hSee, hPair⟩, hLen⟩
    · simp at hLen
    obtain ⟨j, hFan, _⟩ := F.routed p qs hSee hPair
    let i := (fanAddress n).symm (p, j)
    have hi : fanAddress n i = (p, j) := Equiv.apply_symm_apply _ _
    have hSize : 2 ≤ (Projection.indices qs).length := Nat.le_of_succ_le_succ hLen
    refine ⟨i, Projection.indices qs, ?_⟩
    simpa only [ReportedDAG.part, hi] using And.intro (And.intro hFan hSize)
      (rfl : (p :: Projection.indices qs) = p :: Projection.indices qs)

def maximizeContainedArea (F : FanModel P R) (rep : Reports P R) (hComplete : rep.Complete)
    (size : Option ℕ) : Counted (Option (WeightedCandidate n)) :=
  let prepared := assembleReported F rep hComplete
  let words := prepared.out.areaWords
  let best := AreaExhaustive.scanWords P size words.out
  ⟨best.out, prepared.steps + words.steps + best.steps + 4⟩

theorem maximizeContainedArea_correct (F : FanModel P R) (hCompact : IsCompact R) (rep : Reports P R)
    (hComplete : rep.Complete) (size : Option ℕ) : ContainedBest P R size (maximizeContainedArea F rep hComplete size).out := by
  let D := (assembleReported F rep hComplete).out
  have h := AreaExhaustive.scanWords_correct P size D.areaWords.out
  apply containedBest_of_areaWords F hCompact size
  change MatchesScores (AreaExhaustive.scanWords P size D.areaWords.out).out _
  suffices (fun a : WeightedCandidate n => ∃ word ∈ D.areaWords.out, permits size word.length ∧ a = (word, boundaryScore P word)) =
      fun a => CanonicalVisibilityWord P R a.1 ∧ 3 ≤ a.1.length ∧ permits size a.1.length ∧ a.2 = boundaryScore P a.1 by
    rwa [← this]
  funext a
  apply propext
  obtain ⟨word, score⟩ := a
  simp [D.mem_areaWords, and_assoc]

end
end ConvexLean.PolygonVisibility.FanPrepare
