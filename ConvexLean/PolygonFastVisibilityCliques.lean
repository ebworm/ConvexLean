import ConvexLean.PolygonFastSubdivision
import ConvexLean.PolygonReportedEvaluationCost

/-! Build and evaluate the clique DAG from the counted sweep and visibility report. -/
namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)
open FanPrepare PathRepresentation
open scoped BigOperators

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} [NeZero n]

private def preparedCliqueReport (model : LoopRegion P R) (hn : 3 ≤ n) (hGP : Projection.GeneralPosition P) :
    PreparedAutomaticReport P R :=
  preparedAutomaticReport sweptSubdivisionSetup (model.withLabelCycle (by omega)) hn hGP

private def preparedFan (model : LoopRegion P R) (hn : 3 ≤ n) (hGP : Projection.GeneralPosition P)
    (report : PreparedAutomaticReport P R) :
    FanModel report.coordinates (shear (shearCoefficient P) '' R) :=
  let localModel : LoopRegion report.coordinates (shear (shearCoefficient P) '' R) :=
    report.exactCoordinates.symm ▸ (model.withLabelCycle (by omega)).sheared
  localModel.boundary.fanModel
    (report.exactCoordinates.symm ▸ (generalPosition_sheared_iff P).mpr hGP)
    (report.exactCoordinates.symm ▸ sheared_x_injective P) localModel.compact localModel.exterior localModel.left

private theorem prepared_report_rate (model : LoopRegion P R) (hn : 3 ≤ n)
    (hGP : Projection.GeneralPosition P) :
    let run := preparedCliqueReport model hn hGP
    let m := (originalVisiblePairs P R).card
    run.reported.out.edges.length = m ∧ n ≤ run.reported.out.edges.length ∧
      run.reported.steps ≤ 21804*(m*(n.log2+2))+96 := by
  let run := preparedCliqueReport model hn hGP
  let m := (originalVisiblePairs P R).card
  obtain ⟨hLength,hSize,hRun⟩ := preparedAutomaticReport_verified sweptSubdivisionSetup _
    sweptSubdivisionSetup_bounded (model.withLabelCycle (by omega)) hn hGP
  refine ⟨hLength,hLength.symm ▸ hSize,?_⟩
  have hScale : sweptSubdivisionBudget n ≤ 2404*(m*(n.log2+2)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hSize)
  change run.reported.steps ≤ _
  calc
    _ ≤ sweptSubdivisionBudget n+19400*(m*(n.log2+2))+96 := hRun
    _ ≤ 2404*(m*(n.log2+2))+19400*(m*(n.log2+2))+96 := by omega
    _ = _ := by ring

omit [NeZero n] in
private theorem prepared_visible_iff {Q : Input n} (hQ : Q = sheared P) (s : Finset (Fin n)) :
    VisibleClique (shear (shearCoefficient P) '' R) Q s ↔ VisibleClique R P s :=
  hQ.symm ▸ visibleClique_sheared_iff s

structure BoundaryVisibilityDAG (P : Input n) (R : Set Point) where
  coordinates : Input n
  exactCoordinates : coordinates = sheared P
  fan : FanModel coordinates (shear (shearCoefficient P) '' R)
  dag : ReportedDAG fan

def BoundaryVisibilityDAG.size (result : BoundaryVisibilityDAG P R) : ℕ := by
  classical
  let D := result.dag
  let V := AnchorUnion.Vertex (fun i => Fin (vertexCount result.fan D.parts i))
  exact Fintype.card V + (Finset.univ.filter (fun e : V × V => D.graph.arc e.1 e.2)).card

def buildFastVisibilityCliqueDAG (model : LoopRegion P R) (hn : 3 ≤ n)
    (hGP : Projection.GeneralPosition P) : Counted (BoundaryVisibilityDAG P R) :=
  let report := preparedCliqueReport model hn hGP
  let fan := preparedFan model hn hGP report
  let graph := assembleReported fan report.reported.out report.complete
  ⟨⟨report.coordinates,report.exactCoordinates,fan,graph.out⟩,report.reported.steps+graph.steps+2⟩

theorem buildFastVisibilityCliqueDAG_verified (model : LoopRegion P R) (hn : 3 ≤ n)
    (hGP : Projection.GeneralPosition P) :
    let result := buildFastVisibilityCliqueDAG model hn hGP
    let m := (originalVisiblePairs P R).card
    result.out.dag.graph.Represents (CanonicalVisibilityWord result.out.coordinates (shear (shearCoefficient P) '' R)) ∧
    result.out.dag.graph.Unambiguous ∧
    (∀ s, VisibleClique R P s ↔ ∃! word, result.out.dag.graph.Spells word ∧ word.toFinset = s) ∧
    result.out.size ≤ 454000000*(m*(n.log2+2)) ∧
    result.steps ≤ 43000021804*(m*(n.log2+2))+98 := by
  let report := preparedCliqueReport model hn hGP
  let fan := preparedFan model hn hGP report
  let graph := assembleReported fan report.reported.out report.complete
  obtain ⟨hLength,hSize,hReport⟩ := prepared_report_rate model hn hGP
  have hPositive := lt_of_lt_of_le (by omega : 0 < n) hSize
  have hLang := assembleReported_correct fan report.reported.out report.complete
  refine ⟨hLang,assembleReported_unambiguous fan report.reported.out report.complete,?_,?_,?_⟩
  · intro s
    rw [← prepared_visible_iff report.exactCoordinates s]
    constructor
    · intro hs
      obtain ⟨word,hWord,hs⟩ := fan.word_of_visible s hs
      refine ⟨word,⟨(hLang word).mpr hWord,hs⟩,?_⟩
      intro other hOther
      exact CanonicalVisibilityWord.eq_of_toFinset fan.generalPosition ((hLang other).mp hOther.1) hWord
        (hOther.2.trans hs.symm)
    · rintro ⟨word,⟨hWord,rfl⟩,_⟩
      exact fan.visible_of_word ((hLang word).mp hWord)
  · have h := assembleReported_size fan report.reported.out report.complete hSize hPositive
    rw [hLength] at h
    exact h
  · have h := assembleReported_steps fan report.reported.out report.complete hSize hPositive
    rw [hLength] at h
    change report.reported.steps+graph.steps+2 ≤ _
    change report.reported.steps ≤ _ at hReport
    change graph.steps ≤ _ at h
    omega

def countFastVisibilityCliques (model : LoopRegion P R) (hn : 3 ≤ n)
    (hGP : Projection.GeneralPosition P) : Counted ℕ :=
  let report := preparedCliqueReport model hn hGP
  let fan := preparedFan model hn hGP report
  let count := countReported fan report.reported.out report.complete
  ⟨count.out,report.reported.steps+count.steps+2⟩

theorem countFastVisibilityCliques_verified (model : LoopRegion P R) (hn : 3 ≤ n)
    (hGP : Projection.GeneralPosition P) :
    let result := countFastVisibilityCliques model hn hGP
    let m := (originalVisiblePairs P R).card
    (∃ cliques : Finset (Finset (Fin n)), (∀ s, s ∈ cliques ↔ VisibleClique R P s) ∧
      result.out = cliques.card) ∧ result.steps ≤ 48600021804*(m*(n.log2+2))+98 := by
  let report := preparedCliqueReport model hn hGP
  let fan := preparedFan model hn hGP report
  let count := countReported fan report.reported.out report.complete
  obtain ⟨cliques,hMem,hCount⟩ := countReported_cliques fan report.reported.out report.complete
  refine ⟨⟨cliques,fun s => (hMem s).trans (prepared_visible_iff report.exactCoordinates s),hCount⟩,?_⟩
  obtain ⟨hLen,hCycle,hReport⟩ := prepared_report_rate model hn hGP
  have hPositive := lt_of_lt_of_le (by omega : 0 < n) hCycle
  have h := countReported_steps fan report.reported.out report.complete hCycle hPositive
  rw [hLen] at h
  change report.reported.steps+count.steps+2 ≤ _
  change report.reported.steps ≤ _ at hReport
  change count.steps ≤ _ at h
  omega

def optimizeFastVisibilityClique (model : LoopRegion P R) (hn : 3 ≤ n)
    (hGP : Projection.GeneralPosition P) (w : Fin n → ℝ) : Counted (Option (List (Fin n) × ℝ)) :=
  let report := preparedCliqueReport model hn hGP
  let fan := preparedFan model hn hGP report
  let best := optimizeReported fan report.reported.out report.complete w
  ⟨best.out,report.reported.steps+best.steps+2⟩

omit [NeZero n] in
private theorem singleton_visible (model : LoopRegion P R) (v : Fin n) :
    VisibleClique R P ({v} : Finset (Fin n)) := by
  intro a ha b hb
  have ha' := Finset.mem_singleton.mp ha
  have hb' := Finset.mem_singleton.mp hb
  subst a
  subst b
  rw [Sees,segment_same]
  exact Set.singleton_subset_iff.mpr (model.sides.closed.closure_eq ▸ frontier_subset_closure (model.sides.vertices v))

theorem optimizeFastVisibilityClique_verified (model : LoopRegion P R) (hn : 3 ≤ n)
    (hGP : Projection.GeneralPosition P) (w : Fin n → ℝ) :
    let result := optimizeFastVisibilityClique model hn hGP w
    let m := (originalVisiblePairs P R).card
    (∃ word score, result.out = some (word,score) ∧ word.Nodup ∧ word ≠ [] ∧ VisibleClique R P word.toFinset ∧
      score = (∑ v ∈ word.toFinset, w v) ∧
      ∀ s, s.Nonempty → VisibleClique R P s → (∑ v ∈ s, w v) ≤ score) ∧
    result.steps ≤ 48600021804*(m*(n.log2+2))+98 := by
  let report := preparedCliqueReport model hn hGP
  let fan := preparedFan model hn hGP report
  let best := optimizeReported fan report.reported.out report.complete w
  let target := shear (shearCoefficient P) '' R
  have hBest : match best.out with
    | none => ∀ s, VisibleClique target report.coordinates s → s = ∅
    | some (word,score) => word.Nodup ∧ word ≠ [] ∧ VisibleClique target report.coordinates word.toFinset ∧
        score = (∑ v ∈ word.toFinset, w v) ∧
        ∀ s, s.Nonempty → VisibleClique target report.coordinates s → (∑ v ∈ s, w v) ≤ score :=
    optimizeReported_correct fan report.reported.out report.complete w
  refine ⟨?_,?_⟩
  · cases hOut : best.out with
    | none =>
      rw [hOut] at hBest
      let root : Fin n := ⟨0,by omega⟩
      have h := hBest {root} ((prepared_visible_iff report.exactCoordinates {root}).mpr (singleton_visible model root))
      exact ((Finset.singleton_nonempty root).ne_empty h).elim
    | some answer =>
      obtain ⟨word,score⟩ := answer
      rw [hOut] at hBest
      exact ⟨word,score,hOut,hBest.1,hBest.2.1,(prepared_visible_iff report.exactCoordinates _).mp hBest.2.2.1,
        hBest.2.2.2.1,fun s hs h => hBest.2.2.2.2 s hs ((prepared_visible_iff report.exactCoordinates s).mpr h)⟩
  · obtain ⟨hLen,hCycle,hReport⟩ := prepared_report_rate model hn hGP
    have hPositive := lt_of_lt_of_le (by omega : 0 < n) hCycle
    have h := optimizeReported_steps fan report.reported.out report.complete w hCycle hPositive
    rw [hLen] at h
    change report.reported.steps+best.steps+2 ≤ _
    change report.reported.steps ≤ _ at hReport
    change best.steps ≤ _ at h
    omega

def maximumFastVisibilityClique (model : LoopRegion P R) (hn : 3 ≤ n)
    (hGP : Projection.GeneralPosition P) : Counted (Option (List (Fin n))) :=
  let weighted := optimizeFastVisibilityClique model hn hGP fun _ => 1
  ⟨weighted.out.map Prod.fst,weighted.steps+2⟩

theorem maximumFastVisibilityClique_verified (model : LoopRegion P R) (hn : 3 ≤ n)
    (hGP : Projection.GeneralPosition P) :
    let result := maximumFastVisibilityClique model hn hGP
    let m := (originalVisiblePairs P R).card
    (∃ word, result.out = some word ∧ word.Nodup ∧ word ≠ [] ∧ VisibleClique R P word.toFinset ∧
      ∀ s, VisibleClique R P s → s.card ≤ word.length) ∧
    result.steps ≤ 48600021804*(m*(n.log2+2))+100 := by
  obtain ⟨⟨word,score,hOut,hSimple,hNonempty,hClique,hScore,hDominates⟩,hSteps⟩ :=
    optimizeFastVisibilityClique_verified model hn hGP (fun _ => 1)
  refine ⟨⟨word,?_,hSimple,hNonempty,hClique,?_⟩,Nat.add_le_add_right hSteps 2⟩
  · simp only [maximumFastVisibilityClique,hOut,Option.map_some]
  · intro s hs
    by_cases hEmpty : s = ∅
    · simp [hEmpty]
    · have hSum := hDominates s (Finset.ne_empty_iff_nonempty.mp hEmpty) hs
      have hCast : (s.card : ℝ) ≤ (word.toFinset.card : ℝ) := by
        simpa [hScore] using hSum
      rw [List.toFinset_card_of_nodup hSimple] at hCast
      exact_mod_cast hCast

end
end ConvexLean.PolygonVisibility.ParentJournal
