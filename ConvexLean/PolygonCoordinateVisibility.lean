import ConvexLean.PolygonBoundaryOrientationRun
import ConvexLean.PolygonFastVisibilityCliques
import ConvexLean.OrdinaryUnion

/-! The visibility clique algorithms on a simple list of boundary coordinates.
The orientation pass costs O(n log n). Vertex labels and weights are interpreted
in the original enumeration even when the algorithm reverses the boundary. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)
open PathRepresentation
open scoped BigOperators

noncomputable section

variable {n : ℕ}

private theorem boundary_clique_relabel (P : Input n) (R : Set Point) (labels : Equiv.Perm (Fin n))
    (s : Finset (Fin n)) :
    VisibleClique R (boundaryInput P labels) s ↔ VisibleClique R P (labels.finsetCongr s) := by
  constructor
  · intro h a ha b hb
    have ha' := Finset.mem_map_equiv.mp ha
    have hb' := Finset.mem_map_equiv.mp hb
    simpa only [boundaryInput_pt,Equiv.apply_symm_apply] using h (labels.symm a) ha' (labels.symm b) hb'
  · intro h a ha b hb
    exact h (labels a) (Finset.mem_map.mpr ⟨a,ha,rfl⟩) (labels b) (Finset.mem_map.mpr ⟨b,hb,rfl⟩)

private theorem word_finset_relabel (labels : Equiv.Perm (Fin n)) (word : List (Fin n)) :
    (word.map labels).toFinset = labels.finsetCongr word.toFinset := by
  rw [List.toFinset_map,Equiv.finsetCongr_apply]
  exact (Finset.map_eq_image labels.toEmbedding word.toFinset).symm

private theorem pair_count_relabel (P : Input n) (R : Set Point) (labels : Equiv.Perm (Fin n))
    (hLabels : labels = Equiv.refl (Fin n) ∨ labels = Fin.revPerm) :
    (originalVisiblePairs (boundaryInput P labels) R).card = (originalVisiblePairs P R).card := by
  classical
  rcases hLabels with rfl | rfl
  · have hPts : boundaryInput P (Equiv.refl (Fin n)) = P := by cases P; rfl
    rw [hPts]
  · let swapRev (e : Fin n × Fin n) : Fin n × Fin n := (e.2.rev,e.1.rev)
    have hTwice (e : Fin n × Fin n) : swapRev (swapRev e) = e := Prod.ext (Fin.rev_rev _) (Fin.rev_rev _)
    have hSees (a b : Point) : Sees R a b ↔ Sees R b a := by rw [Sees,Sees,segment_symm]
    have hMem (e : Fin n × Fin n) :
        swapRev e ∈ originalVisiblePairs P R ↔ e ∈ originalVisiblePairs (boundaryInput P Fin.revPerm) R := by
      constructor
      · intro h
        obtain ⟨hLt,hEdge⟩ : e.2.rev < e.1.rev ∧ Sees R (P.pt e.2.rev) (P.pt e.1.rev) := by
          simpa [originalVisiblePairs,swapRev] using h
        have hLabel : e.1 < e.2 := Fin.rev_lt_rev.mp hLt
        have hVisible : Sees R (P.pt e.1.rev) (P.pt e.2.rev) := (hSees _ _).mp hEdge
        simpa [originalVisiblePairs] using And.intro hLabel hVisible
      · intro h
        obtain ⟨hLt,hEdge⟩ : e.1 < e.2 ∧ Sees R (P.pt e.1.rev) (P.pt e.2.rev) := by
          simpa [originalVisiblePairs] using h
        have hLabel : e.2.rev < e.1.rev := Fin.rev_lt_rev.mpr hLt
        have hVisible : Sees R (P.pt e.2.rev) (P.pt e.1.rev) := (hSees _ _).mp hEdge
        simpa [originalVisiblePairs,swapRev] using And.intro hLabel hVisible
    exact Finset.card_bij' (fun e _ => swapRev e) (fun e _ => swapRev e)
      (fun e he => (hMem e).mpr he)
      (fun e he => (hMem (swapRev e)).mp ((hTwice e).symm ▸ he))
      (fun e _ => hTwice e) (fun e _ => hTwice e)

variable [NeZero n]

structure CoordinateVisibilitySetup (P : Input n) (hn : 3 ≤ n) where
  labels : Equiv.Perm (Fin n)
  boundary : LoopRegion (boundaryInput P labels) (coordinatePolygonRegion P hn)
  generalPosition : Projection.GeneralPosition (boundaryInput P labels)

private def coordinateVisibilitySetup (P : Input n) (hn : 3 ≤ n) (hGP : Projection.GeneralPosition P)
    (hSimple : SimpleCoordinateBoundary P) : Counted (CoordinateVisibilitySetup P hn) :=
  let run := coordinateBoundaryOrder P hn
  let boundary := Classical.choice (coordinateBoundaryOrder_verified hn hGP hSimple).1
  ⟨⟨run.out,boundary,boundaryInput_generalPosition hGP run.out⟩,run.steps⟩

private theorem coordinateVisibilitySetup_verified (P : Input n) (hn : 3 ≤ n)
    (hGP : Projection.GeneralPosition P) (hSimple : SimpleCoordinateBoundary P) :
    let prep := coordinateVisibilitySetup P hn hGP hSimple
    let R := coordinatePolygonRegion P hn
    let m := (originalVisiblePairs P R).card
    (originalVisiblePairs (boundaryInput P prep.out.labels) R).card = m ∧ n ≤ m ∧
      prep.steps ≤ 400*(m*(n.log2+2))+36 := by
  let prep := coordinateVisibilitySetup P hn hGP hSimple
  let R := coordinatePolygonRegion P hn
  let m := (originalVisiblePairs P R).card
  have hLabels : prep.out.labels = Equiv.refl (Fin n) ∨ prep.out.labels = Fin.revPerm := by
    simp only [prep,coordinateVisibilitySetup,coordinateBoundaryOrder]
    split <;> simp
  have hPairs := pair_count_relabel P R prep.out.labels hLabels
  have hN := (preparedAutomaticReport_verified sweptSubdivisionSetup (sweptSubdivisionBudget n)
    sweptSubdivisionSetup_bounded prep.out.boundary hn prep.out.generalPosition).2.1
  rw [hPairs] at hN
  have hTime : prep.steps ≤ 150*(n.log2+2)*(n+1)+24*n+36 :=
    (coordinateBoundaryOrder_verified hn hGP hSimple).2
  have hShear : 150*(n.log2+2)*(n+1) ≤ 300*(m*(n.log2+2)) := calc
    _ = 150*((n+1)*(n.log2+2)) := by ring
    _ ≤ 150*((2*m)*(n.log2+2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = 300*(m*(n.log2+2)) := by ring
  have hScan : n ≤ m*(n.log2+2) := hN.trans
    (Nat.le_mul_of_pos_right m (by omega))
  refine ⟨hPairs,hN,?_⟩
  change prep.steps ≤ 400*(m*(n.log2+2))+36
  omega

structure CoordinateVisibilityDAG (P : Input n) (R : Set Point) where
  labels : Equiv.Perm (Fin n)
  normalized : BoundaryVisibilityDAG (boundaryInput P labels) R

def CoordinateVisibilityDAG.graph {P : Input n} {R : Set Point} (result : CoordinateVisibilityDAG P R) :=
  OrdinaryDAG.relabel result.normalized.dag.graph result.labels

def buildCoordinateVisibilityCliqueDAG (P : Input n) (hn : 3 ≤ n) (hGP : Projection.GeneralPosition P)
    (hSimple : SimpleCoordinateBoundary P) : Counted (CoordinateVisibilityDAG P (coordinatePolygonRegion P hn)) :=
  let prep := coordinateVisibilitySetup P hn hGP hSimple
  let result := buildFastVisibilityCliqueDAG prep.out.boundary hn prep.out.generalPosition
  ⟨⟨prep.out.labels,result.out⟩,prep.steps+result.steps+4⟩

theorem buildCoordinateVisibilityCliqueDAG_verified (P : Input n) (hn : 3 ≤ n)
    (hGP : Projection.GeneralPosition P) (hSimple : SimpleCoordinateBoundary P) :
    let R := coordinatePolygonRegion P hn
    let result := buildCoordinateVisibilityCliqueDAG P hn hGP hSimple
    let m := (originalVisiblePairs P R).card
    result.out.graph.Unambiguous ∧
      (∀ s, VisibleClique R P s ↔ ∃! word, result.out.graph.Spells word ∧ word.toFinset = s) ∧
      result.out.normalized.size ≤ 454000000*(m*(n.log2+2)) ∧
      result.steps ≤ 50000000000*(m*(n.log2+2))+256 := by
  let R := coordinatePolygonRegion P hn
  let prep := coordinateVisibilitySetup P hn hGP hSimple
  let run := buildFastVisibilityCliqueDAG prep.out.boundary hn prep.out.generalPosition
  let E := prep.out.labels
  let sets := E.finsetCongr
  let D := run.out.dag.graph
  obtain ⟨hPairs,_,hPrep⟩ := coordinateVisibilitySetup_verified P hn hGP hSimple
  change prep.steps ≤ 400*((originalVisiblePairs P R).card*(n.log2+2))+36 at hPrep
  obtain ⟨hLanguage,hUnambiguous,hClique,hSize,hTime⟩ :=
    buildFastVisibilityCliqueDAG_verified prep.out.boundary hn prep.out.generalPosition
  change run.out.size ≤ 454000000*((originalVisiblePairs (boundaryInput P E) R).card*(n.log2+2)) at hSize
  change run.steps ≤ 43000021804*((originalVisiblePairs (boundaryInput P E) R).card*(n.log2+2))+98 at hTime
  change (originalVisiblePairs (boundaryInput P E) R).card = (originalVisiblePairs P R).card at hPairs
  rw [hPairs] at hSize hTime
  have hCost : (buildCoordinateVisibilityCliqueDAG P hn hGP hSimple).steps ≤
      50000000000*((originalVisiblePairs P R).card*(n.log2+2))+256 := by
    change prep.steps+run.steps+4 ≤ _
    omega
  refine ⟨OrdinaryDAG.relabel_unambiguous D E.injective hUnambiguous,?_,hSize,hCost⟩
  intro s
  change VisibleClique R P s ↔ ∃! word, (OrdinaryDAG.relabel D E).Spells word ∧ word.toFinset = s
  have hSets := boundary_clique_relabel P R E (sets.symm s)
  rw [show E.finsetCongr (sets.symm s) = s from sets.apply_symm_apply s] at hSets
  constructor
  · intro hs
    obtain ⟨w,⟨hSpell,hSet⟩,hUnique⟩ := (hClique (sets.symm s)).mp (hSets.mpr hs)
    refine ⟨w.map E,⟨(OrdinaryDAG.relabel_spells D E _).mpr ⟨w,rfl,hSpell⟩,?_⟩,?_⟩
    · rw [word_finset_relabel,hSet,sets.apply_symm_apply]
    · rintro v ⟨hv,hvSet⟩
      obtain ⟨word,rfl,hWord⟩ := (OrdinaryDAG.relabel_spells D E v).mp hv
      have hImage : sets word.toFinset = s := (word_finset_relabel E word).symm.trans hvSet
      have hPreimage : word.toFinset = sets.symm s := sets.injective (hImage.trans (sets.apply_symm_apply s).symm)
      exact congrArg (List.map E) (hUnique word ⟨hWord,hPreimage⟩)
  · rintro ⟨w,⟨hw,hSet⟩,_⟩
    obtain ⟨word,rfl,hWord⟩ := (OrdinaryDAG.relabel_spells D E w).mp hw
    have hImage : sets word.toFinset = s := (word_finset_relabel E word).symm.trans hSet
    have hUnique : ∃! v, D.Spells v ∧ v.toFinset = word.toFinset :=
      ⟨word,⟨hWord,rfl⟩,fun other h =>
        CanonicalVisibilityWord.eq_of_toFinset run.out.fan.generalPosition
          ((hLanguage other).mp h.1) ((hLanguage word).mp hWord) h.2⟩
    exact hImage ▸ (boundary_clique_relabel P R E word.toFinset).mp
      ((hClique word.toFinset).mpr hUnique)

def countCoordinateVisibilityCliques (P : Input n) (hn : 3 ≤ n) (hGP : Projection.GeneralPosition P)
    (hSimple : SimpleCoordinateBoundary P) : Counted ℕ :=
  let prep := coordinateVisibilitySetup P hn hGP hSimple
  let count := countFastVisibilityCliques prep.out.boundary hn prep.out.generalPosition
  ⟨count.out,prep.steps+count.steps+4⟩

theorem countCoordinateVisibilityCliques_verified (P : Input n) (hn : 3 ≤ n)
    (hGP : Projection.GeneralPosition P) (hSimple : SimpleCoordinateBoundary P) :
    let R := coordinatePolygonRegion P hn
    let result := countCoordinateVisibilityCliques P hn hGP hSimple
    let m := (originalVisiblePairs P R).card
    (∃ cliques : Finset (Finset (Fin n)), (∀ s, s ∈ cliques ↔ VisibleClique R P s) ∧
      result.out = cliques.card) ∧ result.steps ≤ 50000000000*(m*(n.log2+2))+256 := by
  let R := coordinatePolygonRegion P hn
  let prep := coordinateVisibilitySetup P hn hGP hSimple
  let E := prep.out.labels
  let sets := E.finsetCongr
  let count := countFastVisibilityCliques prep.out.boundary hn prep.out.generalPosition
  obtain ⟨hPairs,_,hPrep⟩ := coordinateVisibilitySetup_verified P hn hGP hSimple
  change prep.steps ≤ 400*((originalVisiblePairs P R).card*(n.log2+2))+36 at hPrep
  obtain ⟨⟨cliques,hMember,hCard⟩,hTime⟩ :=
    countFastVisibilityCliques_verified prep.out.boundary hn prep.out.generalPosition
  change count.steps ≤ 48600021804*((originalVisiblePairs (boundaryInput P E) R).card*(n.log2+2))+98 at hTime
  change (originalVisiblePairs (boundaryInput P E) R).card = (originalVisiblePairs P R).card at hPairs
  rw [hPairs] at hTime
  refine ⟨⟨cliques.map sets.toEmbedding,fun s => ?_,?_⟩,?_⟩
  · rw [Finset.mem_map_equiv,hMember,boundary_clique_relabel,
      show E.finsetCongr (sets.symm s) = s from sets.apply_symm_apply s]
  · rw [Finset.card_map]
    exact hCard
  · change prep.steps+count.steps+4 ≤ 50000000000*((originalVisiblePairs P R).card*(n.log2+2))+256
    omega

def optimizeCoordinateVisibilityClique (P : Input n) (hn : 3 ≤ n) (hGP : Projection.GeneralPosition P)
    (hSimple : SimpleCoordinateBoundary P) (w : Fin n → ℝ) : Counted (Option (List (Fin n) × ℝ)) :=
  let prep := coordinateVisibilitySetup P hn hGP hSimple
  let E := prep.out.labels
  let result := optimizeFastVisibilityClique prep.out.boundary hn prep.out.generalPosition (w ∘ E)
  let out := result.out.map fun a => (a.1.map E,a.2)
  ⟨out,prep.steps+result.steps+(result.out.elim 0 (fun a => 8*a.1.length))+4⟩

omit [NeZero n] in
private theorem cliqueWeight_relabel (E : Equiv.Perm (Fin n)) (w : Fin n → ℝ) (s : Finset (Fin n)) :
    (∑ u ∈ E.finsetCongr s, w u) = ∑ v ∈ s, (w ∘ E) v := by
  rw [Equiv.finsetCongr_apply,Finset.sum_map]
  rfl

theorem optimizeCoordinateVisibilityClique_verified (P : Input n) (hn : 3 ≤ n)
    (hGP : Projection.GeneralPosition P) (hSimple : SimpleCoordinateBoundary P) (w : Fin n → ℝ) :
    let R := coordinatePolygonRegion P hn
    let result := optimizeCoordinateVisibilityClique P hn hGP hSimple w
    let m := (originalVisiblePairs P R).card
    (∃ word score, result.out = some (word,score) ∧ word.Nodup ∧ word ≠ [] ∧ VisibleClique R P word.toFinset ∧
      score = (∑ v ∈ word.toFinset, w v) ∧
      ∀ s, s.Nonempty → VisibleClique R P s → (∑ v ∈ s, w v) ≤ score) ∧
      result.steps ≤ 50000000000*(m*(n.log2+2))+256 := by
  let R := coordinatePolygonRegion P hn
  let prep := coordinateVisibilitySetup P hn hGP hSimple
  let E := prep.out.labels
  let sets := E.finsetCongr
  let run := optimizeFastVisibilityClique prep.out.boundary hn prep.out.generalPosition (w ∘ E)
  obtain ⟨hPairs,hN,hPrep⟩ := coordinateVisibilitySetup_verified P hn hGP hSimple
  change prep.steps ≤ 400*((originalVisiblePairs P R).card*(n.log2+2))+36 at hPrep
  obtain ⟨⟨word,score,hOut,hNo,hNe,hClique,hScore,hOpt⟩,hTime⟩ :=
    optimizeFastVisibilityClique_verified prep.out.boundary hn prep.out.generalPosition (w ∘ E)
  change run.steps ≤ 48600021804*((originalVisiblePairs (boundaryInput P E) R).card*(n.log2+2))+98 at hTime
  change (originalVisiblePairs (boundaryInput P E) R).card = (originalVisiblePairs P R).card at hPairs
  rw [hPairs] at hTime
  have hLength : word.length ≤ n := by
    have hCard := word.toFinset.card_le_univ
    rwa [List.toFinset_card_of_nodup hNo,Fintype.card_fin] at hCard
  have hBudget : n ≤ (originalVisiblePairs P R).card*(n.log2+2) :=
    hN.trans (Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨⟨word.map E,score,?_ ,hNo.map E.injective,?_ ,?_ ,?_ ,?_⟩,?_⟩
  · change run.out.map (fun a => (a.1.map E,a.2)) = _
    rw [hOut]
    rfl
  · simpa using hNe
  · rw [word_finset_relabel]
    exact (boundary_clique_relabel P R E word.toFinset).mp hClique
  · rw [word_finset_relabel,cliqueWeight_relabel]
    exact hScore
  · intro s hNonempty hVisible
    have hReindexed (hs : s.Nonempty) : (sets.symm s).Nonempty := hs.map
    have hConverted := boundary_clique_relabel P R E (sets.symm s)
    have he : E.finsetCongr (sets.symm s) = s := sets.apply_symm_apply s
    rw [he] at hConverted
    rw [← he,cliqueWeight_relabel]
    exact hOpt (sets.symm s) (hReindexed hNonempty) (hConverted.mpr hVisible)
  · change prep.steps+run.steps+(run.out.elim 0 (fun a => 8*a.1.length))+4 ≤
      50000000000*((originalVisiblePairs P R).card*(n.log2+2))+256
    rw [hOut]
    simp only [Option.elim]
    omega

def maximumCoordinateVisibilityClique (P : Input n) (hn : 3 ≤ n) (hGP : Projection.GeneralPosition P)
    (hSimple : SimpleCoordinateBoundary P) : Counted (Option (List (Fin n))) :=
  let result := optimizeCoordinateVisibilityClique P hn hGP hSimple (fun _ => 1)
  ⟨result.out.map Prod.fst,result.steps+2⟩

theorem maximumCoordinateVisibilityClique_verified (P : Input n) (hn : 3 ≤ n)
    (hGP : Projection.GeneralPosition P) (hSimple : SimpleCoordinateBoundary P) :
    let R := coordinatePolygonRegion P hn
    let result := maximumCoordinateVisibilityClique P hn hGP hSimple
    let m := (originalVisiblePairs P R).card
    (∃ word, result.out = some word ∧ word.Nodup ∧ word ≠ [] ∧ VisibleClique R P word.toFinset ∧
      ∀ s, VisibleClique R P s → s.card ≤ word.length) ∧
      result.steps ≤ 50000000000*(m*(n.log2+2))+258 := by
  obtain ⟨⟨word,score,hOut,hNo,hNe,hClique,hScore,hBest⟩,hTime⟩ :=
    optimizeCoordinateVisibilityClique_verified P hn hGP hSimple (fun _ => 1)
  refine ⟨⟨word,?_,hNo,hNe,hClique,?_⟩,Nat.add_le_add_right hTime 2⟩
  · simp only [maximumCoordinateVisibilityClique,hOut,Option.map_some]
  · intro s hs
    by_cases hEmpty : s = ∅
    · simp [hEmpty]
    · have h := hBest s (Finset.ne_empty_iff_nonempty.mp hEmpty) hs
      have hCard : (s.card : ℝ) ≤ (word.toFinset.card : ℝ) := by simpa [hScore] using h
      rw [List.toFinset_card_of_nodup hNo] at hCard
      exact_mod_cast hCard

end
end ConvexLean.PolygonVisibility.ParentJournal
