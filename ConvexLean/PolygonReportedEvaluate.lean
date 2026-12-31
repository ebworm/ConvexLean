import ConvexLean.PolygonFanEvaluate
import ConvexLean.PolygonReportedDAG
import ConvexLean.PolygonCliqueSets

/-! Evaluate the reported visibility graph without materializing clique words. -/
namespace ConvexLean.PolygonVisibility

open Cost (Counted)
open PathRepresentation
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {F : FanModel P R} {p : Fin n} {j : Bool}

def PartGraphResult.admittedWords (A : PartGraphResult F p j) : List (List (Fin n)) :=
  if j then A.words.erase [] else A.words

theorem PartGraphResult.mem_admittedWords (A : PartGraphResult F p j) (w : List (Fin n)) :
    w ∈ A.admittedWords ↔ F.fanWord p j w ∧ (j = true → w ≠ []) := by
  cases j
  · simpa [PartGraphResult.admittedWords] using A.mem_words w
  · simp only [PartGraphResult.admittedWords, ite_true, A.words_nodup.mem_erase_iff, A.mem_words w, true_implies, and_comm]

theorem PartGraphResult.admittedWords_nodup (A : PartGraphResult F p j) : A.admittedWords.Nodup := by
  unfold PartGraphResult.admittedWords
  split
  · exact A.words_nodup.erase _
  · exact A.words_nodup

namespace FanPrepare

def ReportedDAG.part (D : ReportedDAG F) (i : Fin (n * 2)) := D.parts (fanAddress n i).1 (fanAddress n i).2

def ReportedDAG.wordsAt (D : ReportedDAG F) (i : Fin (n * 2)) : List (List (Fin n)) :=
  (D.part i).admittedWords.map (List.cons (fanAddress n i).1)

def ReportedDAG.words (D : ReportedDAG F) : List (List (Fin n)) :=
  [] :: (List.finRange (n * 2)).flatMap D.wordsAt

theorem ReportedDAG.mem_words (D : ReportedDAG F) (w : List (Fin n)) : w ∈ D.words ↔ CanonicalVisibilityWord P R w := by
  have hLang := allCliques_represents F D.parts _ D.rankBound w
  rw [allCliques, LabeledDAG.withDirect_spells, fans, AnchorUnion.spells] at hLang
  rw [← hLang]
  simp only [ReportedDAG.words, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and, ReportedDAG.wordsAt,
    List.mem_map, ReportedDAG.part, PartGraphResult.mem_admittedWords]
  constructor
  · rintro (rfl | ⟨i, tail, hTail, rfl⟩)
    · exact Or.inr rfl
    · exact Or.inl ⟨i, tail, rfl, ((D.parts (fanAddress n i).1 (fanAddress n i).2).language tail).mpr hTail⟩
  · rintro (⟨i, tail, rfl, hTail⟩ | rfl)
    · exact Or.inr ⟨i, tail, ((D.parts (fanAddress n i).1 (fanAddress n i).2).language tail).mp hTail, rfl⟩
    · exact Or.inl rfl

theorem ReportedDAG.words_nodup (D : ReportedDAG F) : D.words.Nodup := by
  apply List.nodup_cons.mpr
  refine ⟨?_, List.nodup_flatMap.mpr ⟨?_, ?_⟩⟩
  · simp [ReportedDAG.wordsAt]
  · intro i hi
    exact (D.part i).admittedWords_nodup.map (fun _ _ he => (List.cons.inj he).2)
  · apply (List.nodup_finRange (n * 2)).imp
    intro i k hNe word hwI hwK
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hwI
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hwK
    obtain ⟨hAnchor, rfl⟩ := List.cons.inj he
    have ha := ((D.part i).mem_admittedWords b).mp ha
    have hb := ((D.part k).mem_admittedWords b).mp hb
    have hBand := F.route_unique (fanAddress n k).1 hb.1 (hAnchor.symm ▸ ha.1) hb.2 ha.2
    exact hNe ((fanAddress n).injective (Prod.ext hAnchor hBand)).symm

def ReportedDAG.count (D : ReportedDAG F) : Counted ℕ :=
  let counts := (List.finRange (n * 2)).map fun i => (D.part i).count
  ⟨(counts.map Counted.out).sum + 1, (counts.map fun r => r.steps + 4).sum + 2⟩

theorem ReportedDAG.count_correct (D : ReportedDAG F) : D.count.out = D.words.toFinset.card := by
  rw [List.toFinset_card_of_nodup D.words_nodup]
  simp [ReportedDAG.count, ReportedDAG.words, ReportedDAG.wordsAt, List.map_map, List.flatMap_def, List.length_flatten,
    Function.comp_def, PartGraphResult.count_spec, PartGraphResult.admittedWords, Nat.add_comm]
  congr 1
  apply List.map_congr_left
  intro i _
  by_cases h : (fanAddress n i).2 = true
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

private def heavier (a b : Option (List (Fin n) × ℝ)) : Option (List (Fin n) × ℝ) :=
  match a, b with
  | none, b => b
  | a, none => a
  | some a, some b => if a.2 ≤ b.2 then some b else some a

private theorem heavier_spec (a b : Option (List (Fin n) × ℝ)) :
    (∀ v, heavier a b = some v → a = some v ∨ b = some v) ∧
    (∀ v, a = some v ∨ b = some v → ∃ top, heavier a b = some top ∧ v.2 ≤ top.2) := by
  cases a <;> cases b
  · simp [heavier]
  · simp [heavier]
  · simp [heavier]
  · rename_i a b
    by_cases h : a.2 ≤ b.2
    · constructor
      · simp [heavier, h]
      · rintro v (he | he)
        · exact ⟨b, by simp [heavier, h], (Option.some.inj he) ▸ h⟩
        · exact ⟨b, by simp [heavier, h], (Option.some.inj he) ▸ le_rfl⟩
    · constructor
      · simp [heavier, h]
      · rintro v (he | he)
        · exact ⟨a, by simp [heavier, h], (Option.some.inj he) ▸ le_rfl⟩
        · exact ⟨a, by simp [heavier, h], (Option.some.inj he) ▸ le_of_lt (lt_of_not_ge h)⟩

private theorem fold_heavier_spec (xs : List (Option (List (Fin n) × ℝ))) :
    (∀ v, xs.foldr heavier none = some v → some v ∈ xs) ∧
    (∀ v, some v ∈ xs → ∃ top, xs.foldr heavier none = some top ∧ v.2 ≤ top.2) := by
  induction xs with
  | nil => simp
  | cons first rest ih =>
    have hs := heavier_spec first (rest.foldr heavier none)
    constructor
    · intro v hv
      exact (hs.1 v hv).elim (fun he => List.mem_cons.mpr (Or.inl he.symm))
        (fun he => List.mem_cons_of_mem _ (ih.1 v he))
    · intro v hv
      rcases List.mem_cons.mp hv with hv | hv
      · exact hs.2 v (Or.inl hv.symm)
      · obtain ⟨mid, hMid, hLe⟩ := ih.2 v hv
        obtain ⟨top, hTop, hBound⟩ := hs.2 mid (Or.inr hMid)
        exact ⟨top, hTop, hLe.trans hBound⟩

def ReportedDAG.best (D : ReportedDAG F) (w : Fin n → ℝ) : Counted (Option (List (Fin n) × ℝ)) :=
  let trials := (List.finRange (n * 2)).map fun i => (D.part i).best w
  ⟨(trials.map Counted.out).foldr heavier none, (trials.map fun r => r.steps + 5).sum + 2⟩

theorem ReportedDAG.best_correct (D : ReportedDAG F) (w : Fin n → ℝ) :
    let answer := (D.best w).out
    (∀ word score, answer = some (word, score) → word ≠ [] ∧ CanonicalVisibilityWord P R word ∧
      score = weightSum w word) ∧
    (∀ other, other ≠ [] → CanonicalVisibilityWord P R other →
      ∃ word score, answer = some (word, score) ∧ weightSum w other ≤ score) := by
  let candidates := (List.finRange (n * 2)).map fun i => ((D.part i).best w).out
  have hs := fold_heavier_spec candidates
  constructor
  · intro word score h
    have hFold : candidates.foldr heavier none = some (word, score) := by
      simpa only [ReportedDAG.best, List.map_map, Function.comp_def] using h
    obtain ⟨i, _, he⟩ := List.mem_map.mp (hs.1 _ hFold)
    obtain ⟨tail, hBest, hFan, _⟩ := (D.part i).best_correct w
    rw [hBest] at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
    exact ⟨List.cons_ne_nil _ _, F.fanWord_cons _ _ _ hFan, rfl⟩
  · intro other hOther hClique
    rcases hClique with rfl | ⟨p, qs, rfl, hSee, hPair⟩
    · exact (hOther rfl).elim
    obtain ⟨j, hFan, _⟩ := F.routed p qs hSee hPair
    let i := (fanAddress n).symm (p, j)
    have hi : fanAddress n i = (p, j) := Equiv.apply_symm_apply _ _
    obtain ⟨tail, hBest, _, hMax⟩ := (D.parts p j).best_correct w
    have hCand : some (p :: tail, w p + weightSum w tail) ∈ candidates := by
      apply List.mem_map.mpr
      refine ⟨i, List.mem_finRange i, ?_⟩
      unfold ReportedDAG.part
      rw [hi]
      exact hBest
    obtain ⟨⟨win, val⟩, hWin, hLe⟩ := hs.2 _ hCand
    refine ⟨win, val, ?_, ?_⟩
    · simpa only [ReportedDAG.best, List.map_map, Function.comp_def] using hWin
    · change w p + weightSum w (Projection.indices qs) ≤ val
      exact (add_le_add_right (hMax _ hFan) (w p)).trans hLe

def countReported (F : FanModel P R) (rep : Reports P R) (complete : rep.Complete) : Counted ℕ :=
  let dag := assembleReported F rep complete
  let value := dag.out.count
  ⟨value.out, dag.steps + value.steps⟩

theorem countReported_correct (F : FanModel P R) (rep : Reports P R) (complete : rep.Complete) :
    ∃ words : Finset (List (Fin n)), (∀ w, w ∈ words ↔ CanonicalVisibilityWord P R w) ∧
      (countReported F rep complete).out = words.card := by
  let D := (assembleReported F rep complete).out
  exact ⟨D.words.toFinset, fun w => (List.mem_toFinset).trans (D.mem_words w), D.count_correct⟩

theorem countReported_cliques (F : FanModel P R) (rep : Reports P R) (complete : rep.Complete) :
    ∃ cliques : Finset (Finset (Fin n)), (∀ s, s ∈ cliques ↔ VisibleClique R P s) ∧
      (countReported F rep complete).out = cliques.card := by
  obtain ⟨words, hWords, hCount⟩ := countReported_correct F rep complete
  refine ⟨words.image List.toFinset, ?_, ?_⟩
  · intro s
    rw [Finset.mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact F.visible_of_word ((hWords w).mp hw)
    · intro hs
      obtain ⟨w, hw, he⟩ := F.word_of_visible s hs
      exact ⟨w, (hWords w).mpr hw, he⟩
  · rw [hCount, Finset.card_image_of_injOn]
    intro u hu v hv he
    exact CanonicalVisibilityWord.eq_of_toFinset F.generalPosition ((hWords u).mp hu) ((hWords v).mp hv) he

def optimizeReported (F : FanModel P R) (rep : Reports P R) (complete : rep.Complete) (w : Fin n → ℝ) :
    Counted (Option (List (Fin n) × ℝ)) :=
  let dag := assembleReported F rep complete
  let value := dag.out.best w
  ⟨value.out, dag.steps + value.steps⟩

theorem optimizeReported_correct (F : FanModel P R) (rep : Reports P R) (complete : rep.Complete) (w : Fin n → ℝ) :
    match (optimizeReported F rep complete w).out with
    | none => ∀ S, VisibleClique R P S → S = ∅
    | some (word, score) => word.Nodup ∧ word ≠ [] ∧ VisibleClique R P word.toFinset ∧
        score = (∑ v ∈ word.toFinset, w v) ∧
        ∀ S, S.Nonempty → VisibleClique R P S → (∑ v ∈ S, w v) ≤ score := by
  let D := (assembleReported F rep complete).out
  have ⟨hSource, hDom⟩ := D.best_correct w
  cases h : (D.best w).out with
  | none =>
    simp only [optimizeReported, D, h]
    intro S hS
    by_contra hNonempty
    obtain ⟨v, hv, hvS⟩ := F.word_of_visible S hS
    have hList : v ≠ [] := fun he => hNonempty (by simpa [he] using hvS.symm)
    obtain ⟨_, _, hVal, _⟩ := hDom v hList hv
    rw [h] at hVal
    cases hVal
  | some win =>
    obtain ⟨word, score⟩ := win
    have ⟨hNonempty, hWord, hScore⟩ := hSource word score h
    simp only [optimizeReported, D, h]
    refine ⟨CanonicalVisibilityWord.nodup hWord, hNonempty, F.visible_of_word hWord, ?_, ?_⟩
    · rw [hScore]
      exact (List.sum_toFinset w (CanonicalVisibilityWord.nodup hWord)).symm
    · intro S hNonempty hS
      obtain ⟨v, hv, hvS⟩ := F.word_of_visible S hS
      have hList : v ≠ [] := fun he => hNonempty.ne_empty (by simpa [he] using hvS.symm)
      obtain ⟨other, val, hVal, hLe⟩ := hDom v hList hv
      rw [h] at hVal
      have hScoreEq := (Prod.mk.inj (Option.some.inj hVal)).2
      rw [← hvS, List.sum_toFinset w (CanonicalVisibilityWord.nodup hv), hScoreEq]
      exact hLe

end FanPrepare
end
end ConvexLean.PolygonVisibility
