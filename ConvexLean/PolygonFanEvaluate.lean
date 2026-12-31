import ConvexLean.PolygonReportedDAG
import ConvexLean.DagLengths

/-! Path counting and maximum weights on the retained compact fan graphs. -/
namespace ConvexLean.PolygonVisibility

open Cost (Counted)
open PathRepresentation
open DagDP.Indexed (getLength labelCount)

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {F : FanModel P R} {p : Fin n} {j : Bool}

def PartGraphResult.words (A : PartGraphResult F p j) : List (List (Fin n)) :=
  (A.index.paths A.unfiltered.sink A.unfiltered.source).map A.unfiltered.read

theorem PartGraphResult.mem_words (A : PartGraphResult F p j) (w : List (Fin n)) :
    w ∈ A.words ↔ F.fanWord p j w := by
  simp only [PartGraphResult.words, List.mem_map, A.index.mem_paths, A.agrees]
  exact A.unfiltered_language w

theorem PartGraphResult.words_nodup (A : PartGraphResult F p j) : A.words.Nodup := by
  unfold PartGraphResult.words
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (A.index.paths_nodup A.unfiltered.sink A.unfiltered.source)
  intro a b ha hb hNe he
  have hA := (A.index.mem_paths _ _ _).mp ha
  have hB := (A.index.mem_paths _ _ _).mp hb
  rw [A.agrees] at hA hB
  exact hNe (A.unfiltered_unambiguous a b hA hB he)

theorem PartGraphResult.nil_mem_words (A : PartGraphResult F p j) : [] ∈ A.words :=
  (A.mem_words []).mpr ⟨[], rfl, by simp, .nil⟩

def PartGraphResult.count (A : PartGraphResult F p j) : Counted ℕ :=
  let r := A.index.runLengthsCounted (fun _ => false) A.unfiltered.sink 0
  let raw := getLength r.out A.unfiltered.source 0
  ⟨if j then raw - 1 else raw, r.steps + 4⟩

theorem PartGraphResult.count_spec (A : PartGraphResult F p j) :
    A.count.out = if j then (A.words.erase []).length else A.words.length := by
  have h := A.index.runLengthsCounted_verified (fun _ => false) A.unfiltered.sink 0
  have he : getLength (A.index.runLengthsCounted (fun _ => false) A.unfiltered.sink 0).out A.unfiltered.source 0 = A.words.length := by
    rw [h.1]
    simp [PartGraphResult.words, labelCount]
  simp [PartGraphResult.count, he, List.length_erase_of_mem A.nil_mem_words]

theorem PartGraphResult.count_steps (A : PartGraphResult F p j) :
    A.count.steps = 16 * A.size + 8 * A.index.arcCount + 4 := by
  have h := A.index.runLengthsCounted_verified (fun _ => false) A.unfiltered.sink 0
  change (A.index.runLengthsCounted (fun _ => false) A.unfiltered.sink 0).steps + 4 = _
  rw [h.2]
  simp [DagDP.Indexed.arcCount]

def PartGraphResult.weight (A : PartGraphResult F p j) (w : Fin n → ℝ) (v : Fin A.size) : ℝ :=
  (A.unfiltered.label v).elim 0 w

def weightSum (w : Fin n → ℝ) (xs : List (Fin n)) : ℝ := (xs.map w).sum

theorem PartGraphResult.weight_sum (A : PartGraphResult F p j) (w : Fin n → ℝ) (path : List (Fin A.size)) :
    (path.map (A.weight w)).sum = weightSum w (A.unfiltered.read path) := by
  induction path with
  | nil => rfl
  | cons a rest ih => cases ha : A.unfiltered.label a <;>
      simpa [PartGraphResult.weight, LabeledDAG.read, weightSum, ha] using congrArg (fun x => A.weight w a + x) ih

def PartGraphResult.best (A : PartGraphResult F p j) (w : Fin n → ℝ) : Counted (Option (List (Fin n) × ℝ)) :=
  let r := A.index.runLongest (A.weight w) A.unfiltered.sink A.unfiltered.source
  match r.out with
  | none => ⟨none, r.steps + 4⟩
  | some path =>
    let word := A.unfiltered.read path
    ⟨some (p :: word, w p + weightSum w word), r.steps + 10 * path.length + 8⟩

theorem PartGraphResult.best_correct (A : PartGraphResult F p j) (w : Fin n → ℝ) :
    ∃ tail, (A.best w).out = some (p :: tail, w p + weightSum w tail) ∧ F.fanWord p j tail ∧
      ∀ other, F.fanWord p j other → weightSum w other ≤ weightSum w tail := by
  have h := A.index.runLongest_correct (A.weight w) A.unfiltered.sink A.unfiltered.source
  cases hOut : (A.index.runLongest (A.weight w) A.unfiltered.sink A.unfiltered.source).out with
  | none =>
    rw [hOut] at h
    obtain ⟨path, hPath, _⟩ := (A.unfiltered_language []).mpr ⟨[], rfl, by simp, .nil⟩
    exact (h ⟨path, by rw [A.agrees]; exact hPath⟩).elim
  | some path =>
    rw [hOut] at h
    obtain ⟨hPath, hMax⟩ := h
    refine ⟨A.unfiltered.read path, by simp only [PartGraphResult.best, hOut], ?_, ?_⟩
    · apply (A.unfiltered_language _).mp
      exact ⟨path, by rw [LabeledDAG.Path, ← A.agrees]; exact hPath, rfl⟩
    · intro other hOther
      obtain ⟨ys, hY, he⟩ := (A.unfiltered_language other).mpr hOther
      have h := hMax ys (by rw [A.agrees]; exact hY)
      simp only [List.map_cons, List.sum_cons, add_le_add_iff_left, A.weight_sum, he] at h
      exact h

theorem PartGraphResult.best_steps (A : PartGraphResult F p j) (w : Fin n → ℝ) :
    (A.best w).steps ≤ 40 * A.size + 12 * A.index.arcCount + 18 := by
  have h := A.index.runLongest_correct (A.weight w) A.unfiltered.sink A.unfiltered.source
  have hs := A.index.runLongest_steps (A.weight w) A.unfiltered.sink A.unfiltered.source
  cases hOut : (A.index.runLongest (A.weight w) A.unfiltered.sink A.unfiltered.source).out with
  | none => simp only [PartGraphResult.best, hOut]; omega
  | some path =>
    rw [hOut] at h
    have hn := h.1.nodup_of_rank Fin.val (fun {_ _} he => A.index.advances he)
    have hc := (A.unfiltered.source :: path).toFinset.card_le_univ
    rw [List.toFinset_card_of_nodup hn, Fintype.card_fin, List.length_cons] at hc
    simp only [PartGraphResult.best, hOut]
    omega

end
end ConvexLean.PolygonVisibility
