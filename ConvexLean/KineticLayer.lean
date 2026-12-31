import ConvexLean.ChainReplacement

/-! A reference implementation of the batch meeting rule in Section 6.3.
    It materializes the pair-slope schedule, so it specifies the results of
    the kinetic sweep without using the balanced event-tree time bound. -/
noncomputable section
namespace ConvexLean.KineticLayer

open ChainReplacement (Edge Entry Layer Threshold key get candidate step layer)
open Directions (Rightward edgeSlope)

variable {n : Nat}

private def rightEdges (P : Input n) : List (Edge n) :=
  (Directions.sortedEdges P).filter fun e => decide ((P.pt e.1).1 < (P.pt e.2).1)

private theorem mem_rightEdges {P : Input n} {e : Edge n} : e ∈ rightEdges P ↔ Rightward P e := by
  simp only [rightEdges, List.mem_filter, decide_eq_true_eq, Rightward,
    (Directions.sortedEdges_perm P).mem_iff, Directions.mem_allEdges]
  refine ⟨And.right, fun hx => ⟨?_, hx⟩⟩
  intro he
  rw [he] at hx
  exact (lt_irrefl _) hx

def events (P : Input n) : List (List (Edge n)) := Directions.groupByKey (key P) (rightEdges P)

theorem events_grouped (P : Input n) : Directions.Grouped (key P) (events P) := by
  apply Directions.groupByKey_grouped
  apply List.Pairwise.imp_of_mem ?_ ((Directions.sortedEdges_sorted P).sublist List.filter_sublist)
  intro e f he hf hLE
  have hh₁ := Directions.half_eq_zero.mpr (mem_rightEdges.mp he)
  have hh₂ := Directions.half_eq_zero.mpr (mem_rightEdges.mp hf)
  apply le_of_not_gt
  intro hgt
  have hDir : Directions.directionLT P f e := Directions.directionLT_iff.mpr
    (Or.inr ⟨hh₂.trans hh₁.symm, ChainReplacement.key_lt_key.mp hgt⟩)
  exact hDir.not_ge (Prod.Lex.toLex_le_toLex'.mp hLE).1

theorem mem_events {P : Input n} {e : Edge n} : e ∈ (events P).flatten ↔ Rightward P e := by
  simpa [events] using (mem_rightEdges (P := P) (e := e))

private def empty (n : Nat) : Layer n := Vector.replicate n none

@[simp] private theorem get_empty (q : Fin n) : get (empty n) q = none := by
  simp [ChainReplacement.get, empty]

private def below (t : Layer n) (u : Fin n) (s : Threshold) : Bool :=
  (get t u).any fun c => decide (c.last < s)

private theorem below_iff {t : Layer n} {u : Fin n} {s : Threshold} : below t u s = true ↔
    ∃ c, get t u = some c ∧ c.last < s := by
  cases ho : get t u <;> simp [below, ho]

private def eligible (P : Input n) (A : Finset (Fin n)) (t done : Layer n) (q : Fin n) (e : Edge n) : Bool :=
  decide (e.2 = q) && (candidate P A t e.2 e.1).isSome && below t e.2 (key P e) && (get done e.1).isNone

private theorem eligible_iff {P : Input n} {A : Finset (Fin n)} {t done : Layer n}
    {q : Fin n} {e : Edge n} : eligible P A t done q e = true ↔
      e.2 = q ∧ candidate P A t e.2 e.1 = some ⟨key P e, some e.1⟩ ∧
        (∃ c, get t e.2 = some c ∧ c.last < key P e) ∧ get done e.1 = none := by
  simp only [eligible, Bool.and_eq_true, decide_eq_true_eq, below_iff, Option.isNone_iff_eq_none,
    and_assoc]
  constructor
  · rintro ⟨hq, hCandidate, hBelow, hAlive⟩
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hCandidate
    obtain ⟨before, ho, hm, hx, hs, he⟩ := (ChainReplacement.candidate_iff _ _ _ _ _ _).mp hc
    exact ⟨hq, he ▸ hc, hBelow, hAlive⟩
  · rintro ⟨hq, hCandidate, hBelow, hAlive⟩
    exact ⟨hq, Option.isSome_iff_exists.mpr ⟨_, hCandidate⟩, hBelow, hAlive⟩

/-- One group uses the same set of already removed vertices for all its
    tests. Targets activated at the meeting time fail the strict test. -/
def batch (P : Input n) (A : Finset (Fin n)) (t done : Layer n) (es : List (Edge n)) : Layer n :=
  Vector.ofFn fun q =>
    (get done q).or ((es.find? (eligible P A t done q)).map fun e => ⟨key P e, some e.1⟩)

private theorem get_batch (P : Input n) (A : Finset (Fin n)) (t done : Layer n)
    (es : List (Edge n)) (q : Fin n) : get (batch P A t done es) q =
      (get done q).or ((es.find? (eligible P A t done q)).map fun e => ⟨key P e, some e.1⟩) := by
  simp [batch, ChainReplacement.get]

private theorem batch_keeps {P : Input n} {A : Finset (Fin n)} {t done : Layer n}
    {es : List (Edge n)} {q : Fin n} {c : Entry n} (h : get done q = some c) :
      get (batch P A t done es) q = some c := by simp [get_batch, h]

private theorem batch_from {P : Input n} {A : Finset (Fin n)} {t done : Layer n}
    {es : List (Edge n)} {q : Fin n} {c : Entry n} (h : get (batch P A t done es) q = some c) :
      get done q = some c ∨ ∃ e ∈ es, e.2 = q ∧ c.last = key P e ∧
        candidate P A t e.2 e.1 = some c := by
  rw [get_batch] at h
  cases hold : get done q with
  | some old => exact Or.inl (by simpa [hold] using h)
  | none =>
    cases hFind : es.find? (eligible P A t done q) with
    | none => simp [hold, hFind] at h
    | some e =>
      obtain ⟨he, hCand, _, _⟩ := eligible_iff.mp (List.find?_some hFind)
      have hc : c = ⟨key P e, some e.1⟩ := (Option.some.inj (by simpa [hold, hFind] using h)).symm
      exact Or.inr ⟨e, List.mem_of_find?_eq_some hFind, he, by rw [hc], hc.symm ▸ hCand⟩

private theorem batch_fills {P : Input n} {A : Finset (Fin n)} {t done : Layer n}
    {es : List (Edge n)} {q : Fin n} {e : Edge n} (he : e ∈ es)
    (hTrue : eligible P A t done q e = true) (hNone : get done q = none)
    (hEqual : ∀ f ∈ es, key P f = key P e) :
      ∃ c, get (batch P A t done es) q = some c ∧ c.last = key P e := by
  cases hFind : es.find? (eligible P A t done q) with
  | none => exact ((List.find?_eq_none.mp hFind e he) hTrue).elim
  | some f =>
    exact ⟨⟨key P f, some f.1⟩, by simp [get_batch, hNone, hFind],
      hEqual f (List.mem_of_find?_eq_some hFind)⟩

private def runFrom (P : Input n) (A : Finset (Fin n)) (t done : Layer n)
    (bs : List (List (Edge n))) : Layer n := bs.foldl (batch P A t) done

def run (P : Input n) (A : Finset (Fin n)) (t : Layer n) : Layer n :=
  runFrom P A t (empty n) (events P)

private theorem runFrom_keeps {P : Input n} {A : Finset (Fin n)} {t done : Layer n}
    {bs : List (List (Edge n))} {q : Fin n} {c : Entry n} (h : get done q = some c) :
    get (runFrom P A t done bs) q = some c := by
  induction bs generalizing done with
  | nil => exact h
  | cons es bs ih => exact ih (batch_keeps (P := P) (A := A) (t := t) (es := es) h)

private theorem runFrom_from {P : Input n} {A : Finset (Fin n)} {t done : Layer n}
    {bs : List (List (Edge n))} {q : Fin n} {c : Entry n} (h : get (runFrom P A t done bs) q = some c) :
    get done q = some c ∨ ∃ e ∈ bs.flatten, e.2 = q ∧ c.last = key P e ∧
      candidate P A t e.2 e.1 = some c := by
  induction bs generalizing done with
  | nil => exact Or.inl h
  | cons es bs ih =>
    rcases ih h with he | ⟨f, hf, hq, hl, hc⟩
    · rcases batch_from he with hh | ⟨f, hf, hq, hl, hc⟩
      · exact Or.inl hh
      · exact Or.inr ⟨f, List.mem_append_left _ hf, hq, hl, hc⟩
    · exact Or.inr ⟨f, List.mem_append_right _ hf, hq, hl, hc⟩

theorem run_chosen {P : Input n} {A : Finset (Fin n)} {t : Layer n} {q : Fin n} {c : Entry n}
    (h : get (run P A t) q = some c) : ∃ u, candidate P A t q u = some c := by
  rcases runFrom_from h with he | ⟨e, _, hq, _, hc⟩
  · simp at he
  · exact ⟨e.1, hq ▸ hc⟩

private theorem step_le_candidate {P : Input n} {A : Finset (Fin n)} {t : Layer n}
    {q u : Fin n} {chosen c : Entry n} (hStep : get (step P A t) q = some chosen)
    (hCand : candidate P A t q u = some c) : chosen.last ≤ c.last := by
  obtain ⟨old, hold, hq, hx, hs, rfl⟩ := (ChainReplacement.candidate_iff _ _ _ _ _ _).mp hCand
  obtain ⟨best, hb, hle⟩ := ChainReplacement.step_min hold hq hx hs
  rw [hStep] at hb
  exact (Option.some.inj hb).symm ▸ hle

/-- A minimum candidate is assigned at its meeting. An earlier removal
    of its target would give a smaller answer. An earlier removal of its
    predecessor would give a strictly better feasible chord. -/
theorem run_attains {P : Input n} {A : Finset (Fin n)} {p q : Fin n} {θ : Threshold}
    {l : Nat} (hPositive : 0 < l) {chosen : Entry n}
    (hStep : get (step P A (layer P A p θ l)) q = some chosen) :
    ∃ actual, get (run P A (layer P A p θ l)) q = some actual ∧ actual.last = chosen.last := by
  let t := layer P A p θ l
  obtain ⟨u, old, hget, hq, hx, hs, heChosen⟩ := ChainReplacement.step_chosen hStep
  let e : Edge n := (u, q)
  have hCand : candidate P A t q u = some chosen :=
    (ChainReplacement.candidate_iff _ _ _ _ _ _).mpr ⟨old, hget, hq, hx, hs, heChosen⟩
  have hTime : chosen.last = key P e := by rw [heChosen]
  obtain ⟨es, hGroup, he⟩ := List.mem_flatten.mp (mem_events.mpr hx)
  obtain ⟨pre, post, hsched⟩ := List.mem_iff_append.mp hGroup
  have hOrd := (events_grouped P).ordered
  rw [hsched] at hOrd
  have hEarlier (f : Edge n) (hf : f ∈ pre.flatten) : key P f < key P e := by
    obtain ⟨fs, hFs, hf⟩ := List.mem_flatten.mp hf
    exact (List.pairwise_append.mp hOrd).2.2 fs hFs es (by simp) f hf e he
  let done := runFrom P A t (empty n) pre
  have hPrior (v : Fin n) (c : Entry n) (h : get done v = some c) :
      ∃ f, f.2 = v ∧ c.last = key P f ∧ key P f < key P e ∧
        candidate P A t v f.1 = some c := by
    rcases runFrom_from h with hr | ⟨f, hf, hv, hl, hc⟩
    · simp at hr
    · exact ⟨f, hv, hl, hEarlier f hf, hv ▸ hc⟩
  have hNoneQ : get done q = none := by
    cases hr : get done q with
    | none => rfl
    | some c =>
      obtain ⟨f, _, hl, ht, hc⟩ := hPrior q c hr
      have hle := step_le_candidate hStep hc
      rw [hTime, hl] at hle
      exact (ht.not_ge hle).elim
  have hNoneU : get done u = none := by
    cases hr : get done u with
    | none => rfl
    | some c =>
      obtain ⟨f, hv, hl, ht, hc⟩ := hPrior u c hr
      obtain ⟨previous, hPrevious, _, hvu, hActive, _⟩ := (ChainReplacement.candidate_iff _ _ _ _ _ _).mp hc
      have hTime' : key P (f.1, u) < key P (u, q) := by simpa [e, ← hv] using ht
      obtain ⟨hvq, hCan, hImprove⟩ := ChainReplacement.removed_tail_dominated hvu hx hActive hTime'
      have hfq : candidate P A t q f.1 = some ⟨key P (f.1, q), some f.1⟩ :=
        (ChainReplacement.candidate_iff _ _ _ _ _ _).mpr ⟨previous, hPrevious, hq, hvq, hCan, rfl⟩
      have hle := step_le_candidate hStep hfq
      exact (hImprove.not_ge (hTime ▸ hle : key P e ≤ key P (f.1, q))).elim
  have hActiveQ := ChainReplacement.target_activated hPositive hget hq hx hs
  have hTrue : eligible P A t done q e = true := by
    apply eligible_iff.mpr
    exact ⟨rfl, heChosen ▸ hCand, hActiveQ, hNoneU⟩
  have hEqual := (events_grouped P).homogeneous es hGroup
  obtain ⟨c, hc, hl⟩ := batch_fills he hTrue hNoneQ (fun f hf => hEqual f hf e he)
  refine ⟨c, ?_, hl.trans hTime.symm⟩
  have hFinish := runFrom_keeps (P := P) (A := A) (t := t) (bs := post) hc
  change get ((events P).foldl (batch P A t) (empty n)) q = some c
  rw [hsched, List.foldl_append]
  exact hFinish

/-- The event rule computes the recurrence's minimum for every target of a
    positive layer. Predecessors can differ only when the minimum ties. -/
theorem run_score {P : Input n} {A : Finset (Fin n)} {p q : Fin n} {θ : Threshold}
    {l : Nat} (hPositive : 0 < l) :
    (get (run P A (layer P A p θ l)) q).map Entry.last =
      (get (layer P A p θ (l + 1)) q).map Entry.last := by
  rw [ChainReplacement.layer_succ]
  cases hs : get (step P A (layer P A p θ l)) q with
  | none =>
    cases hr : get (run P A (layer P A p θ l)) q with
    | none => rfl
    | some c =>
      obtain ⟨u, hCand⟩ := run_chosen hr
      obtain ⟨old, hold, hq, hx, hLast, _⟩ := (ChainReplacement.candidate_iff _ _ _ _ _ _).mp hCand
      obtain ⟨best, hb, _⟩ := ChainReplacement.step_min hold hq hx hLast
      rw [hs] at hb
      cases hb
  | some c =>
    obtain ⟨actual, hActual, he⟩ := run_attains hPositive hs
    simp [hActual, he]

end ConvexLean.KineticLayer
