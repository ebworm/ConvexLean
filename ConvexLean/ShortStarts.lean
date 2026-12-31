import ConvexLean.ShortMarkRuns
import ConvexLean.StartDriver

/-! Dispatch the short-word test over the initial or finite targets returned
by the start driver, retaining a largest answer in original orientation. -/

noncomputable section

namespace ConvexLean.ShortStarts

open Cost (Counted)
open StartWindows (RunMark StartTargets inRun)

variable {n : Nat}

inductive Trial (n : Nat)
  | initial (p : Fin n)
  | finite (mark : RunMark n)

def trials : StartTargets n → List (Trial n)
  | .initial points => points.map Trial.initial
  | .finite marks => marks.map Trial.finite

def Trial.Valid (P : Input n) : Trial n → Prop
  | .initial _ => True
  | .finite mark => (ShortMark.finite mark.mark).Valid (inRun P mark.tag)

def Trial.run (P : Input n) (U : Nat) : Trial n → Counted (Option (List (Fin n)))
  | .initial p => ShortMark.run P ⟨p, none⟩ U
  | .finite mark => ShortMark.runTagged P mark U

def outputSize (x : Option (List (Fin n))) : Nat := (x.map List.length).getD 0

def scan (P : Input n) (U : Nat) : List (Trial n) → Counted (Option (List (Fin n)))
  | [] => ⟨none, 4⟩
  | t :: ts =>
    let first := t.run P U
    let rest := scan P U ts
    let a := outputSize first.out
    let b := outputSize rest.out
    ⟨(if b ≤ a then first.out else rest.out), first.steps + rest.steps + 4 * (a + b) + 12⟩

def testTargets (P : Input n) (U : Nat) (targets : StartTargets n) :
    Counted (Option (List (Fin n))) :=
  let tests := trials targets
  let result := scan P U tests
  ⟨result.out, result.steps + 8 * tests.length + 8⟩

theorem Trial.sound (P : Input n) (U : Nat) (t : Trial n)
    (hx : Function.Injective fun i => (P.pt i).1) (hU : ChainBound P U) (hValid : t.Valid P)
    {vertices : List (Fin n)} (h : (t.run P U).out = some vertices) :
    vertices.Nodup ∧ CCW P vertices ∧ InConvexPosition (pts P vertices.toFinset) := by
  cases t with
  | initial p =>
    have hv : (⟨p, none⟩ : PackedCounts.Mark n).Valid P := by simp [PackedCounts.Mark.Valid]
    have hs := ShortMark.run_optimal P ⟨p, none⟩ U hx hv hU
    change (ShortMark.run P ⟨p, none⟩ U).out = some vertices at h
    rw [h] at hs
    exact ⟨hs.2.1, hs.2.2.1, hs.2.2.2.1.1⟩
  | finite m =>
    let Q := inRun P m.tag
    have hQ : Function.Injective fun i => (Q.pt i).1 := by
      simpa only [Q, StartWindows.inRun_x] using hx
    have hs := ShortMark.run_optimal Q (ShortMark.finite m.mark) U hQ hValid
      (ShortMark.inRun_chainBound P m.tag hU)
    have he : ((ShortMark.run Q (ShortMark.finite m.mark) U).out.map (ShortMark.restore m.tag)) =
        some vertices := h
    cases ht : (ShortMark.run Q (ShortMark.finite m.mark) U).out with
    | none => simp [ht] at he
    | some vs =>
      rw [ht] at hs
      have hr : ShortMark.restore m.tag vs = vertices := by simpa [ht] using he
      rw [← hr, ShortMark.restore_toFinset]
      exact ⟨ShortMark.restore_nodup m.tag hs.2.1, ShortMark.restore_ccw P m.tag hs.2.2.1,
        (StartWindows.inRun_position_iff P m.tag _).mp hs.2.2.2.1.1⟩

theorem scan_from (P : Input n) (U : Nat) (ts : List (Trial n)) {vs : List (Fin n)}
    (h : (scan P U ts).out = some vs) : ∃ t ∈ ts, (t.run P U).out = some vs := by
  induction ts with
  | nil => simp [scan] at h
  | cons t ts ih =>
    simp only [scan] at h
    split at h
    · exact ⟨t, List.mem_cons_self .., h⟩
    · obtain ⟨a, ha, he⟩ := ih h
      exact ⟨a, List.mem_cons_of_mem _ ha, he⟩

theorem scan_dominates (P : Input n) (U : Nat) (ts : List (Trial n)) {t : Trial n} (ht : t ∈ ts) :
    outputSize (t.run P U).out ≤ outputSize (scan P U ts).out := by
  induction ts with
  | nil => simp at ht
  | cons a as ih =>
    rcases List.mem_cons.mp ht with rfl | ht
    · simp only [scan]
      split
      · exact le_rfl
      · exact (Nat.lt_of_not_ge ‹¬ _›).le
    · have h := ih ht
      simp only [scan]
      split
      · exact h.trans ‹_ ≤ _›
      · exact h

theorem testTargets_optimal (P : Input n) (U : Nat) (targets : StartTargets n)
    (hx : Function.Injective fun i => (P.pt i).1) (hU : ChainBound P U)
    (hValid : ∀ t ∈ trials targets, t.Valid P)
    {s : Finset (Fin n)} (hs : InConvexPosition (pts P s)) (hsize : 3 ≤ s.card)
    (hBest : ∀ t, InConvexPosition (pts P t) → t.card ≤ s.card) (hHits : targets.Hits P s) :
    ∃ vertices, (testTargets P U targets).out = some vertices ∧ ConvexLean.Optimal P vertices := by
  have hw : ∃ t ∈ trials targets, ∃ vs, (t.run P U).out = some vs ∧ ConvexLean.Optimal P vs := by
    cases targets with
    | initial points =>
      obtain ⟨p, hm, hp, hLeft⟩ := hHits
      exact ⟨Trial.initial p, List.mem_map.mpr ⟨p, hm, rfl⟩,
        ShortMark.run_initial_optimal_of_leftmost P p U hx hU s hp hLeft hs hsize hBest⟩
    | finite marks =>
      obtain ⟨m, hm, a, b, lo, up, hhit, hchain, hOpt⟩ := hHits
      have ht : Trial.finite m ∈ trials (.finite marks) := List.mem_map.mpr ⟨m, hm, rfl⟩
      have hb := hOpt.best s ((StartWindows.inRun_position_iff P m.tag s).mpr hs)
      exact ⟨Trial.finite m, ht, ShortMark.runTagged_optimal_of_hit P m U hx hU
        (hValid _ ht) hchain hhit hOpt (hsize.trans hb)⟩
  obtain ⟨t, ht, vs, he, hOpt⟩ := hw
  have hd := scan_dominates P U (trials targets) ht
  rw [he] at hd
  have hδ : s.card ≤ vs.length := hOpt.best s hs
  change (∃ vertices, (scan P U (trials targets)).out = some vertices ∧ ConvexLean.Optimal P vertices)
  cases hScan : (scan P U (trials targets)).out with
  | none =>
    rw [hScan] at hd
    change vs.length ≤ 0 at hd
    omega
  | some vertices =>
    rw [hScan] at hd
    obtain ⟨selected, hs', hsel⟩ := scan_from P U (trials targets) hScan
    obtain ⟨hn, hc, hv⟩ := selected.sound P U hx hU (hValid _ hs') hsel
    exact ⟨vertices, rfl, ⟨hn, hc, hv, fun t ht => (hOpt.best t ht).trans hd⟩⟩

private theorem outputSize_le (state : Option (List (Fin n)))
    (h : ∀ vs, state = some vs → vs.Nodup) : outputSize state ≤ n := by
  cases ho : state with
  | none => exact Nat.zero_le _
  | some vs =>
    have hlen := Finset.card_le_univ vs.toFinset
    rw [List.toFinset_card_of_nodup (h vs ho), Fintype.card_fin] at hlen
    exact hlen

theorem scan_steps (P : Input n) (U b : Nat) (ts : List (Trial n))
    (hx : Function.Injective fun i => (P.pt i).1) (hU : ChainBound P U)
    (hU0 : 0 < U) (hb : 0 < b) (hlog : 2 * n ≤ 2 ^ b)
    (hValid : ∀ t ∈ ts, t.Valid P) :
    (scan P U ts).steps ≤ (80016 * (n * U * b) + 8 * n + 12) * ts.length + 4 := by
  induction ts with
  | nil => simp [scan]
  | cons t ts ih =>
    have hT := hValid t List.mem_cons_self
    have hTail (m : Trial n) (hm : m ∈ ts) := hValid m (List.mem_cons_of_mem _ hm)
    have hPre : (t.run P U).steps ≤ 80016 * (n * U * b) := by
      cases t with
      | initial p =>
        have hv : (⟨p, none⟩ : PackedCounts.Mark n).Valid P := by simp [PackedCounts.Mark.Valid]
        have h := ShortMark.run_steps_paper P ⟨p, none⟩ U b hx hv hU0 hb hlog
        change (ShortMark.run P ⟨p, none⟩ U).steps ≤ _
        omega
      | finite m => exact ShortMark.runTagged_steps P m U b hx hU hT hU0 hb hlog
    have hl := outputSize_le (t.run P U).out (fun _ h => (t.sound P U hx hU hT h).1)
    have hr : outputSize (scan P U ts).out ≤ n := by
      apply outputSize_le
      intro vs hs
      obtain ⟨u, hu, he⟩ := scan_from P U ts hs
      exact (u.sound P U hx hU (hTail u hu) he).1
    have hRest := ih hTail
    simp only [scan, List.length_cons, Nat.mul_succ]
    omega

theorem testTargets_steps (P : Input n) (U b : Nat) (targets : StartTargets n)
    (hx : Function.Injective fun i => (P.pt i).1) (hU : ChainBound P U)
    (hn : 0 < n) (hU0 : 0 < U) (hb : 0 < b) (hlog : 2 * n ≤ 2 ^ b)
    (hValid : ∀ t ∈ trials targets, t.Valid P) :
    (testTargets P U targets).steps ≤ 80100 * (n * U * b) * (trials targets).length + 12 := by
  have h := scan_steps P U b (trials targets) hx hU hU0 hb hlog hValid
  have hN : n ≤ n * U * b :=
    (Nat.le_mul_of_pos_right n hU0).trans (Nat.le_mul_of_pos_right (n * U) hb)
  have hMass : 0 < n * U * b := Nat.mul_pos (Nat.mul_pos hn hU0) hb
  have hb' : 80016 * (n * U * b) + 8 * n + 12 + 8 ≤ 80100 * (n * U * b) := by omega
  change (scan P U (trials targets)).steps + 8 * (trials targets).length + 8 ≤ _
  calc
    _ ≤ ((80016 * (n * U * b) + 8 * n + 12) * (trials targets).length + 4) +
        8 * (trials targets).length + 8 := by omega
    _ = (80016 * (n * U * b) + 8 * n + 12 + 8) * (trials targets).length + 12 := by ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right _ hb') _

def solve (P : Input n) (select : Bool → StartWindows.WindowSelector n) (sorted : Bool → Array ℝ) :
    Counted (Option (List (Fin n))) :=
  let plan := StartWindows.startDriver P .shortWords select sorted
  let tested := testTargets P plan.out.1 plan.out.2
  ⟨tested.out, plan.steps + tested.steps + 12⟩

theorem solve_verified (P : Input n) (select : Bool → StartWindows.WindowSelector n)
    (S : Bool → Finset ℝ) (cover : ∀ tag, StartWindows.SelectorCovers (inRun P tag) (select tag))
    {s : Finset (Fin n)} (hSize : 3 ≤ s.card)
    (hx : Function.Injective fun i => (P.pt i).1)
    (hRank : ∀ u v, (P.pt u).1 < (P.pt v).1 → u.val < v.val)
    (hSlopes : ∀ tag e, Directions.Rightward (inRun P tag) e → Directions.edgeSlope (inRun P tag) e ∈ S tag)
    (hs : InConvexPosition (pts P s)) (hBest : ∀ t, InConvexPosition (pts P t) → t.card ≤ s.card)
    (hValid : ∀ t ∈ trials (StartWindows.startDriver P .shortWords select
      (fun tag => RayRank.sortedMarks (S tag))).out.2, t.Valid P) :
    ∃ vertices, (solve P select (fun tag => RayRank.sortedMarks (S tag))).out = some vertices ∧
      ConvexLean.Optimal P vertices := by
  obtain ⟨_, _, _, hhit⟩ :=
    StartWindows.startDriver_verified P .shortWords select S cover hSize hx hRank hSlopes hs hBest
  have hU := Estimate.estimate_chainBound P hx
  exact testTargets_optimal P _ _ hx hU hValid hs hSize hBest hhit

theorem solve_steps (P : Input n) (select : Bool → StartWindows.WindowSelector n)
    (sorted : Bool → Array ℝ) (hx : Function.Injective fun i => (P.pt i).1) (hn : 0 < n)
    (hU : 0 < (Estimate.estimate P).out)
    (hValid : ∀ t ∈ trials (StartWindows.startDriver P .shortWords select sorted).out.2, t.Valid P) :
    let plan := StartWindows.startDriver P .shortWords select sorted
    (solve P select sorted).steps ≤ plan.steps +
      80100 * (n * plan.out.1 * StartWindows.wordBits n) * (trials plan.out.2).length + 24 := by
  let plan := StartWindows.startDriver P .shortWords select sorted
  have h := testTargets_steps P plan.out.1 (StartWindows.wordBits n) plan.out.2 hx
    (Estimate.estimate_chainBound P hx) hn hU (StartWindows.wordBits_pos n)
    (StartWindows.wordBits_bound n) hValid
  change plan.steps + (testTargets P plan.out.1 plan.out.2).steps + 12 ≤ plan.steps +
    80100 * (n * plan.out.1 * StartWindows.wordBits n) * (trials plan.out.2).length + 24
  omega

end ConvexLean.ShortStarts
