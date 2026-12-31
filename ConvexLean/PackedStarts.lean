import ConvexLean.PackedRecovery
import ConvexLean.RunAcceptance
import ConvexLean.StartDriver

/-! Running and joining both packed start batches in the original coordinates. -/

namespace ConvexLean.PackedCounts.PackedStarts

open Cost (Counted)
open StartWindows (inRun)
open ShortMark (restore restore_nodup restore_ccw restore_length restore_toFinset inRun_chainBound)

variable {n : ℕ}

def polygonOK (P : Input n) (vs : List (Fin n)) : Prop :=
  vs.Nodup ∧ CCW P vs ∧ InConvexPosition (pts P vs.toFinset)

def BatchForTag (P : Input n) (tag : Bool) (marks : List (Mark n)) : Option (List (Fin n)) → Prop
  | none => ∀ mark ∈ marks, ∀ s, mark.Accepts (inRun P tag) s → s.card < 3
  | some vs => polygonOK P vs ∧ ∀ mark ∈ marks, ∀ s, mark.Accepts (inRun P tag) s → s.card ≤ vs.length

noncomputable def runOne (P : Input n) (tag : Bool) (marks : List (Mark n)) (U b : ℕ) :
    Counted (Option (List (Fin n))) :=
  if marks.isEmpty then ⟨none, 3⟩
  else
    let found := runBatch (inRun P tag) marks U b
    let answer := found.out.map (fun r => restore tag r.vertices)
    ⟨answer, found.steps + 8 * (answer.map List.length).getD 0 + 7⟩

theorem runOne_correct (P : Input n) (tag : Bool) (marks : List (Mark n)) (U b : ℕ)
    (hx : Function.Injective fun i => (P.pt i).1) (hU : ChainBound P U)
    (hCard : marks.length ≤ n ^ 3) (hb : 0 < b) (hLog : 2 * n ≤ 2 ^ b)
    (hMarks : ∀ mark ∈ marks, mark.Valid (inRun P tag)) :
    BatchForTag P tag marks (runOne P tag marks U b).out := by
  cases marks with
  | nil => simp [runOne, BatchForTag]
  | cons m ms =>
    let all := m :: ms
    have hQ : Function.Injective fun i => ((inRun P tag).pt i).1 := by simpa only [StartWindows.inRun_x] using hx
    have h := runBatch_optimal (inRun P tag) all U b hQ (inRun_chainBound P tag hU)
      (by simp [all]) hCard hb hLog hMarks
    cases he : (runBatch (inRun P tag) all U b).out with
    | none =>
      simpa [runOne, all, he, BatchForTag, BatchOptimal] using h
    | some r =>
      rw [he] at h
      obtain ⟨_, _, hn, hccw, hAcc, hMax⟩ := h
      dsimp only [all] at he
      simp only [runOne, List.isEmpty_cons, Bool.false_eq_true, ite_false, he, Option.map_some, BatchForTag]
      refine ⟨⟨restore_nodup tag hn, restore_ccw P tag hccw, ?_⟩, ?_⟩
      · rw [restore_toFinset]
        exact (StartWindows.inRun_position_iff P tag _).mp hAcc.1
      · intro mark hm s hs
        rw [restore_length]
        exact hMax mark hm s hs

theorem runOne_steps (P : Input n) (tag : Bool) (marks : List (Mark n)) (U b : ℕ)
    (hx : Function.Injective fun i => (P.pt i).1) (hU : ChainBound P U) (hUPos : 0 < U)
    (hCard : marks.length ≤ n ^ 3) (hb : 0 < b) (hLog : 2 * n ≤ 2 ^ b)
    (hMarks : ∀ mark ∈ marks, mark.Valid (inRun P tag)) :
    (runOne P tag marks U b).steps ≤ 160000 * (n ^ 2 * b + U ^ 2 * b * marks.length) + 8 * n + 7 := by
  cases marks with
  | nil => simp [runOne]
  | cons m ms =>
    let all := m :: ms
    have hQ : Function.Injective fun i => ((inRun P tag).pt i).1 := by simpa only [StartWindows.inRun_x] using hx
    have hStep := runBatch_steps_paper (inRun P tag) all U b hQ hUPos (by simp [all]) hCard hb hLog
    have hSound := runBatch_optimal (inRun P tag) all U b hQ (inRun_chainBound P tag hU)
      (by simp [all]) hCard hb hLog hMarks
    have hLen : ((runBatch (inRun P tag) all U b).out.map (fun r => (restore tag r.vertices).length)).getD 0 ≤ n := by
      cases he : (runBatch (inRun P tag) all U b).out with
      | none => simp
      | some r =>
        rw [he] at hSound
        have hCard := r.vertices.toFinset.card_le_univ
        rw [List.toFinset_card_of_nodup hSound.2.2.1, Fintype.card_fin] at hCard
        simpa [restore_length] using hCard
    dsimp only [all] at hLen hStep
    simp only [runOne, List.isEmpty_cons, Bool.false_eq_true, ite_false, Option.map_map, Function.comp_def]
    omega

def better : Option (List (Fin n)) → Option (List (Fin n)) → Option (List (Fin n))
  | none, answer => answer
  | some a, none => some a
  | some a, some b => if a.length ≤ b.length then some b else some a

noncomputable def runBoth (P : Input n) (marks : Bool → List (Mark n)) (U b : ℕ) :
    Counted (Option (List (Fin n))) :=
  let left := runOne P false (marks false) U b
  let right := runOne P true (marks true) U b
  ⟨better left.out right.out, left.steps + right.steps + (left.out.map List.length).getD 0 +
    (right.out.map List.length).getD 0 + 8⟩

def score (answer : Option (List (Fin n))) : ℕ := (answer.map List.length).getD 0

theorem better_spec (a b : Option (List (Fin n))) :
    (better a b = a ∨ better a b = b) ∧ score a ≤ score (better a b) ∧ score b ≤ score (better a b) := by
  cases a with
  | none => simp [better, score]
  | some a =>
    cases b with
    | none => simp [better, score]
    | some b =>
      by_cases h : a.length ≤ b.length
      · simp [better, score, h]
      · simp [better, score, h, (Nat.lt_of_not_ge h).le]

theorem runBoth_optimal (P : Input n) (marks : Bool → List (Mark n)) (U b : ℕ)
    (hx : Function.Injective fun i => (P.pt i).1) (hU : ChainBound P U)
    (hCard : ∀ tag, (marks tag).length ≤ n ^ 3) (hb : 0 < b) (hLog : 2 * n ≤ 2 ^ b)
    (hMarks : ∀ tag mark, mark ∈ marks tag → mark.Valid (inRun P tag))
    {s : Finset (Fin n)} (hSize : 3 ≤ s.card)
    (hBest : ∀ t, InConvexPosition (pts P t) → t.card ≤ s.card)
    (hHit : ∃ tag, ∃ mark ∈ marks tag, mark.Accepts (inRun P tag) s) :
    ∃ vs, (runBoth P marks U b).out = some vs ∧ Optimal P vs := by
  let a := (runOne P false (marks false) U b).out
  let b' := (runOne P true (marks true) U b).out
  let result := better a b'
  have ha := runOne_correct P false (marks false) U b hx hU (hCard false) hb hLog (hMarks false)
  have hbr := runOne_correct P true (marks true) U b hx hU (hCard true) hb hLog (hMarks true)
  have hAt (tag : Bool) (mark : Mark n) (hIn : mark ∈ marks tag) (hAccept : mark.Accepts (inRun P tag) s) :
      s.card ≤ score (runOne P tag (marks tag) U b).out := by
    have hs := runOne_correct P tag (marks tag) U b hx hU (hCard tag) hb hLog (hMarks tag)
    cases he : (runOne P tag (marks tag) U b).out with
    | none => rw [he] at hs; exact ((hs mark hIn s hAccept).not_ge hSize).elim
    | some vs => rw [he] at hs; exact hs.2 mark hIn s hAccept
  have hSize' : s.card ≤ score result := by
    obtain ⟨tag, mark, hIn, hAccept⟩ := hHit
    cases tag with
    | false => exact (hAt false mark hIn hAccept).trans (better_spec a b').2.1
    | true => exact (hAt true mark hIn hAccept).trans (better_spec a b').2.2
  cases he : result with
  | none =>
    have hZero : s.card ≤ 0 := hSize'.trans_eq (congrArg score he)
    exact (by omega : False).elim
  | some vs =>
    refine ⟨vs, he, ?_⟩
    have hPoly : polygonOK P vs := by
      have hChoice := (better_spec a b').1
      change result = a ∨ result = b' at hChoice
      rw [he] at hChoice
      rcases hChoice with h | h
      · change BatchForTag P false (marks false) a at ha
        rw [← h] at ha
        exact ha.1
      · change BatchForTag P true (marks true) b' at hbr
        rw [← h] at hbr
        exact hbr.1
    rw [he] at hSize'
    exact ⟨hPoly.1, hPoly.2.1, hPoly.2.2, fun t ht => (hBest t ht).trans hSize'⟩

theorem runBoth_steps (P : Input n) (marks : Bool → List (Mark n)) (U b : ℕ)
    (hx : Function.Injective fun i => (P.pt i).1) (hU : ChainBound P U) (hUPos : 0 < U)
    (hCard : ∀ tag, (marks tag).length ≤ n ^ 3) (hb : 0 < b) (hLog : 2 * n ≤ 2 ^ b)
    (hMarks : ∀ tag mark, mark ∈ marks tag → mark.Valid (inRun P tag)) :
    (runBoth P marks U b).steps ≤
      320000 * (n ^ 2 * b + U ^ 2 * b * ((marks false).length + (marks true).length)) + 18 * n + 22 := by
  have hFalse := runOne_steps P false (marks false) U b hx hU hUPos (hCard false) hb hLog (hMarks false)
  have hTrue := runOne_steps P true (marks true) U b hx hU hUPos (hCard true) hb hLog (hMarks true)
  have hLen (tag : Bool) : score (runOne P tag (marks tag) U b).out ≤ n := by
    have h := runOne_correct P tag (marks tag) U b hx hU (hCard tag) hb hLog (hMarks tag)
    cases he : (runOne P tag (marks tag) U b).out with
    | none => simp [score]
    | some vs =>
      rw [he] at h
      have hN := vs.toFinset.card_le_univ
      simpa [score, List.toFinset_card_of_nodup h.1.1] using hN
  have hLen1 := hLen false
  have hLen2 := hLen true
  change (runOne P false (marks false) U b).steps + (runOne P true (marks true) U b).steps +
    score (runOne P false (marks false) U b).out + score (runOne P true (marks true) U b).out + 8 ≤ _
  simp only [Nat.mul_add] at hFalse hTrue ⊢
  omega

def targetMarks (targets : StartWindows.StartTargets n) (tag : Bool) : List (Mark n) :=
  match targets with
  | .initial ps => if tag then [] else ps.map fun p => ⟨p, none⟩
  | .finite marks => marks.filterMap fun m => if m.tag = tag then some (ShortMark.finite m.mark) else none

def setupSteps : StartWindows.StartTargets n → ℕ
  | .initial ps => 12 * ps.length + 8
  | .finite rs => 24 * rs.length + 8

theorem target_marks_hit (P : Input n) {s : Finset (Fin n)} (targets : StartWindows.StartTargets n)
    (hTarget : targets.Hits P s) (hs : InConvexPosition (pts P s))
    (hBest : ∀ t, InConvexPosition (pts P t) → t.card ≤ s.card) :
    ∃ tag, ∃ mark ∈ targetMarks targets tag, ∃ t, t.card = s.card ∧ mark.Accepts (inRun P tag) t := by
  cases targets with
  | initial ps =>
    obtain ⟨p, hp, hpS, hpX⟩ := hTarget
    refine ⟨false, ⟨p, none⟩, ?_, s, rfl, ⟨hs, hpS, hpX⟩⟩
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  | finite marks =>
    obtain ⟨r, hr, a, b, lower, upper, hHit, hCh, hOpt⟩ := hTarget
    let vs := StartWindows.boundary a b lower upper
    let Q := inRun P r.tag
    have ha := ShortMark.finite_accepts_hit Q hCh r.mark hHit hOpt.valid
    refine ⟨r.tag, ShortMark.finite r.mark, ?_, vs.toFinset, ?_, ha⟩
    · exact List.mem_filterMap.mpr ⟨r, hr, by simp⟩
    · have hUpper := hBest vs.toFinset ((StartWindows.inRun_position_iff P r.tag _).mp hOpt.valid)
      have hLower := hOpt.best s ((StartWindows.inRun_position_iff P r.tag _).mpr hs)
      rw [List.toFinset_card_of_nodup hOpt.nodup]
      rw [List.toFinset_card_of_nodup hOpt.nodup] at hUpper
      exact le_antisymm hUpper hLower

noncomputable def testTargets (P : Input n) (targets : StartWindows.StartTargets n) (U b : ℕ) :
    Counted (Option (List (Fin n))) :=
  let result := runBoth P (targetMarks targets) U b
  ⟨result.out, setupSteps targets + result.steps⟩

theorem testTargets_optimal (P : Input n) (targets : StartWindows.StartTargets n) (U b : ℕ)
    (hx : Function.Injective fun i => (P.pt i).1) (hU : ChainBound P U)
    (hCard : ∀ tag, (targetMarks targets tag).length ≤ n ^ 3) (hb : 0 < b) (hLog : 2 * n ≤ 2 ^ b)
    (hMarks : ∀ tag mark, mark ∈ targetMarks targets tag → mark.Valid (inRun P tag))
    {s : Finset (Fin n)} (hSize : 3 ≤ s.card) (hTarget : targets.Hits P s)
    (hs : InConvexPosition (pts P s)) (hBest : ∀ t, InConvexPosition (pts P t) → t.card ≤ s.card) :
    ∃ vs, (testTargets P targets U b).out = some vs ∧ Optimal P vs := by
  obtain ⟨tag, mark, hMem, t, hLen, hAccept⟩ := target_marks_hit P targets hTarget hs hBest
  exact runBoth_optimal P (targetMarks targets) U b hx hU hCard hb hLog hMarks
    (hLen.symm ▸ hSize) (fun v hv => hLen.symm ▸ hBest v hv) ⟨tag, mark, hMem, hAccept⟩

def targetCount : StartWindows.StartTargets n → ℕ
  | .initial ps => ps.length
  | .finite rs => rs.length

theorem targetMarks_length_le (targets : StartWindows.StartTargets n) (tag : Bool) :
    (targetMarks targets tag).length ≤ targetCount targets := by
  cases targets with
  | initial ps => cases tag <;> simp [targetMarks, targetCount]
  | finite rs => exact List.length_filterMap_le _ _

theorem testTargets_steps (P : Input n) (targets : StartWindows.StartTargets n) (U b : ℕ)
    (hx : Function.Injective fun i => (P.pt i).1) (hU : ChainBound P U) (hUPos : 0 < U)
    (hCard : ∀ tag, (targetMarks targets tag).length ≤ n ^ 3) (hb : 0 < b) (hLog : 2 * n ≤ 2 ^ b)
    (hMarks : ∀ tag mark, mark ∈ targetMarks targets tag → mark.Valid (inRun P tag)) :
    (testTargets P targets U b).steps ≤
      320000 * (n ^ 2 * b + U ^ 2 * b * (2 * targetCount targets)) + 24 * targetCount targets + 18 * n + 30 := by
  have h := runBoth_steps P (targetMarks targets) U b hx hU hUPos hCard hb hLog hMarks
  have hMarksLen : (targetMarks targets false).length + (targetMarks targets true).length ≤ 2 * targetCount targets := by
    have hl := targetMarks_length_le targets false
    have hr := targetMarks_length_le targets true
    omega
  have hBudget := Nat.mul_le_mul_left 320000
    (Nat.add_le_add_left (Nat.mul_le_mul_left (U ^ 2 * b) hMarksLen) (n ^ 2 * b))
  have hSetup : setupSteps targets ≤ 24 * targetCount targets + 8 := by
    cases targets <;> simp [targetCount, setupSteps] <;> omega
  dsimp only [testTargets]
  omega

noncomputable def solve (P : Input n) (select : Bool → StartWindows.WindowSelector n)
    (sorted : Bool → Array ℝ) : Counted (Option (List (Fin n))) :=
  let starts := StartWindows.startDriver P .packed select sorted
  let result := testTargets P starts.out.2 starts.out.1 (StartWindows.wordBits n)
  ⟨result.out, starts.steps + result.steps + 12⟩

theorem solve_verified (P : Input n) (select : Bool → StartWindows.WindowSelector n) (S : Bool → Finset ℝ)
    (cover : ∀ tag, StartWindows.SelectorCovers (inRun P tag) (select tag))
    (hx : Function.Injective fun i => (P.pt i).1)
    (hRank : ∀ u v, (P.pt u).1 < (P.pt v).1 → u.val < v.val)
    (hSlopes : ∀ tag e, Directions.Rightward (inRun P tag) e → Directions.edgeSlope (inRun P tag) e ∈ S tag)
    (hCard : let targets := (StartWindows.startDriver P .packed select (fun tag => RayRank.sortedMarks (S tag))).out.2
      ∀ tag, (targetMarks targets tag).length ≤ n ^ 3)
    (hReady : let targets := (StartWindows.startDriver P .packed select (fun tag => RayRank.sortedMarks (S tag))).out.2
      ∀ tag m, m ∈ targetMarks targets tag → m.Valid (inRun P tag))
    {s : Finset (Fin n)} (hSize : 3 ≤ s.card) (hs : InConvexPosition (pts P s))
    (hBest : ∀ t, InConvexPosition (pts P t) → t.card ≤ s.card) :
    ∃ vs, (solve P select (fun tag => RayRank.sortedMarks (S tag))).out = some vs ∧ Optimal P vs := by
  have hStarts := StartWindows.startDriver_verified P .packed select S cover hSize hx hRank hSlopes hs hBest
  exact testTargets_optimal P _ _ _ hx (Estimate.estimate_chainBound P hx) hCard
    (StartWindows.wordBits_pos n) (StartWindows.wordBits_bound n) hReady hSize hStarts.2.2.2 hs hBest

theorem solve_steps (P : Input n) (select : Bool → StartWindows.WindowSelector n) (S : Bool → Finset ℝ)
    (hx : Function.Injective fun i => (P.pt i).1)
    (hU : 0 < (Estimate.estimate P).out)
    (hCard : let targets := (StartWindows.startDriver P .packed select (fun tag => RayRank.sortedMarks (S tag))).out.2
      ∀ tag, (targetMarks targets tag).length ≤ n ^ 3)
    (hReady : let targets := (StartWindows.startDriver P .packed select (fun tag => RayRank.sortedMarks (S tag))).out.2
      ∀ tag m, m ∈ targetMarks targets tag → m.Valid (inRun P tag)) :
    let starts := StartWindows.startDriver P .packed select (fun tag => RayRank.sortedMarks (S tag))
    let U := starts.out.1
    let b := StartWindows.wordBits n
    let r := targetCount starts.out.2
    (solve P select (fun tag => RayRank.sortedMarks (S tag))).steps ≤
      starts.steps + 320000 * (n ^ 2 * b + U ^ 2 * b * (2 * r)) + 24 * r + 18 * n + 42 := by
  let starts := StartWindows.startDriver P .packed select (fun tag => RayRank.sortedMarks (S tag))
  have h := testTargets_steps P starts.out.2 starts.out.1 (StartWindows.wordBits n) hx
    (Estimate.estimate_chainBound P hx) hU hCard (StartWindows.wordBits_pos n) (StartWindows.wordBits_bound n) hReady
  dsimp only [solve]
  change starts.steps + (testTargets P starts.out.2 starts.out.1 (StartWindows.wordBits n)).steps + 12 ≤
    starts.steps +
      320000 * (n ^ 2 * StartWindows.wordBits n +
        starts.out.1 ^ 2 * StartWindows.wordBits n * (2 * targetCount starts.out.2)) +
      24 * targetCount starts.out.2 + 18 * n + 42
  omega

end ConvexLean.PackedCounts.PackedStarts
