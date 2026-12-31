import ConvexLean.PolygonShortestRelax
import ConvexLean.PolygonShortestExistence

/-! Verify the measured relaxation loop for shortest simple vertex walks. -/
namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

def walkKey (P : Input n) (a : Fin n) (xs : List (Fin n)) : ℝ ×ₗ ℕ :=
  toLex (walkDistance P a xs, xs.length)

structure WalkTableCorrect (P : Input n) (R : Set Point) (target : Fin n) (fuel : ℕ) (table : WalkTable n) : Prop where
  sound (a : Fin n) (w : WalkChoice n) : table[a.val] = some w →
    VertexWalk P R a target w.path ∧ w.key = walkKey P a w.path ∧ w.path.length ≤ fuel
  least (a : Fin n) (xs : List (Fin n)) : VertexWalk P R a target xs → xs.length ≤ fuel →
    ∃ w, table[a.val] = some w ∧ w.key ≤ walkKey P a xs

def initialWalks (target : Fin n) : Counted (WalkTable n) :=
  ⟨Vector.ofFn fun a => if a = target then some ⟨[], 0, 0⟩ else none, 16 * n + 4⟩

theorem initialWalks_correct (target : Fin n) : WalkTableCorrect P R target 0 (initialWalks target).out := by
  constructor
  · intro a w hw
    by_cases he : a = target
    · subst a
      have hw' : (⟨[], 0, 0⟩ : WalkChoice n) = w := by simpa [initialWalks] using hw
      subst w
      exact ⟨.nil _, rfl, le_rfl⟩
    · simp [initialWalks, he] at hw
  · intro a xs feasible hLen
    have he : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hLen)
    subst xs
    cases feasible
    exact ⟨⟨[], 0, 0⟩, by simp [initialWalks], le_rfl⟩

private theorem prepend_le_key (a b : Fin n) (w : WalkChoice n) (xs : List (Fin n))
    (h : w.key ≤ walkKey P b xs) : (w.prepend P a b).key ≤ walkKey P a (b :: xs) := by
  simp only [WalkChoice.key, walkKey, Prod.Lex.toLex_le_toLex] at h ⊢
  simp only [WalkChoice.prepend, walkDistance, List.length_cons]
  rcases h with hLt | ⟨he, hLen⟩
  · exact Or.inl (by linarith only [hLt])
  · exact Or.inr ⟨congrArg (fun x => euclideanDistance (P.pt a) (P.pt b) + x) he, Nat.succ_le_succ hLen⟩

theorem relaxWalks_correct (sight : SightTable P R) (target : Fin n) (fuel : ℕ) (old : WalkTable n)
    (correct : WalkTableCorrect P R target fuel old) : WalkTableCorrect P R target (fuel + 1) (relaxWalks sight old).out := by
  constructor
  · intro a w hw
    have h := relaxWalks_least sight old a
    rw [hw] at h
    rcases h.1 with ha | ⟨b, hb⟩
    · obtain ⟨hWalk, hKey, hLen⟩ := correct.sound a w ha
      exact ⟨hWalk, hKey, hLen.trans (Nat.le_succ _)⟩
    · cases hv : sight.entries[a.val][b.val] with
      | false => simp [extendAt, hv] at hb
      | true =>
        have hb' : old[b.val].map (WalkChoice.prepend P a b) = some w := by simpa [extendAt, hv] using hb
        obtain ⟨last, hLast, rfl⟩ := Option.map_eq_some_iff.mp hb'
        obtain ⟨hWalk, hKey, hLen⟩ := correct.sound b last hLast
        have hEdge := (sight.exactAt a b).mp hv
        have hPair : (last.distance, last.hops) = (walkDistance P b last.path, last.path.length) := congrArg ofLex hKey
        obtain ⟨hd, hh⟩ := Prod.mk.inj hPair
        refine ⟨.cons hEdge hWalk, ?_, Nat.succ_le_succ hLen⟩
        simp [WalkChoice.prepend, WalkChoice.key, walkKey, walkDistance, hd, hh]
  · intro a xs hWalk hLen
    have hCandidate : ∃ candidate, candidate.key ≤ walkKey P a xs ∧
        (old[a.val] = some candidate ∨ ∃ b, extendAt sight old a b = some candidate) := by
      cases hWalk with
      | nil =>
        obtain ⟨w, hw, hKey⟩ := correct.least _ [] (.nil _) (Nat.zero_le _)
        exact ⟨w, hKey, Or.inl hw⟩
      | @cons a b _ tail hEdge hTail =>
        have ht : tail.length ≤ fuel := Nat.le_of_succ_le_succ hLen
        obtain ⟨w, hw, hKey⟩ := correct.least b tail hTail ht
        have hVisible := (sight.exactAt a b).mpr hEdge
        refine ⟨w.prepend P a b, prepend_le_key a b w tail hKey, Or.inr ⟨b, ?_⟩⟩
        simp [extendAt, hVisible, hw]
    obtain ⟨candidate, hKey, hEligible⟩ := hCandidate
    have h := relaxWalks_least sight old a
    cases he : (relaxWalks sight old).out[a.val] with
    | none =>
      rw [he] at h
      exact (h candidate hEligible).elim
    | some best =>
      rw [he] at h
      exact ⟨best, rfl, (h.2 candidate hEligible).trans hKey⟩

def shortestWalkTable (sight : SightTable P R) (target : Fin n) : ℕ → Counted (WalkTable n)
  | 0 => initialWalks target
  | fuel + 1 =>
    let init := shortestWalkTable sight target fuel
    let next := relaxWalks sight init.out
    ⟨next.out, init.steps + next.steps + 8⟩

theorem shortestWalkTable_correct (sight : SightTable P R) (target : Fin n) (fuel : ℕ) :
    WalkTableCorrect P R target fuel (shortestWalkTable sight target fuel).out := by
  induction fuel with
  | zero => exact initialWalks_correct target
  | succ fuel ih => exact relaxWalks_correct sight target fuel _ ih

theorem shortestWalkTable_steps (sight : SightTable P R) (target : Fin n) (fuel : ℕ) :
    (shortestWalkTable sight target fuel).steps = fuel * ((48 * n + 16) * n + 8 * n + 12) + 16 * n + 4 := by
  induction fuel with
  | zero => simp [shortestWalkTable, initialWalks]
  | succ fuel ih =>
    simp only [shortestWalkTable, ih, relaxWalks, Nat.succ_mul]
    omega

end
end ConvexLean.PolygonVisibility.ParentJournal
