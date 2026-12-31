import ConvexLean.EmptyTriangleQueues

namespace ConvexLean.EmptyTriangleQueues

open Cost (Counted)

variable {n : Nat}

def quota (n : Nat) : Nat := 2*(n*n)+2*n+1

def Live (s : State n) : Prop := s.target < n ∧ s.pending ≠ []

theorem run_halted (turn : Fin n → Fin n → Fin n → Bool) (fuel : Nat) (s : State n) (h : ¬ Live s) :
    run turn fuel s = ⟨s,4⟩ := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    by_cases ht : s.target < n
    · have hp : s.pending = [] := by by_contra he; exact h ⟨ht,he⟩
      simp [run,ht,hp]
    · simp [run,ht]

theorem run_steps_multiple (turn : Fin n → Fin n → Fin n → Bool) (fuel : Nat) (s : State n) :
    ∃ used ≤ fuel, (run turn fuel s).steps = 64*used+4 := by
  induction fuel generalizing s with
  | zero => exact ⟨0,Nat.le_refl _,rfl⟩
  | succ fuel ih =>
    by_cases ht : s.target < n
    · cases hp : s.pending with
      | nil => exact ⟨0,Nat.zero_le _,by simp [run,ht,hp]⟩
      | cons i rest =>
        simp only [run,dite_eq_left ht,hp]
        have step (next : State n) : ∃ used ≤ fuel+1, (run turn fuel next).steps+64 = 64*used+4 := by
          obtain ⟨used,hUsed,hWork⟩ := ih next
          exact ⟨used+1,Nat.succ_le_succ hUsed,by omega⟩
        exact step _
    · exact ⟨0,Nat.zero_le _,by simp [run,ht]⟩

theorem run_split (turn : Fin n → Fin n → Fin n → Bool) (fuel extra : Nat) (s : State n) :
    (run turn (fuel+extra) s).out = (run turn extra (run turn fuel s).out).out ∧
      (run turn (fuel+extra) s).steps+4 = (run turn fuel s).steps+(run turn extra (run turn fuel s).out).steps := by
  induction fuel generalizing s with
  | zero => simp [run,Nat.add_comm]
  | succ fuel ih =>
    by_cases ht : s.target < n
    · cases hp : s.pending with
      | nil =>
        have hx : ¬ Live s := fun h => h.2 hp
        rw [run_halted turn _ s hx,run_halted turn _ s hx,run_halted turn _ s hx]
        exact ⟨rfl,rfl⟩
      | cons i rest =>
        rw [Nat.succ_add]
        simp only [run,dite_eq_left ht,hp]
        obtain ⟨he,hs⟩ := ih _
        exact ⟨he,by omega⟩
    · have hx : ¬ Live s := fun h => ht h.1
      rw [run_halted turn _ s hx,run_halted turn _ s hx,run_halted turn _ s hx]
      exact ⟨rfl,rfl⟩

theorem run_full_fuel (turn : Fin n → Fin n → Fin n → Bool) (fuel : Nat) (s : State n)
    (h : Live (run turn fuel s).out) : (run turn fuel s).steps = 64*fuel+4 := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    by_cases ht : s.target < n
    · cases hp : s.pending with
      | nil => simp [run,ht,hp,Live] at h
      | cons i rest =>
        simp only [run,dite_eq_left ht,hp] at h ⊢
        have he := ih _ h
        omega
    · simp [run,ht,Live] at h

def reportsNeeded (turn : Fin n → Fin n → Fin n → Bool) : Nat :=
  ((run turn (quota n) (initial n)).steps-4)/64

theorem reportsNeeded_exact (turn : Fin n → Fin n → Fin n → Bool) :
    (run turn (quota n) (initial n)).steps = 64*reportsNeeded turn+4 := by
  obtain ⟨used,_,he⟩ := run_steps_multiple turn (quota n) (initial n)
  unfold reportsNeeded
  rw [he]
  simp

theorem reportsNeeded_edges (turn : Fin n → Fin n → Fin n → Bool) :
    reportsNeeded turn+mass (initial n) = 2*(report turn).out.edges.length := by
  have he := run_steps_mass turn (quota n) (initial n)
  obtain ⟨ht,hp,_⟩ := report_complete turn
  change n ≤ (run turn (quota n) (initial n)).out.target at ht
  change (run turn (quota n) (initial n)).out.pending = [] at hp
  have hRest : n-((run turn (quota n) (initial n)).out.target+1) = 0 := by omega
  have hMass : mass (run turn (quota n) (initial n)).out = 2*(report turn).out.edges.length := by
    change _ = 2*(run turn (quota n) (initial n)).out.edges.length
    simp [mass,hp,hRest]
  rw [reportsNeeded_exact,hMass] at he
  omega

theorem initial_mass_le (n : Nat) : mass (initial n) ≤ n := by
  have hPending : (initial n).pending.length ≤ 1 := by
    change (if h : 1 < n then ([⟨0,by omega⟩] : List (Fin n)) else []).length ≤ 1
    split <;> simp
  simp only [mass,initial,List.length_nil,Nat.mul_zero,Nat.zero_add] at hPending ⊢
  by_cases hn : n = 0
  · subst n
    decide
  · omega

def tryReports (turn : Fin n → Fin n → Fin n → Bool) (fuel : Nat) : Counted (Option Nat) :=
  let result := run turn (min fuel (quota n)) (initial n)
  let out := if n ≤ result.out.target then some ((result.steps-4)/64) else none
  ⟨out,result.steps+64*n+36⟩

theorem tryReports_exact (turn : Fin n → Fin n → Fin n → Bool) (fuel : Nat) :
    (tryReports turn fuel).out = (if reportsNeeded turn ≤ fuel then some (reportsNeeded turn) else none) ∧
    (tryReports turn fuel).steps = 64*min fuel (reportsNeeded turn)+64*n+40 := by
  let chosen := min fuel (quota n)
  let rest := quota n-chosen
  let prefixRun := run turn chosen (initial n)
  let full := run turn (quota n) (initial n)
  change (if n ≤ prefixRun.out.target then some ((prefixRun.steps-4)/64) else none) =
      (if reportsNeeded turn ≤ fuel then some (reportsNeeded turn) else none) ∧
      prefixRun.steps+64*n+36 = 64*min fuel (reportsNeeded turn)+64*n+40
  have hF : chosen+rest = quota n := by dsimp [rest,chosen]; omega
  obtain ⟨hOut,hWork⟩ := run_split turn chosen rest (initial n)
  rw [hF] at hOut hWork
  have hFull : full.steps = 64*reportsNeeded turn+4 := reportsNeeded_exact turn
  have hDoneFull : n ≤ full.out.target := (report_complete turn).1
  have hUse : prefixRun.steps ≤ 64*chosen+4 := by
    obtain ⟨k,hk,hk'⟩ := run_steps_multiple turn chosen (initial n)
    change prefixRun.steps = _ at hk'
    omega
  by_cases hDone : n ≤ prefixRun.out.target
  · have hStop : ¬ Live prefixRun.out := fun h => hDone.not_gt h.1
    have hTail := run_halted turn rest prefixRun.out hStop
    change full.steps+4 = prefixRun.steps+(run turn rest prefixRun.out).steps at hWork
    rw [hTail,hFull] at hWork
    change 64*reportsNeeded turn+4+4 = prefixRun.steps+4 at hWork
    have hCalc : prefixRun.steps = 64*reportsNeeded turn+4 := by omega
    have hLe : reportsNeeded turn ≤ fuel := by
      have hc : chosen ≤ fuel := Nat.min_le_left ..
      omega
    constructor
    · simp [hDone,hLe,hCalc]
    · rw [hCalc,Nat.min_eq_right hLe]
      omega
  · have hLive : Live prefixRun.out := by
      constructor
      · exact Nat.lt_of_not_ge hDone
      · intro hPending
        have hTail := run_halted turn rest prefixRun.out (fun he => he.2 hPending)
        change full.out = (run turn rest prefixRun.out).out at hOut
        rw [hTail] at hOut
        exact hDone (hOut ▸ hDoneFull)
    have hUse' : prefixRun.steps = 64*chosen+4 := run_full_fuel turn chosen _ hLive
    have hChosenNot : chosen ≠ quota n := by
      intro he
      have hEq : prefixRun = full := by simp [prefixRun,full,he]
      exact hDone (hEq.symm ▸ hDoneFull)
    have hEq : chosen = fuel := by
      rcases le_total fuel (quota n) with he | he
      · exact Nat.min_eq_left he
      · exact (hChosenNot (Nat.min_eq_right he)).elim
    have hRest : 0 < rest := by dsimp [rest]; have hc : chosen ≤ quota n := Nat.min_le_right ..; omega
    have hTail : 68 ≤ (run turn rest prefixRun.out).steps := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hRest)
      rw [hk]
      cases hPending : prefixRun.out.pending with
      | nil => exact (hLive.2 hPending).elim
      | cons i pending =>
        simp only [run,dite_eq_left hLive.1,hPending]
        have hLow (next : State n) : 4 ≤ (run turn k next).steps := by
          obtain ⟨j,_,he⟩ := run_steps_multiple turn k next
          omega
        exact Nat.add_le_add_right (hLow _) 64
    change full.steps+4 = prefixRun.steps+(run turn rest prefixRun.out).steps at hWork
    have hLess : fuel < reportsNeeded turn := by omega
    constructor
    · simp [hDone,hLess.not_ge]
    · rw [hUse',hEq,Nat.min_eq_left hLess.le]
      omega

end ConvexLean.EmptyTriangleQueues
