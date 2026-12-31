import ConvexLean.StatusEvents

/-! The dynamic kinetic-layer driver. Only the sorted activation head and
    the cached adjacent-pair minimum supply event candidates. -/
noncomputable section
namespace ConvexLean.DynamicSweep

open BalancedStatus (Balanced size)
open ChainReplacement (Layer Entry Threshold key get candidate layer step lineAt)
open MeetingTree (Meeting Before After)
open StatusEvents (Status)
open Cost (Counted)

variable {n : Nat}

structure Activation (n : Nat) where
  vertex : Fin n
  time : ℝ

def threshold (t : Layer n) (u : Fin n) : Option ℝ :=
  (get t u).bind fun c => (show Option ℝ from c.last)

/-- Future layers depend on the scores, independently of how tied
    predecessors were chosen in the old layer. -/
def ScoresEqual (a b : Layer n) : Prop := ∀ u, (get a u).map Entry.last = (get b u).map Entry.last

theorem threshold_congr {a b : Layer n} (h : ScoresEqual a b) (u : Fin n) : threshold a u = threshold b u := by
  have hu := h u
  cases ha : get a u <;> cases hb : get b u <;> simp [threshold, ha, hb, Option.bind] at hu ⊢
  exact hu

theorem candidate_congr (P : Input n) (A : Finset (Fin n)) {a b : Layer n} (h : ScoresEqual a b)
    (q u : Fin n) : candidate P A a q u = candidate P A b q u := by
  have hu := h u
  cases ha : get a u <;> cases hb : get b u <;> simp [candidate, ha, hb, Option.bind] at hu ⊢
  rw [hu]

theorem threshold_iff {t : Layer n} {u : Fin n} {time : ℝ} : threshold t u = some time ↔
    ∃ c, get t u = some c ∧ c.last = (time : Threshold) := by
  cases h : get t u with
  | none => simp [threshold, h, Option.bind]
  | some c => simp [threshold, h, Option.bind, WithBot.some] <;> rfl

private def emit (t : Layer n) : List (Fin n) → Counted (List (Activation n))
  | [] => ⟨[], 8⟩
  | u :: us =>
    let rest := emit t us
    let next := threshold t u
    match next with
    | none => ⟨rest.out, rest.steps + 20⟩
    | some time => ⟨⟨u, time⟩ :: rest.out, rest.steps + 20⟩

private theorem emit_membership (t : Layer n) (xs : List (Fin n)) (a : Activation n) :
    a ∈ (emit t xs).out ↔ a.vertex ∈ xs ∧ threshold t a.vertex = some a.time := by
  induction xs with
  | nil => simp [emit]
  | cons u us ih =>
    cases h : threshold t u with
    | none =>
      simp only [emit, h, ih, List.mem_cons]
      constructor
      · exact fun ⟨hu, ht⟩ => ⟨Or.inr hu, ht⟩
      · rintro ⟨rfl | hm, ht⟩
        · rw [h] at ht; cases ht
        · exact ⟨hm, ht⟩
    | some time =>
      simp only [emit, h, ih, List.mem_cons]
      constructor
      · rintro (rfl | ⟨hv, ht⟩)
        · exact ⟨Or.inl rfl, h⟩
        · exact ⟨Or.inr hv, ht⟩
      · rintro ⟨hv | hm, ht⟩
        · have he : a.time = time := Option.some.inj (ht.symm.trans (hv ▸ h))
          left
          cases a
          cases hv
          cases he
          rfl
        · exact Or.inr ⟨hm, ht⟩

private theorem emit_vertices (t : Layer n) (xs : List (Fin n)) :
    List.Sublist ((emit t xs).out.map Activation.vertex) xs := by
  induction xs with
  | nil => exact .slnil
  | cons u us ih =>
    cases h : threshold t u with
    | none => simpa [emit, h] using ih.cons u
    | some time => simpa [emit, h] using ih.cons_cons u

private theorem emit_steps (t : Layer n) (xs : List (Fin n)) : (emit t xs).steps = 20 * xs.length + 8 := by
  induction xs with
  | nil => rfl
  | cons u us ih => cases h : threshold t u <;> simp [emit, h, ih, Nat.mul_succ] <;> omega

private theorem emit_congr {a b : Layer n} (h : ScoresEqual a b) (xs : List (Fin n)) :
    emit a xs = emit b xs := by
  induction xs with
  | nil => rfl
  | cons u us ih => simp only [emit, ih, threshold_congr h u]

private def chronological (a b : Activation n) : Bool := decide (a.time ≤ b.time)

def prepare (t : Layer n) : Counted (List (Activation n)) :=
  let input := emit t (List.finRange n)
  let sorted := Cost.sort chronological 8 input.out
  ⟨sorted.out, 16 * n + input.steps + sorted.steps + 16⟩

theorem prepare_membership (t : Layer n) (a : Activation n) :
    a ∈ (prepare t).out ↔ threshold t a.vertex = some a.time := by
  unfold prepare
  rw [(Cost.sort_perm chronological 8 _).mem_iff, emit_membership]
  simp [List.mem_finRange]

theorem prepare_order (t : Layer n) : (prepare t).out.Pairwise fun a b => a.time ≤ b.time := by
  unfold prepare
  apply List.Pairwise.imp (fun hs => of_decide_eq_true hs)
  apply Cost.sort_pairwise
  · intro a b c hab hbc
    exact decide_eq_true ((of_decide_eq_true hab : a.time ≤ b.time).trans (of_decide_eq_true hbc))
  · intro a b
    rw [Bool.or_eq_true]
    exact (le_total a.time b.time).imp decide_eq_true decide_eq_true

theorem prepare_nodup (t : Layer n) : ((prepare t).out.map Activation.vertex).Nodup := by
  have h := (Cost.sort_perm chronological 8 (emit t (List.finRange n)).out).map Activation.vertex
  exact h.nodup_iff.mpr ((List.nodup_finRange n).sublist (emit_vertices t (List.finRange n)))

theorem prepare_size (t : Layer n) : (prepare t).out.length ≤ n := by
  have hlen := (Cost.sort_perm chronological 8 (emit t (List.finRange n)).out).length_eq
  have hsub := (emit_vertices t (List.finRange n)).length_le
  simpa [prepare, hlen] using hsub

private theorem log_mono {a b : Nat} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases ha : a = 0
  · simp [ha]
  · have hb : b ≠ 0 := by omega
    exact (Nat.le_log2 hb).mpr (((Nat.le_log2 ha).mp le_rfl).trans h)

theorem prepare_steps (t : Layer n) : (prepare t).steps ≤ 260 * (n + 1) * ((n + 1).log2 + 1) := by
  let input := emit t (List.finRange n)
  have hi : input.out.length ≤ n := by simpa [input] using (emit_vertices t (List.finRange n)).length_le
  have hEq : input.steps = 20 * n + 8 := by simpa [input] using emit_steps t (List.finRange n)
  have hSort := Cost.sort_steps_log chronological 8 input.out
  have hN : max 1 input.out.length ≤ n + 1 := by omega
  have hLog := log_mono (show input.out.length ≤ n + 1 by omega)
  have hMain : (Cost.sort chronological 8 input.out).steps ≤
      (104 * ((n + 1).log2 + 2)) * (n + 1) :=
    hSort.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add_right hLog 2)) hN)
  have hScale : 104 * ((n + 1).log2 + 2) ≤ 208 * ((n + 1).log2 + 1) := by omega
  have hBound : (Cost.sort chronological 8 input.out).steps ≤ 208 * ((n + 1) * ((n + 1).log2 + 1)) := by
    refine (hMain.trans (Nat.mul_le_mul_right _ hScale)).trans_eq ?_
    ac_rfl
  have hPlus : 1 ≤ (n + 1).log2 + 1 := by omega
  have hBase := Nat.mul_le_mul_left (n + 1) hPlus
  have hBake := Nat.mul_le_mul_left 52 hBase
  change 16 * n + input.steps + (Cost.sort chronological 8 input.out).steps + 16 ≤ _
  rw [hEq]
  simp only [Nat.mul_assoc, Nat.one_mul] at hBake ⊢
  omega

inductive Phase where
  | meetings
  | activations

structure Clock where
  time : ℝ
  phase : Phase

structure Machine (n : Nat) where
  status : Status n
  pending : List (Activation n)
  clock : Option Clock

inductive Event (n : Nat) where
  | meet (m : Meeting n)
  | activate (a : Activation n)

def Event.time : Event n → ℝ
  | .meet m => m.time
  | .activate a => a.time

/-- Meeting ties have priority, so a line is never active at its own
    activation parameter during the meeting phase. -/
def pick (s : Machine n) : Option (Event n) :=
  match s.status.active.root.next, s.pending with
  | none, [] => none
  | some m, [] => some (.meet m)
  | none, a :: _ => some (.activate a)
  | some m, a :: _ => if m.time ≤ a.time then some (.meet m) else some (.activate a)

def dispatch (P : Input n) (s : Machine n) : Event n → Counted (Machine n)
  | .meet m =>
    let result := StatusEvents.collide P m s.status
    ⟨⟨result.out, s.pending, some ⟨m.time, .meetings⟩⟩, result.steps + 16⟩
  | .activate a =>
    let result := StatusEvents.insertActive P a.time a.vertex s.status.active
    ⟨⟨⟨result.out, s.status.answers⟩, s.pending.tail, some ⟨a.time, .activations⟩⟩, result.steps + 16⟩

def execute (P : Input n) : Nat → Machine n → Counted (Machine n)
  | 0, s => ⟨s, 8⟩
  | fuel + 1, s =>
    match pick s with
    | none => ⟨s, 16⟩
    | some e =>
      let advanced := dispatch P s e
      let rest := execute P fuel advanced.out
      ⟨rest.out, advanced.steps + rest.steps + 24⟩

def initial (pending : List (Activation n)) : Machine n :=
  ⟨⟨.nil, Vector.replicate n none⟩, pending, none⟩

def run (P : Input n) (t : Layer n) : Counted (Layer n) :=
  let activation := prepare t
  let finish := execute P (2 * n + 1) (initial activation.out)
  ⟨finish.out.status.answers, activation.steps + finish.steps + 4 * n + 16⟩

theorem run_congr (P : Input n) {a b : Layer n} (h : ScoresEqual a b) : run P a = run P b := by
  unfold run prepare
  rw [emit_congr h]

theorem pick_meeting {s : Machine n} {m : Meeting n} (h : pick s = some (.meet m)) :
    s.status.active.root.next = some m ∧ ∀ a ∈ s.pending, (s.pending.head? = some a) → m.time ≤ a.time := by
  unfold pick at h
  split at h <;> try cases h
  · exact ⟨by assumption, by simp_all⟩
  · split at h
    · cases h
      exact ⟨by assumption, by simp_all⟩
    · cases h

theorem pick_activation {s : Machine n} {a : Activation n} (h : pick s = some (.activate a)) :
    ∃ rest, s.pending = a :: rest ∧ (a.time : WithTop ℝ) < MeetingTree.timeOf s.status.active.root.next := by
  unfold pick at h
  split at h <;> try cases h
  · exact ⟨_, by assumption, by simp_all [MeetingTree.timeOf]⟩
  · split at h
    · cases h
    · cases h
      exact ⟨_, by assumption, by simp_all [MeetingTree.timeOf]⟩

theorem pick_none {s : Machine n} (h : pick s = none) :
    s.pending = [] ∧ s.status.active.root.next = none := by
  unfold pick at h
  split at h <;> simp_all <;> split at h <;> simp_all

def mass (s : Machine n) : Nat := 2 * s.pending.length + size s.status.active

end ConvexLean.DynamicSweep

namespace ConvexLean.DynamicSweep

open ChainReplacement (Layer)

variable {n : ℕ}

private theorem emit_out (t : Layer n) (xs : List (Fin n)) :
    (emit t xs).out = xs.filterMap (fun q => (threshold t q).map (Activation.mk q)) := by
  induction xs with
  | nil => rfl
  | cons u us ih => cases h : threshold t u <;> simp [emit, h, ih]

/-- The counted preparation sorts exactly the finite activation thresholds. -/
theorem prepare_shape (t : Layer n) :
    let raw := (List.finRange n).filterMap (fun q => (threshold t q).map (Activation.mk q))
    let sorted := Cost.sort (fun a b : Activation n => decide (a.time ≤ b.time)) 8 raw
    (prepare t).out = sorted.out ∧ (prepare t).steps = 36 * n + sorted.steps + 24 := by
  have hOrder : chronological = (fun a b : Activation n => decide (a.time ≤ b.time)) := rfl
  constructor
  · simp only [prepare, emit_out, hOrder]
  · simp only [prepare, emit_out, hOrder, emit_steps, List.length_finRange]
    omega

end ConvexLean.DynamicSweep
