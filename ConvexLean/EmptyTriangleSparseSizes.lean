import ConvexLean.EmptyTriangleSparseLayer

/-! Iterate the sparse edge recurrence once per requested polygon size.
    The returned totals are stored from the largest requested size to three. -/
namespace ConvexLean.EmptyTriangleSparseLayer

open Cost (Counted)
open EmptyTriangleQueues
open scoped BigOperators

variable {n : Nat}

/-- The remaining vertices of a walk after its first two rightward vertices. -/
def tails (s : State n) (turn : Turn n) : Nat → Fin n → Fin n → List (List (Fin n))
  | 0, _, _ => [[]]
  | k+1, a, b => ((s.outgoing.get b).filter (accepts turn b (a,0))).flatMap fun e =>
      (tails s turn k b e.1).map (e.1 :: ·)

private def countSlots (table : Array Nat) : List (Incidence n) → Counted Nat
  | [] => ⟨0,4⟩
  | e::rest =>
    let tail := countSlots table rest
    ⟨table.getD e.2 0+tail.out,tail.steps+8⟩

private theorem countSlots_ref (table : Array Nat) (es : List (Incidence n)) :
    (countSlots table es).out = (es.map fun e => table.getD e.2 0).sum ∧
      (countSlots table es).steps = 8*es.length+4 := by
  induction es with
  | nil => exact ⟨rfl,rfl⟩
  | cons e rest ih =>
    refine ⟨by simp [countSlots,ih.1],?_⟩
    simp only [countSlots,ih.2,List.length_cons]
    omega

private def countRows (s : State n) (table : Array Nat) : List (Fin n) → Counted Nat
  | [] => ⟨0,4⟩
  | b::rest =>
    let here := countSlots table (s.incoming.get b)
    let later := countRows s table rest
    ⟨here.out+later.out,here.steps+later.steps+8⟩

private theorem countRows_ref (s : State n) (table : Array Nat) (bs : List (Fin n)) :
    (countRows s table bs).out = (bs.map fun b => ((s.incoming.get b).map fun e => table.getD e.2 0).sum).sum ∧
      (countRows s table bs).steps = 8*(bs.map fun b => (s.incoming.get b).length).sum+12*bs.length+4 := by
  induction bs with
  | nil => exact ⟨rfl,rfl⟩
  | cons b rest ih =>
    obtain ⟨hOut,hCost⟩ := countSlots_ref table (s.incoming.get b)
    constructor
    · simp [countRows,hOut,ih.1]
    · simp only [countRows,hCost,ih.2,List.map_cons,List.sum_cons,List.length_cons]
      omega

structure SizeRun where
  last : Array Nat
  totals : List Nat

def sized (s : State n) (turn : Turn n) : Nat → Counted SizeRun
  | 0 =>
    let table := Array.replicate s.nextId 1
    let total := countRows s table (List.finRange n)
    ⟨⟨table,[total.out]⟩,total.steps+16*s.nextId+8*n+12⟩
  | k+1 =>
    let prev := sized s turn k
    let table := layer s turn prev.out.last 0
    let total := countRows s table.out (List.finRange n)
    ⟨⟨table.out,total.out::prev.out.totals⟩,prev.steps+table.steps+total.steps+8⟩

private theorem reported_count_rows_rate (turn : Turn n) (table : Array Nat) :
    let s := (report turn).out
    (countRows s table (List.finRange n)).steps = 8*s.edges.length+12*n+4 := by
  let s := (report turn).out
  have hAll : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by ext; simp
  have h := (countRows_ref s table (List.finRange n)).2
  rw [← List.sum_toFinset _ (List.nodup_finRange n),hAll,List.length_finRange] at h
  rw [show (∑ b : Fin n, (s.incoming.get b).length) = s.edges.length from (report_incidence_volume turn).1] at h
  exact h

theorem reported_sized_rate (turn : Turn n) (h : OrderedTests (report turn).out turn) (k : Nat) :
    let s := (report turn).out
    (sized s turn k).steps ≤ (k+1)*(72*s.edges.length+48*n+24) := by
  let s := (report turn).out
  have hSize : s.nextId = s.edges.length := (report_incidence_ids turn).1
  induction k with
  | zero =>
    change (countRows s (Array.replicate s.nextId 1) (List.finRange n)).steps+16*s.nextId+8*n+12 ≤
      (0+1)*(72*s.edges.length+48*n+24)
    have hCount := reported_count_rows_rate turn (Array.replicate s.nextId 1)
    change (countRows s (Array.replicate s.nextId 1) (List.finRange n)).steps = 8*s.edges.length+12*n+4 at hCount
    rw [hCount,hSize,Nat.zero_add,Nat.one_mul]
    omega
  | succ k ih =>
    let prev := sized s turn k
    let table := layer s turn prev.out.last 0
    have hLayer := reported_layer_rate turn h prev.out.last 0
    have hTotal := reported_count_rows_rate turn table.out
    change prev.steps+table.steps+(countRows s table.out (List.finRange n)).steps+8 ≤
      (k+1+1)*(72*s.edges.length+48*n+24)
    change table.steps ≤ 64*s.edges.length+36*n+12 at hLayer
    change (countRows s table.out (List.finRange n)).steps = 8*s.edges.length+12*n+4 at hTotal
    change prev.steps ≤ (k+1)*(72*s.edges.length+48*n+24) at ih
    rw [hTotal,Nat.add_mul,Nat.one_mul]
    omega

private theorem reported_sized_slot (turn : Turn n) (h : OrderedTests (report turn).out turn) (k : Nat) :
    let s := (report turn).out
    ∀ (b : Fin n) (e : Incidence n), e ∈ s.incoming.get b →
      (sized s turn k).out.last.getD e.2 0 = (tails s turn k e.1 b).length := by
  let s := (report turn).out
  change ∀ (b : Fin n) (e : Incidence n), e ∈ s.incoming.get b →
    (sized s turn k).out.last.getD e.2 0 = (tails s turn k e.1 b).length
  induction k with
  | zero =>
    intro b e he
    obtain ⟨a,id⟩ := e
    have hTrace := (incoming_id_iff turn a b id).mp he
    have hId : id < s.nextId := by
      rw [show s.nextId = s.edges.length from (report_incidence_ids turn).1]
      exact stamp_lt hTrace
    change (Array.replicate s.nextId 1).getD id 0 = 1
    rw [← Array.getElem_eq_getD (h := by simpa using hId)]
    simp
  | succ k ih =>
    intro b e he
    obtain ⟨a,id⟩ := e
    let previous := (sized s turn k).out.last
    change (layer s turn previous 0).out.getD id 0 = (tails s turn (k+1) a b).length
    rw [reported_layer_at turn h previous 0 a b id he]
    unfold rowValue
    simp only [tails,List.length_flatMap,List.length_map,Nat.zero_add]
    congr 1
    apply List.map_congr_left
    intro c hc
    have hcOut := List.mem_of_mem_filter hc
    have hTrace := (outgoing_id_iff turn b c.1 c.2).mp (by simpa using hcOut)
    have hcIn := (incoming_id_iff turn b c.1 c.2).mpr hTrace
    exact ih c.1 (b,c.2) hcIn

theorem reported_sized_total (turn : Turn n) (h : OrderedTests (report turn).out turn) (k d : Nat)
    (hd : d ≤ k) :
    let s := (report turn).out
    (sized s turn k).out.totals[k-d]?.getD 0 =
      ((List.finRange n).map fun b => ((s.incoming.get b).map fun e => (tails s turn d e.1 b).length).sum).sum := by
  let s := (report turn).out
  have hHead (r : Nat) : (sized s turn r).out.totals.head?.getD 0 =
      ((List.finRange n).map fun b => ((s.incoming.get b).map fun e => (tails s turn r e.1 b).length).sum).sum := by
    have hRead : (sized s turn r).out.totals.head?.getD 0 =
        (countRows s (sized s turn r).out.last (List.finRange n)).out := by cases r <;> rfl
    rw [hRead,(countRows_ref s (sized s turn r).out.last (List.finRange n)).1]
    congr 1
    apply List.map_congr_left
    intro b _
    congr 1
    apply List.map_congr_left
    exact reported_sized_slot turn h r b
  induction k generalizing d with
  | zero =>
    have he : d = 0 := by omega
    subst d
    simpa [List.head?_eq_getElem?] using hHead 0
  | succ k ih =>
    by_cases he : d = k+1
    · subst d
      simpa [List.head?_eq_getElem?] using hHead (k+1)
    · have hD : d ≤ k := by omega
      have hIndex : k+1-d = k-d+1 := by omega
      change (sized s turn (k+1)).out.totals[k+1-d]?.getD 0 = _
      rw [hIndex]
      exact ih d hD

/-- All valid continuation words after a fixed pair. Termination uses the
    strict forward guard on every candidate extension. -/
def allTails (s : State n) (turn : Turn n) (a b : Fin n) : List (List (Fin n)) :=
  [] :: ((s.outgoing.get b).filter (accepts turn b (a,0))).attach.flatMap fun e =>
    (allTails s turn b e.val.1).map (e.val.1 :: ·)
termination_by n-b.val
decreasing_by
  have h := (List.mem_filter.mp e.property).2
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  have _hLt : b.val < e.val.1.val := h.1
  have _hUpper := e.val.1.isLt
  omega

private theorem allTails_length (s : State n) (turn : Turn n) (a b : Fin n) :
    (allTails s turn a b).length = 1 +
      (((s.outgoing.get b).filter (accepts turn b (a,0))).map fun e => (allTails s turn b e.1).length).sum := by
  rw [allTails]
  simp only [List.length_cons,List.length_flatMap,List.length_map]
  have hMap := List.attach_map_val (l := (s.outgoing.get b).filter (accepts turn b (a,0)))
    (f := fun e : Incidence n => (allTails s turn b e.1).length)
  rw [hMap,Nat.add_comm]

def backwardRows (s : State n) (turn : Turn n) : List (Fin n) → Array Nat → Counted (Array Nat)
  | [], table => ⟨table,4⟩
  | b::rest, table =>
    let here := row s turn table 1 b table
    let later := backwardRows s turn rest here.out
    ⟨later.out,here.steps+later.steps+8⟩

private theorem backwardRows_rate (s : State n) (turn : Turn n) (h : OrderedTests s turn)
    (bs : List (Fin n)) (table : Array Nat) :
    (backwardRows s turn bs table).steps ≤ 36*(bs.map fun b => (s.incoming.get b).length).sum+
      12*(bs.map fun b => (s.outgoing.get b).length).sum+28*bs.length+4 := by
  induction bs generalizing table with
  | nil => simp [backwardRows]
  | cons b rest ih =>
    let here := row s turn table 1 b table
    have hHere := (row_ref s turn h table 1 b table).2
    have hLater := ih here.out
    change here.steps + (backwardRows s turn rest here.out).steps+8 ≤ _
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add hHere hLater) _) (by omega)

private theorem backwardRows_correct (turn : Turn n) (h : OrderedTests (report turn).out turn)
    (bs : List (Fin n)) (hOrder : bs.Pairwise (· > ·)) (table : Array Nat)
    (hSize : table.size = (report turn).out.nextId)
    (hDone : ∀ b ∉ bs, ∀ e : Incidence n, e ∈ (report turn).out.incoming.get b →
      table.getD e.2 0 = (allTails (report turn).out turn e.1 b).length) :
    ∀ b (e : Incidence n), e ∈ (report turn).out.incoming.get b →
      (backwardRows (report turn).out turn bs table).out.getD e.2 0 = (allTails (report turn).out turn e.1 b).length := by
  let s := (report turn).out
  induction bs generalizing table with
  | nil => exact fun b => hDone b List.not_mem_nil
  | cons b rest ih =>
    let here := (row s turn table 1 b table).out
    obtain ⟨hBefore,hRest⟩ := List.pairwise_cons.mp hOrder
    have hHereSize : here.size = s.nextId := (row_size s turn h table 1 b table).trans hSize
    change ∀ m e, e ∈ s.incoming.get m → (backwardRows s turn rest here).out.getD e.2 0 = _
    apply ih hRest here hHereSize
    intro c hc e he
    obtain ⟨a,id⟩ := e
    have hAccess := reported_row_access turn h table 1 b table hSize a c id he
    change here.getD id 0 = _ at hAccess
    by_cases heq : b = c
    · subst c
      rw [hAccess,ite_eq_left rfl,allTails_length]
      unfold rowValue
      congr 2
      apply List.map_congr_left
      intro outgoing heOut
      have hOut := List.mem_of_mem_filter heOut
      have hp := (List.mem_filter.mp heOut).2
      simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at hp
      have hLater : outgoing.1 ∉ b::rest := by
        intro hm
        rcases List.mem_cons.mp hm with he | he
        · exact hp.1.ne he.symm
        · exact hp.1.not_gt (hBefore _ he)
      have hTrace := (outgoing_id_iff turn b outgoing.1 outgoing.2).mp (by simpa using hOut)
      have hIncoming := (incoming_id_iff turn b outgoing.1 outgoing.2).mpr hTrace
      exact hDone outgoing.1 hLater (b,outgoing.2) hIncoming
    · rw [hAccess,ite_eq_right heq]
      exact hDone c (by simpa [Ne.symm heq] using hc) (a,id) he

def total (s : State n) (turn : Turn n) : Counted Nat :=
  let table := Array.replicate s.nextId 0
  let backward := backwardRows s turn (List.finRange n).reverse table
  let result := countRows s backward.out (List.finRange n)
  ⟨result.out,backward.steps+result.steps+16*s.nextId+16*n+12⟩

theorem reported_total_words (turn : Turn n) (h : OrderedTests (report turn).out turn) :
    let s := (report turn).out
    (total s turn).out =
      ((List.finRange n).map fun b => ((s.incoming.get b).map fun e => (allTails s turn e.1 b).length).sum).sum := by
  let s := (report turn).out
  let table := Array.replicate s.nextId 0
  let bs := (List.finRange n).reverse
  have hOrder : bs.Pairwise (· > ·) := List.pairwise_reverse.mpr (List.pairwise_lt_finRange n)
  have hSize : table.size = s.nextId := by simp [table]
  have hSlot := backwardRows_correct turn h bs hOrder table hSize (by
    intro b hAbsent
    exact (hAbsent (by simp [bs])).elim)
  change (countRows s (backwardRows s turn bs table).out (List.finRange n)).out = _
  rw [(countRows_ref s _ _).1]
  congr 1
  apply List.map_congr_left
  intro b _
  congr 1
  apply List.map_congr_left
  exact hSlot b

theorem reported_total_rate (turn : Turn n) (h : OrderedTests (report turn).out turn) :
    let s := (report turn).out
    (total s turn).steps ≤ 72*s.edges.length+56*n+20 := by
  let s := (report turn).out
  let table := Array.replicate s.nextId 0
  let backward := backwardRows s turn (List.finRange n).reverse table
  have hWork := backwardRows_rate s turn h (List.finRange n).reverse table
  have hAll : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by ext; simp
  rw [List.map_reverse,List.map_reverse,List.sum_reverse,List.sum_reverse,List.length_reverse,
    ← List.sum_toFinset _ (List.nodup_finRange n), ← List.sum_toFinset _ (List.nodup_finRange n), hAll,
    List.length_finRange] at hWork
  rw [(show (∑ b : Fin n, (s.incoming.get b).length) = s.edges.length from (report_incidence_volume turn).1),
    (show (∑ b : Fin n, (s.outgoing.get b).length) = s.edges.length from (report_incidence_volume turn).2)] at hWork
  have hTotal := reported_count_rows_rate turn backward.out
  change (countRows s backward.out (List.finRange n)).steps = 8*s.edges.length+12*n+4 at hTotal
  have hSize : s.nextId = s.edges.length := (report_incidence_ids turn).1
  change backward.steps+(countRows s backward.out (List.finRange n)).steps+16*s.nextId+16*n+12 ≤
    72*s.edges.length+56*n+20
  change backward.steps ≤ _ at hWork
  rw [hTotal,hSize]
  omega

end ConvexLean.EmptyTriangleSparseLayer
