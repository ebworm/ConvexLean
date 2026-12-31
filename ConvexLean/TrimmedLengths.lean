import ConvexLean.DagReverse

/-! The length-expanded suffix mask and forward prefix count.
    Dead expanded states are skipped before forming any sum. -/
namespace ConvexLean.TrimmedLengths

open Cost (Counted)
open DagDP.Indexed (labelCount lengthValue)
open PathRepresentation (Walk)

variable {m cap : ℕ}

abbrev Sheet (α : Type) (m cap : ℕ) := Vector (Vector α (cap+1)) m

def get {α : Type} (T : Sheet α m cap) (u : Fin m) (l : Fin (cap+1)) : α :=
  (T[u.val]'u.isLt)[l.val]'l.isLt

abbrev RowRule (α : Type) (m cap : ℕ) :=
  Fin m → Fin (cap+1) → (Fin m → Fin (cap+1) → α) → α

def fill {α : Type} (D : DagDP.Indexed m) (zero : α) (rule : RowRule α m cap) :
    List (Fin m) → Counted (Sheet α m cap)
  | [] => ⟨Vector.replicate m (Vector.replicate (cap+1) zero),4*(cap+1)*m⟩
  | u :: us =>
    let prev := fill D zero rule us
    let row := Vector.ofFn fun l => rule u l (get prev.out)
    ⟨prev.out.set u.val row u.isLt,prev.steps+(cap+1)*(16+12*(D.successors u).length)⟩

theorem fill_calc {α : Type} (D : DagDP.Indexed m) (zero : α) (rule : RowRule α m cap)
    (order : List (Fin m)) :
    (fill D zero rule order).steps =
      (cap+1)*(4*m+16*order.length+12*(order.map fun u => (D.successors u).length).sum) := by
  induction order with
  | nil => simp [fill]; ac_rfl
  | cons u us ih =>
    simp only [fill,ih,List.length_cons,List.map_cons,List.sum_cons,Nat.mul_add,Nat.mul_succ]
    omega

theorem fill_spec {α : Type} (D : DagDP.Indexed m) (zero : α) (rule : RowRule α m cap)
    (val : Fin m → Fin (cap+1) → α)
    (hRule : ∀ u l old, (∀ v ∈ D.successors u, ∀ r, old v r = val v r) → rule u l old = val u l)
    (order : List (Fin m)) (hOrder : order.Pairwise (· < ·))
    (hClosed : ∀ u ∈ order, ∀ v ∈ D.successors u, v ∈ order) :
    ∀ u ∈ order, ∀ l, get (fill D zero rule order).out u l = val u l := by
  induction order with
  | nil => simp
  | cons a as ih =>
    obtain ⟨hFirst,hTail⟩ := List.pairwise_cons.mp hOrder
    have hRest : ∀ u ∈ as, ∀ v ∈ D.successors u, v ∈ as := by
      intro u hu v hv
      rcases List.mem_cons.mp (hClosed u (List.mem_cons_of_mem a hu) v hv) with he | he
      · subst v
        exact ((hFirst u hu).not_gt (D.advances hv)).elim
      · exact he
    intro u hu l
    let t := (fill D zero rule as).out
    change get (t.set a.val (Vector.ofFn fun r => rule a r (get t)) a.isLt) u l = _
    rcases List.mem_cons.mp hu with rfl | hu
    · simp only [get,Vector.getElem_set_self,Vector.getElem_ofFn]
      apply hRule
      intro v hv r
      have hV := (List.mem_cons.mp (hClosed u List.mem_cons_self v hv)).resolve_left (D.advances hv).ne'
      exact ih hTail hRest v hV r
    · unfold get
      rw [Vector.getElem_set_ne a.isLt u.isLt (fun he => (hFirst u hu).ne (Fin.ext he))]
      exact ih hTail hRest u hu l

def Table (D : DagDP.Indexed m) {α : Type} (zero : α) (rule : RowRule α m cap) :
    Counted (Sheet α m cap) := fill D zero rule (List.finRange m)

theorem Table.steps (D : DagDP.Indexed m) {α : Type} (zero : α) (rule : RowRule α m cap) :
    (Table D zero rule).steps = (cap+1)*(20*m+12*D.arcCount) := by
  rw [Table,fill_calc,List.length_finRange,DagDP.Indexed.arcCount]
  congr 1
  omega

theorem Table.spec (D : DagDP.Indexed m) {α : Type} (zero : α) (rule : RowRule α m cap)
    (val : Fin m → Fin (cap+1) → α)
    (hRule : ∀ u l old, (∀ v ∈ D.successors u, ∀ r, old v r = val v r) → rule u l old = val u l)
    (u : Fin m) (l : Fin (cap+1)) :
    get (Table D zero rule).out u l = val u l :=
  fill_spec D zero rule val hRule (List.finRange m) (List.pairwise_lt_finRange m)
    (fun _ _ v _ => List.mem_finRange v) u (List.mem_finRange u) l

def digit (label : Fin m → Bool) (u : Fin m) : ℕ := if label u then 1 else 0

theorem count_cons (label : Fin m → Bool) (u : Fin m) (xs : List (Fin m)) :
    labelCount label (u :: xs) = digit label u + labelCount label xs := by
  cases he : label u <;> simp [labelCount,digit,he,Nat.add_comm]

theorem count_append (label : Fin m → Bool) (xs ys : List (Fin m)) :
    labelCount label (xs ++ ys) = labelCount label xs + labelCount label ys := by
  simp [labelCount]

/-- The stored length counts the current label. The suffix supplies only
    the labels after the current vertex. -/
def Alive (D : DagDP.Indexed m) (label : Fin m → Bool) (sink u : Fin m) (cap len : ℕ) : Prop :=
  ∃ suffix, Walk D.Arc u sink suffix ∧
    2 ≤ len+labelCount label suffix ∧ len+labelCount label suffix ≤ cap

def liveRule (D : DagDP.Indexed m) (label : Fin m → Bool) (sink : Fin m) : RowRule Bool m cap :=
  fun u l read =>
    if u = sink then decide (2 ≤ l.val)
    else (D.successors u).any fun v =>
      let len := l.val+digit label v
      if hb : len < cap+1 then read v ⟨len,hb⟩ else false

private theorem liveRule_spec (D : DagDP.Indexed m) (label : Fin m → Bool) (sink : Fin m)
    (u : Fin m) (l : Fin (cap+1)) (old : Fin m → Fin (cap+1) → Bool)
    (hOld : ∀ v ∈ D.successors u, ∀ k, old v k = true ↔ Alive D label sink v cap k.val) :
    liveRule D label sink u l old = true ↔ Alive D label sink u cap l.val := by
  unfold liveRule
  by_cases hSink : u = sink
  · subst u
    rw [ite_eq_left rfl,decide_eq_true_eq]
    constructor
    · intro hL
      exact ⟨[],.nil _,by simpa [labelCount] using hL,by simpa [labelCount] using Nat.le_of_lt_succ l.isLt⟩
    · rintro ⟨suffix,hWalk,hMin,_⟩
      have hP := (D.mem_paths sink sink suffix).mpr hWalk
      rw [DagDP.Indexed.paths,ite_eq_left rfl,List.mem_singleton] at hP
      simpa [hP,labelCount] using hMin
  · rw [ite_eq_right hSink,List.any_eq_true]
    constructor
    · rintro ⟨v,hv,he⟩
      by_cases hB : l.val+digit label v < cap+1
      · simp only [dite_eq_left hB] at he
        obtain ⟨xs,hWalk,hLo,hHi⟩ := (hOld v hv ⟨l.val+digit label v,hB⟩).mp he
        exact ⟨v :: xs,.cons hv hWalk,
          by simpa only [count_cons,← Nat.add_assoc] using hLo,
          by simpa only [count_cons,← Nat.add_assoc] using hHi⟩
      · simp [hB] at he
    · rintro ⟨suffix,hWalk,hMin,hMax⟩
      cases hWalk with
      | nil => exact (hSink rfl).elim
      | @cons a v b xs hArc hTail =>
        rw [count_cons,← Nat.add_assoc] at hMin hMax
        have hB : l.val+digit label v < cap+1 := by omega
        exact ⟨v,hArc,by simp only [dite_eq_left hB]; exact
          (hOld v hArc ⟨l.val+digit label v,hB⟩).mpr ⟨xs,hTail,hMin,hMax⟩⟩

def mark (D : DagDP.Indexed m) (label : Fin m → Bool) (sink : Fin m) (cap : ℕ) :
    Counted (Sheet Bool m cap) :=
  Table D false (liveRule D label sink)

theorem mark_spec (D : DagDP.Indexed m) (label : Fin m → Bool) (sink u : Fin m) (l : Fin (cap+1)) :
    get (mark D label sink cap).out u l = true ↔ Alive D label sink u cap l.val := by
  classical
  have h := Table.spec (cap := cap) D false (liveRule D label sink)
    (fun u (l : Fin (cap+1)) => decide (Alive D label sink u cap l.val))
  have hEq (u : Fin m) (l : Fin (cap+1)) (old : Fin m → Fin (cap+1) → Bool)
      (hold : ∀ v ∈ D.successors u, ∀ k, old v k = decide (Alive D label sink v cap k.val)) :
      liveRule D label sink u l old = decide (Alive D label sink u cap l.val) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    apply liveRule_spec
    intro v hv k
    rw [hold v hv k,decide_eq_true_eq]
  change get (Table D false (liveRule D label sink)).out u l = true ↔ _
  rw [h hEq u l,decide_eq_true_eq]

theorem mark_steps (D : DagDP.Indexed m) (label : Fin m → Bool) (sink : Fin m) :
    (mark D label sink cap).steps = (cap+1)*(20*m+12*D.arcCount) :=
  Table.steps D false (liveRule D label sink)

def addends (D : DagDP.Indexed m) (label : Fin m → Bool) (u : Fin m) (l : Fin (cap+1))
    (read : Fin m → Fin (cap+1) → ℕ) : List ℕ :=
  (D.successors u).attach.map fun v => read v.val (DagDP.Indexed.shifted label u l)

def countRule (D : DagDP.Indexed m) (label : Fin m → Bool) (source : Fin m)
    (eligible : Fin m → Fin (cap+1) → Bool) : RowRule ℕ m cap :=
  fun u l read =>
    if !eligible u l then 0
    else if u = source then if l.val = digit label u then 1 else 0
    else if l.val = 0 ∧ label u then 0
    else (addends D label u l read).sum

private theorem live_predecessor (D : DagDP.Indexed m) (label : Fin m → Bool) (target : Fin m)
    {u v : Fin m} {l : Fin (cap+1)}
    (hL : Alive D label target u.rev cap l.val) (he : D.transpose.out.Arc u v)
    (hEnough : ¬ (l.val = 0 ∧ (label ∘ Fin.rev) u)) :
    Alive D label target v.rev cap (DagDP.Indexed.shifted (label ∘ Fin.rev) u l).val := by
  have hArc : D.Arc v.rev u.rev := (D.transpose_arc v.rev u.rev).mp (by simpa using he)
  obtain ⟨suffix,hWalk,hLo,hHi⟩ := hL
  have hDigit : digit label u.rev ≤ l.val := by
    by_cases h0 : l.val = 0
    · by_cases ht : label u.rev = true
      · exact (hEnough ⟨h0,ht⟩).elim
      · simp only [digit,Bool.eq_false_of_not_eq_true ht,Bool.false_eq_true,ite_false,Nat.zero_le]
    · have hOne : 1 ≤ l.val := Nat.pos_of_ne_zero h0
      unfold digit
      split <;> omega
  refine ⟨u.rev :: suffix,.cons hArc hWalk,?_,?_⟩
  all_goals
    simp only [DagDP.Indexed.shifted,Function.comp_apply,count_cons]
  · change 2 ≤ l.val-(digit label u.rev) + (digit label u.rev + labelCount label suffix)
    omega
  · change l.val-(digit label u.rev) + (digit label u.rev + labelCount label suffix) ≤ cap
    omega

def pruned (D : DagDP.Indexed m) (label : Fin m → Bool) (source target : Fin m) (cap : ℕ) :
    Counted (Sheet ℕ m cap) :=
  let live := mark D label target cap
  let incoming := D.transpose
  let counted := Table incoming.out 0 (countRule incoming.out (label ∘ Fin.rev) source.rev
    (fun u l => get live.out u.rev l))
  ⟨counted.out,live.steps+incoming.steps+counted.steps+8⟩

private theorem pruned_rule (D : DagDP.Indexed m) (label : Fin m → Bool) (source target : Fin m)
    (u : Fin m) (l : Fin (cap+1)) (old : Fin m → Fin (cap+1) → ℕ)
    (hOld : ∀ v ∈ D.transpose.out.successors u, ∀ r,
      old v r = if get (mark D label target cap).out v.rev r then
        D.transpose.out.lengthValue (label ∘ Fin.rev) source.rev v r.val else 0) :
    countRule D.transpose.out (label ∘ Fin.rev) source.rev
      (fun v r => get (mark D label target cap).out v.rev r) u l old =
      if get (mark D label target cap).out u.rev l then
        D.transpose.out.lengthValue (label ∘ Fin.rev) source.rev u l.val else 0 := by
  cases hAlive : get (mark D label target cap).out u.rev l with
  | false => simp [countRule,hAlive]
  | true =>
    have hAlive' := (mark_spec D label target u.rev l).mp hAlive
    simp only [countRule,hAlive,Bool.not_true,Bool.false_eq_true,ite_false,ite_true]
    rw [lengthValue]
    by_cases hs : u = source.rev
    · simp [hs,digit]
    · simp only [ite_eq_right hs]
      by_cases hZero : l.val = 0 ∧ (label ∘ Fin.rev) u
      · simp only [ite_eq_left hZero]
      · simp only [ite_eq_right hZero, addends]
        apply congrArg List.sum
        apply List.map_congr_left
        intro v _
        have hw := live_predecessor D label target hAlive' v.property hZero
        have hm := (mark_spec D label target v.val.rev (DagDP.Indexed.shifted (label ∘ Fin.rev) u l)).mpr hw
        have hVal := hOld v.val v.property (DagDP.Indexed.shifted (label ∘ Fin.rev) u l)
        rw [hm,ite_eq_left rfl] at hVal
        exact hVal

theorem pruned_reverse_spec (D : DagDP.Indexed m) (label : Fin m → Bool) (source target u : Fin m)
    (l : Fin (cap+1)) :
    get (pruned D label source target cap).out u l =
      if get (mark D label target cap).out u.rev l then
        D.transpose.out.lengthValue (label ∘ Fin.rev) source.rev u l.val else 0 := by
  unfold pruned
  rw [Table.spec (val := fun v r => if get (mark D label target cap).out v.rev r then
    D.transpose.out.lengthValue (label ∘ Fin.rev) source.rev v r.val else 0)
    (hRule := pruned_rule D label source target)]

theorem pruned_spec (D : DagDP.Indexed m) (label : Fin m → Bool) (source target u : Fin m)
    (l : Fin (cap+1)) :
    get (pruned D label source target cap).out u.rev l =
      if get (mark D label target cap).out u l then D.lengthValue label u source l.val else 0 := by
  rw [pruned_reverse_spec]
  rw [Fin.rev_rev,D.transpose_lengthValue]

theorem addends_sum (D : DagDP.Indexed m) (label : Fin m → Bool) (source target u : Fin m)
    (l : Fin (cap+1)) (hLive : get (mark D label target cap).out u.rev l = true)
    (hSource : u ≠ source.rev) (hEnough : ¬ (l.val = 0 ∧ (label ∘ Fin.rev) u)) :
    (addends D.transpose.out (label ∘ Fin.rev) u l (get (pruned D label source target cap).out)).sum =
      get (pruned D label source target cap).out u l := by
  have h := pruned_rule D label source target u l (get (pruned D label source target cap).out)
    (fun v _ r => pruned_reverse_spec D label source target v r)
  simpa only [countRule,hLive,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,
    ite_eq_right hSource,ite_eq_right hEnough,pruned_reverse_spec] using h

theorem addends_from_tail (D : DagDP.Indexed m) (label : Fin m → Bool) (source target u : Fin m)
    (l : Fin (cap+1)) (head tail : List (Fin m))
    (hNodes : List.finRange m = head ++ u :: tail) :
    let E := D.transpose.out
    let rule := countRule E (label ∘ Fin.rev) source.rev
      (fun v r => get (mark D label target cap).out v.rev r)
    addends E (label ∘ Fin.rev) u l (get (fill E 0 rule tail).out) =
      addends E (label ∘ Fin.rev) u l (get (pruned D label source target cap).out) := by
  dsimp only
  let E := D.transpose.out
  have hOrder : (head ++ u :: tail).Pairwise (· < ·) :=
    hNodes ▸ List.pairwise_lt_finRange m
  obtain ⟨_,hRest,hFront⟩ := List.pairwise_append.mp hOrder
  obtain ⟨hFirst,hTail⟩ := List.pairwise_cons.mp hRest
  have hLater (v : Fin m) (hv : v ∈ u :: tail) (w : Fin m) (hw : w ∈ E.successors v) : w ∈ tail := by
    have hMem : w ∈ List.finRange m := List.mem_finRange w
    rw [hNodes] at hMem
    rcases List.mem_append.mp hMem with hh | hh
    · exact ((hFront w hh v hv).not_gt (E.advances hw)).elim
    · rcases List.mem_cons.mp hh with he | ht
      · subst w
        rcases List.mem_cons.mp hv with rfl | ht
        · exact (lt_irrefl _ (E.advances hw)).elim
        · exact ((hFirst v ht).not_gt (E.advances hw)).elim
      · exact ht
  have hClosed (v : Fin m) (hv : v ∈ tail) (w : Fin m) (hw : w ∈ E.successors v) : w ∈ tail :=
    hLater v (List.mem_cons_of_mem u hv) w hw
  unfold addends
  apply List.map_congr_left
  intro v _
  have hV := hLater u List.mem_cons_self v.val v.property
  rw [fill_spec E 0 _ _ (pruned_rule D label source target) tail hTail hClosed _ hV]
  exact (pruned_reverse_spec D label source target v.val _).symm

theorem pruned_steps (D : DagDP.Indexed m) (label : Fin m → Bool) (source target : Fin m) :
    (pruned D label source target cap).steps =
      2*((cap+1)*(20*m+12*D.arcCount))+16*D.arcCount+20*m+20 := by
  simp only [pruned,mark_steps,D.transpose_steps,Table.steps,D.transpose_arcCount]
  omega

end ConvexLean.TrimmedLengths
