import ConvexLean.EmptyTriangleDualCut

/-! A complete cut trace gives the ordered dual rows consumed by the sparse
    counter. The stored rows append crossing pairs in reverse order. -/
namespace ConvexLean.EmptyTriangleDualBayGeometry

open EmptyTriangleDualSweep (State Lines setAt get_setAt bayStop emit tick run initialCut sweepRows)
open EmptyTriangleDualRanks (DualRows)

variable {n : Nat} {P : Input n}

theorem Frontier.past_or_future (F : Frontier P) {a b : Fin n} (hne : a ≠ b) :
    F.past a b ∨ F.future a b := by
  have hPos : F.position a ≠ F.position b := fun he => hne (F.positionsDistinct he)
  have hX : (P.pt a).1 ≠ (P.pt b).1 := fun he => hne (F.distinctSlopes he)
  rcases lt_or_gt_of_ne hPos with hAB | hBA <;> rcases lt_or_gt_of_ne hX with hX | hX
  · exact Or.inr (Or.inl ⟨hAB,hX⟩)
  · exact Or.inl (Or.inl ⟨hAB,hX⟩)
  · exact Or.inl (Or.inr ⟨hBA,hX⟩)
  · exact Or.inr (Or.inr ⟨hBA,hX⟩)

structure Frontier.Logged (F : Frontier P) (output : Vector (List (Fin n)) n) : Prop where
  recorded : ∀ a b, b ∈ output.get a ↔ F.past a b
  descending : ∀ a, (output.get a).Pairwise (fun b c => crossing P a c < crossing P a b)

theorem Frontier.Logged.empty {F : Frontier P} (hStart : ∀ a b, ¬ F.past a b) :
    F.Logged (Vector.replicate n []) := by
  have hRow (a : Fin n) : (Vector.replicate n ([] : List (Fin n))).get a = [] := by
    change (Vector.replicate n ([] : List (Fin n)))[a.val] = []
    simp
  refine ⟨?_,?_⟩
  · intro a b
    simp [hRow,hStart]
  · intro a
    simp [hRow]

theorem Frontier.Logged.exchange {F : Frontier P} {output : Vector (List (Fin n)) n} {a b : Fin n}
    (h : F.Logged output) (hReady : F.Ready a b) (hChron : F.chronological) :
    (F.exchange a b).Logged (setAt (setAt output a (b::output.get a)) b (a::output.get b)) := by
  let next := setAt (setAt output a (b::output.get a)) b (a::output.get b)
  have hNe : a ≠ b := fun he => hReady.steeper.ne (congrArg (fun i => (P.pt i).1) he)
  have hAB : F.ahead a b := by have hAdj := hReady.adjacent; change F.position a < F.position b; omega
  have ha : next.get a = b::output.get a := by simp [next,hNe]
  have hb : next.get b = a::output.get b := by simp [next]
  have ho (c : Fin n) (hcA : c ≠ a) (hcB : c ≠ b) : next.get c = output.get c := by simp [next,hcA,hcB]
  refine ⟨?_,?_⟩
  · intro c d
    rw [F.past_exchange hReady.adjacent hReady.steeper]
    change d ∈ next.get c ↔ _
    by_cases hcA : c = a
    · subst c
      rw [ha,List.mem_cons,h.recorded]
      simp [SwappedPair,hNe,or_comm]
    · by_cases hcB : c = b
      · subst c
        rw [hb,List.mem_cons,h.recorded]
        simp [SwappedPair,hNe.symm,or_comm]
      · simp [ho c hcA hcB,h.recorded,SwappedPair,hcA,hcB]
  · intro c
    change (next.get c).Pairwise _
    by_cases hcA : c = a
    · subst c
      rw [ha,List.pairwise_cons]
      exact ⟨fun d hd => hChron a d b ((h.recorded _ _).mp hd) (Or.inl ⟨hAB,hReady.steeper⟩), h.descending a⟩
    · by_cases hcB : c = b
      · subst c
        rw [hb,List.pairwise_cons]
        exact ⟨fun d hd => hChron b d a ((h.recorded _ _).mp hd) (Or.inr ⟨hAB,hReady.steeper⟩), h.descending b⟩
      · rw [ho c hcA hcB]
        exact h.descending c

theorem Frontier.Logged.finished {F : Frontier P} {output : Vector (List (Fin n)) n}
    (h : F.Logged output) (finished : ¬ ∃ a b, F.future a b) : ∃ D : DualRows P,
    ∀ a, D.row a = (output.get a).reverse := by
  refine ⟨⟨fun a => (output.get a).reverse, ?_, ?_⟩, fun _ => rfl⟩
  · intro a b
    rw [List.mem_reverse,h.recorded]
    constructor
    · intro hPast he
      subst b
      rcases hPast with hp | hp <;> exact (Nat.lt_irrefl _) hp.1
    · intro he
      exact (F.past_or_future he.symm).resolve_right (fun hf => finished ⟨a,b,hf⟩)
  · intro a
    exact List.pairwise_reverse.mpr (h.descending a)

structure Frontier.Aligned (F : Frontier P) (order : Array (Fin n)) : Prop where
  size : order.size = n
  read : ∀ a, order[F.position a]? = some a

theorem Frontier.Aligned.read_iff {F : Frontier P} {order : Array (Fin n)} (h : F.Aligned order)
    (i : Nat) (a : Fin n) : order[i]? = some a ↔ F.position a = i := by
  constructor
  · intro he
    have hi : i < n := h.size ▸ (Array.getElem?_eq_some_iff.mp he).1
    let ranked (x : Fin n) : Fin n := ⟨F.position x,F.positionBound x⟩
    have hInj : Function.Injective ranked := fun _ _ h => F.positionsDistinct (congrArg Fin.val h)
    obtain ⟨b,hb⟩ := Finite.surjective_of_injective hInj ⟨i,hi⟩
    have hAt : F.position b = i := congrArg Fin.val hb
    have hSame : a = b := Option.some.inj (he.symm.trans (hAt ▸ h.read b))
    exact (congrArg F.position hSame).trans hAt
  · intro he
    rw [← he]
    exact h.read a

private theorem array_lookup_set {A : Type} (row : Array A) (i j : Nat) (value : A) :
    (row.setIfInBounds i value)[j]? = if j = i ∧ i < row.size then some value else row[j]? := by
  by_cases hBound : j < row.size
  · have hNew : j < (row.setIfInBounds i value).size := by simpa using hBound
    by_cases he : j = i
    · subst j
      rw [Array.getElem?_eq_getElem hNew,Array.getElem_setIfInBounds_self]
      simp [hBound]
    · rw [Array.getElem?_eq_getElem hNew,Array.getElem_setIfInBounds_ne hBound (Ne.symm he),
        ← Array.getElem?_eq_getElem hBound]
      simp [he]
  · have hNew : ¬ j < (row.setIfInBounds i value).size := by simpa using hBound
    rw [Array.getElem?_eq_none (Nat.le_of_not_gt hNew),Array.getElem?_eq_none (Nat.le_of_not_gt hBound)]
    split
    · rename_i h
      exact (hBound (h.1.symm ▸ h.2)).elim
    · rfl

theorem Frontier.Aligned.exchange {F : Frontier P} {order : Array (Fin n)} (h : F.Aligned order)
    {a b : Fin n} {i : Nat} (ha : order[i]? = some a) (hb : order[i+1]? = some b) :
    (F.exchange a b).Aligned ((order.setIfInBounds i b).setIfInBounds (i+1) a) := by
  have hi := (Array.getElem?_eq_some_iff.mp ha).1
  have hj := (Array.getElem?_eq_some_iff.mp hb).1
  have haPos := (h.read_iff i a).mp ha
  have hbPos := (h.read_iff (i+1) b).mp hb
  have hab : a ≠ b := fun he => by subst b; omega
  refine ⟨by simpa using h.size,?_⟩
  intro c
  rw [array_lookup_set]
  by_cases hcA : c = a
  · subst c
    simp [Frontier.exchange,hbPos,hj]
  · by_cases hcB : c = b
    · subst c
      rw [array_lookup_set]
      simp [Frontier.exchange,haPos,hi]
    · have hca : F.position c ≠ i := fun he => hcA (F.positionsDistinct (he.trans haPos.symm))
      have hcb : F.position c ≠ i+1 := fun he => hcB (F.positionsDistinct (he.trans hbPos.symm))
      rw [array_lookup_set]
      simp [Frontier.exchange,Equiv.swap_apply_def,hcA,hcB,hca,hcb,h.read]

theorem Frontier.lowerCandidate_exchange (F : Frontier P) {a b : Fin n}
    (hAdjacent : F.position b = F.position a+1) (hAB : (P.pt a).1 < (P.pt b).1) (c d : Fin n) :
    ((F.exchange a b).ahead d c ∧ (P.pt d).1 < (P.pt c).1) ↔
      (F.ahead d c ∧ (P.pt d).1 < (P.pt c).1) ∧ ¬ (c = b ∧ d = a) := by
  rw [F.upperCandidate_exchange hAdjacent hAB]
  tauto

theorem Frontier.lowerStop_exchange_other {F : Frontier P} {a b c u : Fin n}
    (hReady : F.Ready a b) (hc : c ≠ b) : (F.exchange a b).LowerStop c u ↔ F.LowerStop c u := by
  have hCand (d : Fin n) : ((F.exchange a b).ahead d c ∧ (P.pt d).1 < (P.pt c).1) ↔
      (F.ahead d c ∧ (P.pt d).1 < (P.pt c).1) := by
    rw [F.lowerCandidate_exchange hReady.adjacent hReady.steeper]
    simp [hc]
  constructor
  · intro h
    obtain ⟨hAhead,hShallower⟩ := (hCand u).mp ⟨h.ahead,h.shallower⟩
    refine ⟨hAhead,hShallower,?_⟩
    intro d ha hx
    obtain ⟨ha,hx⟩ := (hCand d).mpr ⟨ha,hx⟩
    exact h.first d ha hx
  · intro h
    obtain ⟨hAhead,hShallower⟩ := (hCand u).mpr ⟨h.ahead,h.shallower⟩
    refine ⟨hAhead,hShallower,?_⟩
    intro d ha hx
    obtain ⟨ha,hx⟩ := (hCand d).mp ⟨ha,hx⟩
    exact h.first d ha hx

theorem Frontier.noLowerStop_exchange_other {F : Frontier P} {a b c : Fin n}
    (hReady : F.Ready a b) (hc : c ≠ b) : (F.exchange a b).noLowerStop c ↔ F.noLowerStop c := by
  have hCand (d : Fin n) : ((F.exchange a b).ahead d c ∧ (P.pt d).1 < (P.pt c).1) ↔
      (F.ahead d c ∧ (P.pt d).1 < (P.pt c).1) := by
    rw [F.lowerCandidate_exchange hReady.adjacent hReady.steeper]
    simp [hc]
  constructor
  · intro h d ha hx
    obtain ⟨ha,hx⟩ := (hCand d).mpr ⟨ha,hx⟩
    exact h d ha hx
  · intro h d ha hx
    obtain ⟨ha,hx⟩ := (hCand d).mp ⟨ha,hx⟩
    exact h d ha hx

private theorem Frontier.ahead_after_exchange (F : Frontier P) {a b : Fin n} {i : Nat}
    (ha : F.position a = i) (hb : F.position b = i+1) (d : Fin n) :
    (F.exchange a b).ahead a d ↔ i+2 ≤ F.position d := by
  have hNe : a ≠ b := fun he => by subst b; omega
  by_cases hdA : d = a
  · subst d; simp [Frontier.ahead,Frontier.exchange,ha,hb]
  · by_cases hdB : d = b
    · subst d; simp [Frontier.ahead,Frontier.exchange,ha,hb]
    · simp [Frontier.ahead,Frontier.exchange,Equiv.swap_apply_def,hdA,hdB,hb]
      omega

private theorem Frontier.ahead_before_exchange (F : Frontier P) {a b : Fin n} {i : Nat}
    (ha : F.position a = i) (hb : F.position b = i+1) (d : Fin n) :
    (F.exchange a b).ahead d b ↔ F.position d < i := by
  have hNe : a ≠ b := fun he => by subst b; omega
  by_cases hdA : d = a
  · subst d; simp [Frontier.ahead,Frontier.exchange,ha,hb]
  · by_cases hdB : d = b
    · subst d; simp [Frontier.ahead,Frontier.exchange,ha,hb]
    · simp [Frontier.ahead,Frontier.exchange,Equiv.swap_apply_def,hdA,hdB,ha]

theorem emit_upper_model (F : Frontier P) (L : Lines n)
    (hSlope : ∀ a b, L.slope a < L.slope b ↔ (P.pt a).1 < (P.pt b).1)
    (hTurn : ∀ a b c, L.leftTurn a b c = true ↔ 0 < orient (P.pt a) (P.pt b) (P.pt c))
    (s : State n) (hAlign : F.Aligned s.order) (hChron : F.chronological) (hUpper : F.upperParentModel s.upper)
    {i : Nat} {a b : Fin n} (ha : s.order[i]? = some a) (hb : s.order[i+1]? = some b)
    (hReady : F.Ready a b) (rest : List Nat) :
    (F.exchange a b).upperParentModel (emit L s i a b rest).out.upper := by
  let F' := F.exchange a b
  let selected := (bayStop L true s.upper a (n+1) s.order[i+2]?).out
  have haPos := (hAlign.read_iff i a).mp ha
  have hbPos := (hAlign.read_iff (i+1) b).mp hb
  intro c
  change (match (setAt s.upper a selected).get c with
    | none => F'.noUpperStop c | some u => F'.UpperStop c u)
  by_cases he : c = a
  · subst c
    rw [get_setAt,ite_eq_left rfl]
    cases hFloor : s.order[i+2]? with
    | none =>
      have hN : n ≤ i+2 := by
        apply le_of_not_gt
        intro hLt
        have hs : i+2 < s.order.size := hAlign.size.symm ▸ hLt
        rw [Array.getElem?_eq_getElem hs] at hFloor
        cases hFloor
      have hs : selected = none := by simp [selected,hFloor,bayStop]
      rw [hs]
      intro d had _
      have hPos := (F.ahead_after_exchange haPos hbPos d).mp had
      have hBound := F.positionBound d
      omega
    | some floor =>
      have hFloorPos := (hAlign.read_iff (i+2) floor).mp hFloor
      have hAhead : F.ahead a floor := by change F.position a < F.position floor; omega
      have hRemaining (d : Fin n) : (floor = d ∨ F.ahead floor d) ↔ F'.ahead a d := by
        rw [F.ahead_after_exchange haPos hbPos]
        constructor
        · rintro (rfl | hfd)
          · omega
          · change F.position floor < F.position d at hfd
            omega
        · intro hi
          rcases hi.eq_or_lt with he | hLt
          · exact Or.inl (F.positionsDistinct (hFloorPos.trans he))
          · exact Or.inr (by change F.position floor < F.position d; omega)
      have hBay : F.BayResult a floor selected := by
        simpa only [selected,hFloor] using bayStop_upper_correct F hChron L hSlope hTurn s.upper hUpper
          a floor hAhead (n+1) (by omega)
      cases hs : selected with
      | none =>
        rw [hs] at hBay
        exact fun d had hx => hBay d ((hRemaining d).mpr had) hx
      | some u =>
        rw [hs] at hBay
        obtain ⟨hu,hx,hFirst⟩ := hBay
        exact ⟨(hRemaining u).mp hu,hx,fun d hd hdx => hFirst d ((hRemaining d).mpr hd) hdx⟩
  · rw [get_setAt,ite_eq_right he]
    have hold := hUpper c
    cases h : s.upper.get c with
    | none =>
      exact (Frontier.noUpperStop_exchange_other hReady he).mpr (by simpa [h] using hold)
    | some u =>
      exact (Frontier.upperStop_exchange_other hReady he).mpr (by simpa [h] using hold)

theorem emit_lower_model (F : Frontier P) (L : Lines n)
    (hSlope : ∀ a b, L.slope a < L.slope b ↔ (P.pt a).1 < (P.pt b).1)
    (hTurn : ∀ a b c, L.leftTurn a b c = true ↔ 0 < orient (P.pt a) (P.pt b) (P.pt c))
    (s : State n) (hAlign : F.Aligned s.order) (hChron : F.chronological) (hLower : F.lowerParentModel s.lower)
    {i : Nat} {a b : Fin n} (ha : s.order[i]? = some a) (hb : s.order[i+1]? = some b)
    (hReady : F.Ready a b) (rest : List Nat) :
    (F.exchange a b).lowerParentModel (emit L s i a b rest).out.lower := by
  let F' := F.exchange a b
  let floor := if i = 0 then none else s.order[i-1]?
  let selected := (bayStop L false s.lower b (n+1) floor).out
  have haPos := (hAlign.read_iff i a).mp ha
  have hbPos := (hAlign.read_iff (i+1) b).mp hb
  intro c
  change (match (setAt s.lower b selected).get c with
    | none => F'.noLowerStop c | some u => F'.LowerStop c u)
  by_cases he : c = b
  · subst c
    rw [get_setAt,ite_eq_left rfl]
    by_cases hi : i = 0
    · have hNo : selected = none := by simp [selected,floor,hi,bayStop]
      rw [hNo]
      intro d hd _
      have hPos := (F.ahead_before_exchange haPos hbPos d).mp hd
      omega
    · have hiLen : i-1 < s.order.size := by
        have h := (Array.getElem?_eq_some_iff.mp ha).1
        omega
      let predecessor := s.order[i-1]'hiLen
      have hp : floor = some predecessor := by
        simp only [floor,ite_eq_right hi,Array.getElem?_eq_getElem hiLen,predecessor]
      have hPos := (hAlign.read_iff (i-1) predecessor).mp (by simpa [floor,hi] using hp)
      have hAhead : F.ahead predecessor b := by change F.position predecessor < F.position b; omega
      have hRemaining (d : Fin n) : (predecessor = d ∨ F.ahead d predecessor) ↔ F'.ahead d b := by
        rw [F.ahead_before_exchange haPos hbPos]
        constructor
        · rintro (rfl | hfd)
          · omega
          · change F.position d < F.position predecessor at hfd
            omega
        · intro hd
          by_cases he : F.position predecessor = F.position d
          · exact Or.inl (F.positionsDistinct he)
          · exact Or.inr (by change F.position d < F.position predecessor; omega)
      have hBay : F.LowerBayResult b predecessor selected := by
        simpa only [selected,hp] using bayStop_lower_correct F hChron L hSlope hTurn s.lower hLower
          b predecessor hAhead (n+1) (Nat.le_trans (Nat.sub_le _ _) (Nat.le_succ _))
      cases hs : selected with
      | none =>
        rw [hs] at hBay
        exact fun d hd hx => hBay d ((hRemaining d).mpr hd) hx
      | some u =>
        rw [hs] at hBay
        obtain ⟨hu,hx,hFirst⟩ := hBay
        exact ⟨(hRemaining u).mp hu,hx,fun d hd hdx => hFirst d ((hRemaining d).mpr hd) hdx⟩
  · rw [get_setAt,ite_eq_right he]
    have hold := hLower c
    cases h : s.lower.get c with
    | none =>
      exact (Frontier.noLowerStop_exchange_other hReady he).mpr (by simpa [h] using hold)
    | some u =>
      exact (Frontier.lowerStop_exchange_other hReady he).mpr (by simpa [h] using hold)

private noncomputable def Frontier.pastPairs (F : Frontier P) : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun e => F.past e.1 e.2 ∧ (P.pt e.1).1 < (P.pt e.2).1

private theorem Frontier.not_past_ready {F : Frontier P} {a b : Fin n} (h : F.Ready a b) : ¬ F.past a b := by
  intro hPast
  rcases hPast with hp | hp
  · exact h.steeper.not_gt hp.2
  · have hAdj := h.adjacent
    have hBefore : F.position b < F.position a := hp.1
    omega

private theorem Frontier.pastPairs_exchange {F : Frontier P} {a b : Fin n} (h : F.Ready a b) :
    (F.exchange a b).pastPairs = insert (a,b) F.pastPairs := by
  classical
  ext ⟨c,d⟩
  simp only [Frontier.pastPairs,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Prod.mk.injEq,
    F.past_exchange h.adjacent h.steeper,SwappedPair]
  constructor
  · rintro ⟨hp,hcd⟩
    rcases hp with hOld | ⟨he1,he2⟩ | ⟨he1,he2⟩
    · exact Or.inr ⟨hOld,hcd⟩
    · exact Or.inl ⟨he1,he2⟩
    · subst c; subst d
      exact (h.steeper.not_gt hcd).elim
  · rintro (⟨rfl,rfl⟩ | ⟨hp,hcd⟩)
    · exact ⟨Or.inr (Or.inl ⟨rfl,rfl⟩),h.steeper⟩
    · exact ⟨Or.inl hp,hcd⟩

structure Frontier.ValidCut (F : Frontier P) (s : State n) : Prop where
  aligned : F.Aligned s.order
  chronology : F.chronological
  upper : F.upperParentModel s.upper
  lower : F.lowerParentModel s.lower
  logged : F.Logged s.output
  readySlots : ∀ a b, F.Ready a b → F.position a ∈ s.pending
  crossingCount : s.crossed = F.pastPairs.card

theorem Frontier.ValidCut.crossingCount_le {F : Frontier P} {s : State n} (h : F.ValidCut s) :
    s.crossed ≤ n*n := by
  rw [h.crossingCount]
  simpa [Fintype.card_prod] using Finset.card_le_univ F.pastPairs

private theorem ready_after_emit {F : Frontier P} {s : State n} (h : F.ValidCut s) (hGP : Projection.GeneralPosition P)
    (L : Lines n) (hSlope : ∀ a b, L.slope a < L.slope b ↔ (P.pt a).1 < (P.pt b).1)
    (hTurn : ∀ a b c, L.leftTurn a b c = true ↔ 0 < orient (P.pt a) (P.pt b) (P.pt c))
    {i : Nat} {a b : Fin n} {rest : List Nat} (ha : s.order[i]? = some a) (hb : s.order[i+1]? = some b)
    (hPending : s.pending = i::rest) (hReady : F.Ready a b)
    (x y : Fin n) (hNewReady : (F.exchange a b).Ready x y) :
    (F.exchange a b).position x ∈ (emit L s i a b rest).out.pending := by
  let F' := F.exchange a b
  let next := (emit L s i a b rest).out
  let j := F'.position x
  have haPos := (h.aligned.read_iff i a).mp ha
  have hbPos := (h.aligned.read_iff (i+1) b).mp hb
  have hxApos : F'.position a = i+1 := by simp [F',Frontier.exchange,hbPos]
  have hxBpos : F'.position b = i := by simp [F',Frontier.exchange,haPos]
  have hYpos : F'.position y = j+1 := hNewReady.adjacent
  change j ∈ next.pending
  by_cases hNear : j = i-1 ∨ j = i ∨ j = i+1
  · by_cases hi : i = 0
    · rcases hNear with h | h | h <;> simp [next,emit,hi,h]
    · rcases hNear with h | h | h <;> simp [next,emit,hi,h]
  · have hxA : x ≠ a := fun he => hNear (Or.inr (Or.inr ((congrArg F'.position he).trans hxApos)))
    have hxB : x ≠ b := fun he => hNear (Or.inr (Or.inl ((congrArg F'.position he).trans hxBpos)))
    have hyA : y ≠ a := by
      intro he
      have hEq := (congrArg F'.position he).trans hxApos
      exact hNear (Or.inr (Or.inl (by omega)))
    have hyB : y ≠ b := by
      intro he
      have hEq := (congrArg F'.position he).trans hxBpos
      exact hNear (Or.inl (by omega))
    have hxPos : F.position x = j := by simp [j,F',Frontier.exchange,Equiv.swap_apply_def,hxA,hxB]
    have hyPos : F.position y = j+1 := by
      rw [← hYpos]
      simp [F',Frontier.exchange,Equiv.swap_apply_def,hyA,hyB]
    have hAdj : F.position y = F.position x+1 := hyPos.trans (by rw [hxPos])
    have hUp := emit_upper_model F L hSlope hTurn s h.aligned h.chronology h.upper ha hb hReady rest
    have hLow := emit_lower_model F L hSlope hTurn s h.aligned h.chronology h.lower ha hb hReady rest
    have hNext := (ready_iff F' L hSlope hTurn hGP next hUp hLow hNewReady.adjacent).mpr hNewReady
    have hRaw : EmptyTriangleDualSweep.ready L s x y = true := by
      simpa [EmptyTriangleDualSweep.ready,EmptyTriangleDualSweep.nextCrossing,next,emit,hxA,hxB,hyA,hyB] using hNext
    have hOld := (ready_iff F L hSlope hTurn hGP s h.upper h.lower hAdj).mp hRaw
    have hJ : j ∈ s.pending := hxPos ▸ h.readySlots x y hOld
    have hRest : j ∈ rest := (List.mem_cons.mp (hPending ▸ hJ)).resolve_left (fun he => hNear (Or.inr (Or.inl he)))
    by_cases hi : i = 0 <;> simp [next,emit,hi,hRest]

theorem emit_valid (F : Frontier P) (L : Lines n) (s : State n) (h : F.ValidCut s)
    (hGP : Projection.GeneralPosition P) (hSlope : ∀ a b, L.slope a < L.slope b ↔ (P.pt a).1 < (P.pt b).1)
    (hTurn : ∀ a b c, L.leftTurn a b c = true ↔ 0 < orient (P.pt a) (P.pt b) (P.pt c))
    {i : Nat} {a b : Fin n} {rest : List Nat} (ha : s.order[i]? = some a) (hb : s.order[i+1]? = some b)
    (hPending : s.pending = i::rest) (hReady : F.Ready a b) :
    (F.exchange a b).ValidCut (emit L s i a b rest).out := by
  refine ⟨h.aligned.exchange ha hb, Frontier.exchange_chronological hReady h.chronology,
    emit_upper_model F L hSlope hTurn s h.aligned h.chronology h.upper ha hb hReady rest,
    emit_lower_model F L hSlope hTurn s h.aligned h.chronology h.lower ha hb hReady rest,
    h.logged.exchange hReady h.chronology, ready_after_emit h hGP L hSlope hTurn ha hb hPending hReady,?_⟩
  classical
  change s.crossed+1 = (F.exchange a b).pastPairs.card
  rw [F.pastPairs_exchange hReady,Finset.card_insert_of_notMem]
  · rw [h.crossingCount]
  · simp only [Frontier.pastPairs,Finset.mem_filter,Finset.mem_univ,true_and]
    exact fun he => Frontier.not_past_ready hReady he.1

private theorem discard_valid {F : Frontier P} {s : State n} (h : F.ValidCut s) {i : Nat} {rest : List Nat}
    (hPending : s.pending = i::rest) (hNo : ∀ a b, F.Ready a b → F.position a ≠ i) :
    F.ValidCut {s with pending := rest} := by
  refine ⟨h.aligned,h.chronology,h.upper,h.lower,h.logged,?_ ,h.crossingCount⟩
  intro a b hReady
  have hMem := h.readySlots a b hReady
  rw [hPending,List.mem_cons] at hMem
  exact hMem.resolve_left (hNo a b hReady)

def credit (s : State n) : Nat := 3*(n*n-s.crossed)+s.pending.length

private theorem discard_credit (s : State n) {i : Nat} {rest : List Nat} (hPending : s.pending = i::rest) :
    credit {s with pending := rest}+1 = credit s := by
  simp [credit,hPending,Nat.add_assoc]

private theorem emit_credit {F : Frontier P} (L : Lines n) (s : State n) (h : F.ValidCut s)
    {i : Nat} {a b : Fin n} {rest : List Nat} (hPending : s.pending = i::rest)
    (hNext : (F.exchange a b).ValidCut (emit L s i a b rest).out) :
    credit (emit L s i a b rest).out+1 ≤ credit s := by
  have hCap := h.crossingCount_le
  have hCapNext := hNext.crossingCount_le
  change s.crossed+1 ≤ n*n at hCapNext
  by_cases hi : i = 0 <;> simp [emit,credit,hi,hPending] <;> omega

theorem tick_valid (F : Frontier P) (L : Lines n) (s : State n) (h : F.ValidCut s)
    (hGP : Projection.GeneralPosition P) (hSlope : ∀ a b, L.slope a < L.slope b ↔ (P.pt a).1 < (P.pt b).1)
    (hTurn : ∀ a b c, L.leftTurn a b c = true ↔ 0 < orient (P.pt a) (P.pt b) (P.pt c)) :
    ∃ next : Frontier P, next.ValidCut (tick L s).out ∧ (s.pending ≠ [] → credit (tick L s).out+1 ≤ credit s) := by
  cases hp : s.pending with
  | nil => exact ⟨F,by simpa [tick,hp] using h,by simp⟩
  | cons i rest =>
    have hReject (hNo : ∀ a b, F.Ready a b → F.position a ≠ i) :
        F.ValidCut {s with pending := rest} ∧
          (s.pending ≠ [] → credit {s with pending := rest}+1 ≤ credit s) :=
      ⟨discard_valid h hp hNo,fun _ => (discard_credit s hp).le⟩
    have hAt (a b : Fin n) (hReady : F.Ready a b) (ha : F.position a = i) :
        s.order[i]? = some a ∧ s.order[i+1]? = some b :=
      ⟨(h.aligned.read_iff i a).mpr ha,
        (h.aligned.read_iff (i+1) b).mpr (hReady.adjacent.trans (by rw [ha]))⟩
    cases ha : s.order[i]? with
    | none =>
      refine ⟨F,?_⟩
      have hNo : ∀ a b, F.Ready a b → F.position a ≠ i := by
        intro a b hr he
        have hBad := ha.symm.trans (hAt a b hr he).1
        cases hBad
      simpa [tick,hp,ha] using hReject hNo
    | some a =>
      cases hb : s.order[i+1]? with
      | none =>
        refine ⟨F,?_⟩
        have hNo : ∀ a b, F.Ready a b → F.position a ≠ i := by
          intro a b hr he
          have hBad := hb.symm.trans (hAt a b hr he).2
          cases hBad
        simpa [tick,hp,ha,hb] using hReject hNo
      | some b =>
        have hAdj : F.position b = F.position a+1 := by
          rw [(h.aligned.read_iff i a).mp ha,(h.aligned.read_iff (i+1) b).mp hb]
        have hReady := ready_iff F L hSlope hTurn hGP s h.upper h.lower hAdj
        by_cases hOn : EmptyTriangleDualSweep.ready L s a b = true
        · have hNext := emit_valid F L s h hGP hSlope hTurn ha hb hp (hReady.mp hOn)
          exact ⟨F.exchange a b, by simpa [tick,hp,ha,hb,hOn] using hNext,
            fun _ => by simpa [tick,hp,ha,hb,hOn] using emit_credit L s h hp hNext⟩
        · refine ⟨F,?_⟩
          have hNo (x y : Fin n) (hr : F.Ready x y) (he : F.position x = i) : False := by
            obtain ⟨hx,hy⟩ := hAt x y hr he
            have hx' := Option.some.inj (hx.symm.trans ha)
            have hy' := Option.some.inj (hy.symm.trans hb)
            subst x; subst y
            exact hOn (hReady.mpr hr)
          simpa [tick,hp,ha,hb,hOn] using hReject hNo

theorem run_valid (F : Frontier P) (L : Lines n) (s : State n) (h : F.ValidCut s)
    (hGP : Projection.GeneralPosition P) (hSlope : ∀ a b, L.slope a < L.slope b ↔ (P.pt a).1 < (P.pt b).1)
    (hTurn : ∀ a b c, L.leftTurn a b c = true ↔ 0 < orient (P.pt a) (P.pt b) (P.pt c)) (fuel : Nat) :
    ∃ next : Frontier P, next.ValidCut (run L fuel s).out ∧
      ((run L fuel s).out.pending ≠ [] → credit (run L fuel s).out+fuel ≤ credit s) := by
  induction fuel generalizing F s with
  | zero => exact ⟨F,h,fun _ => Nat.le_refl _⟩
  | succ fuel ih =>
    by_cases hp : s.pending = []
    · exact ⟨F,by simpa [run,hp] using h, by simp [run,hp]⟩
    · obtain ⟨next,hNext,hBudget⟩ := tick_valid F L s h hGP hSlope hTurn
      obtain ⟨last,hLast,hFuel⟩ := ih next (tick L s).out hNext
      refine ⟨last,by simpa [run,hp] using hLast,?_⟩
      intro hLive
      have hRest := hFuel (by simpa [run,hp] using hLive)
      simp only [run,List.isEmpty_iff,hp,ite_false]
      have hHere := hBudget hp
      omega

theorem Frontier.ValidCut.finished {F : Frontier P} {s : State n} (h : F.ValidCut s)
    (hGP : Projection.GeneralPosition P) (hPending : s.pending = []) : ¬ ∃ a b, F.future a b := by
  intro hFuture
  obtain ⟨a,b,hr⟩ := Frontier.ready_exists h.chronology hGP hFuture
  exact List.not_mem_nil (hPending ▸ h.readySlots a b hr)

theorem sweepRows_certified {L : Lines n} {ordered : List (Fin n)} {F : Frontier P}
    (h : F.ValidCut (initialCut L ordered).out) (hGP : Projection.GeneralPosition P)
    (hSlope : ∀ a b, L.slope a < L.slope b ↔ (P.pt a).1 < (P.pt b).1)
    (hTurn : ∀ a b c, L.leftTurn a b c = true ↔ 0 < orient (P.pt a) (P.pt b) (P.pt c)) :
    ∃ D : DualRows P, ∀ a, D.row a = (sweepRows L ordered).out.get a := by
  let start := (initialCut L ordered).out
  let fuel := 4*(n*n)+n+1
  let last := (run L fuel start).out
  have hStart : credit start = 3*(n*n)+n := by simp [start,initialCut,credit]
  obtain ⟨F',hValid,hFuel⟩ := run_valid F L start h hGP hSlope hTurn fuel
  have hDone : last.pending = [] := by
    by_contra he
    have hUsed := hFuel he
    change credit last+fuel ≤ credit start at hUsed
    rw [hStart] at hUsed
    simp only [fuel] at hUsed
    omega
  obtain ⟨D,hRows⟩ := hValid.logged.finished (hValid.finished hGP hDone)
  refine ⟨D,fun a => ?_⟩
  change D.row a = (last.output.map List.reverse)[a.val]
  rw [Vector.getElem_map]
  exact hRows a

theorem initialCut_valid (F : Frontier P) (L : Lines n) (ordered : List (Fin n))
    (hAlign : F.Aligned (initialCut L ordered).out.order) (hStart : ∀ a b, ¬ F.past a b)
    (hUpper : F.upperParentModel (initialCut L ordered).out.upper)
    (hLower : F.lowerParentModel (initialCut L ordered).out.lower) : F.ValidCut (initialCut L ordered).out := by
  refine ⟨hAlign,fun a b c hp _ => (hStart a b hp).elim,hUpper,hLower,Frontier.Logged.empty hStart,?_ ,?_⟩
  · intro a b _
    change F.position a ∈ (List.range n).reverse
    simp [F.positionBound a]
  · classical
    change 0 = F.pastPairs.card
    simp [Frontier.pastPairs,hStart]

end ConvexLean.EmptyTriangleDualBayGeometry
