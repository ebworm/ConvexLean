import ConvexLean.EmptyTriangleDualArrangement

/-! Build a certified leftmost topological cut from a slope-sorted list. -/
namespace ConvexLean.EmptyTriangleDualBayGeometry

open EmptyTriangleDualSweep (Lines State initialCut setAt get_setAt replaceContact)
open EmptyTriangleDualHorizon (MinimumStops initialUpper initialLower)
open RaySearch (Terrain)

variable {n : Nat} {P : Input n}

private theorem nodup_of_slopeOrder {xs : List (Fin n)}
    (h : xs.Pairwise fun a b => (P.pt a).1 < (P.pt b).1) : xs.Nodup :=
  h.imp fun h he => h.ne (congrArg (fun i => (P.pt i).1) he)

def leftmostFrontier (P : Input n) (xs : List (Fin n)) (hSorted : xs.Pairwise fun a b => (P.pt a).1 < (P.pt b).1)
    (hComplete : ∀ a, a ∈ xs) (hx : Function.Injective fun i => (P.pt i).1) : Frontier P := by
  classical
  let pos (a : Fin n) := xs.idxOf a
  have hLen : xs.length = n := by
    have hAll : xs.toFinset = (Finset.univ : Finset (Fin n)) := by ext a; simp [hComplete a]
    rw [← List.toFinset_card_of_nodup (nodup_of_slopeOrder hSorted),hAll,Finset.card_univ,Fintype.card_fin]
  refine ⟨pos, ?_, fun a => hLen ▸ List.idxOf_lt_length_of_mem (hComplete a), hx⟩
  intro a b he
  have ha := List.idxOf_lt_length_of_mem (hComplete a)
  have hb := List.idxOf_lt_length_of_mem (hComplete b)
  have hA : xs[pos a]? = some a := List.getElem?_eq_some_iff.mpr ⟨ha,by simp [pos]⟩
  have hB : xs[pos b]? = some b := List.getElem?_eq_some_iff.mpr ⟨hb,by simp [pos]⟩
  exact Option.some.inj (hA.symm.trans ((congrArg (fun i => xs[i]?) he).trans hB))

private theorem leftmost_aligned (xs : List (Fin n)) (hSorted : xs.Pairwise fun a b => (P.pt a).1 < (P.pt b).1)
    (hComplete : ∀ a, a ∈ xs) (hx : Function.Injective fun i => (P.pt i).1) :
    (leftmostFrontier P xs hSorted hComplete hx).Aligned xs.toArray := by
  classical
  have hAll : xs.toFinset = (Finset.univ : Finset (Fin n)) := by ext a; simp [hComplete a]
  have hLen : xs.length = n := by
    rw [← List.toFinset_card_of_nodup (nodup_of_slopeOrder hSorted),hAll,Finset.card_univ,Fintype.card_fin]
  refine ⟨by simpa using hLen,?_⟩
  intro a
  have ha := List.idxOf_lt_length_of_mem (hComplete a)
  change xs.toArray[xs.idxOf a]? = some a
  have hs : xs.idxOf a < xs.toArray.size := by simpa using ha
  rw [Array.getElem?_eq_getElem hs,List.getElem_toArray]
  simp

private theorem leftmost_ahead (xs : List (Fin n)) (hSorted : xs.Pairwise fun a b => (P.pt a).1 < (P.pt b).1)
    (hComplete : ∀ a, a ∈ xs) (hx : Function.Injective fun i => (P.pt i).1) (a b : Fin n) :
    (leftmostFrontier P xs hSorted hComplete hx).ahead a b ↔ (P.pt a).1 < (P.pt b).1 := by
  classical
  let F := leftmostFrontier P xs hSorted hComplete hx
  have ha := List.idxOf_lt_length_of_mem (hComplete a)
  have hb := List.idxOf_lt_length_of_mem (hComplete b)
  have hForward (a b : Fin n) (h : F.ahead a b) : (P.pt a).1 < (P.pt b).1 := by
    have hai := List.idxOf_lt_length_of_mem (hComplete a)
    have hbi := List.idxOf_lt_length_of_mem (hComplete b)
    have hr := List.pairwise_iff_getElem.mp hSorted (xs.idxOf a) (xs.idxOf b) hai hbi h
    simpa [hai,hbi] using hr
  refine ⟨hForward a b,fun he => ?_⟩
  by_cases hh : F.ahead a b
  · exact hh
  · apply False.elim
    have hLe : F.position b ≤ F.position a := Nat.le_of_not_gt hh
    rcases hLe.eq_or_lt with hh | hh
    · have heq := F.positionsDistinct hh.symm
      subst b
      exact (lt_irrefl _) he
    · exact he.not_gt (hForward b a hh)

private theorem minStops_labels {pts : Fin n → Point} {xs : List (Fin n)}
    {contacts : EmptyTriangleDualHorizon.Contacts (Fin n)} (h : MinimumStops pts xs contacts) :
    contacts.map Prod.fst = xs := by
  induction h with
  | nil => rfl
  | stop _ _ ih => simp [ih]
  | hit _ _ _ ih => simp [ih]

private def StopSpec (pts : Fin n → Point) (a : Fin n) (after : List (Fin n)) : Option (Fin n) → Prop
  | none => after = []
  | some b => b ∈ after ∧ ∀ c ∈ after, slope (pts a) (pts b) ≤ slope (pts a) (pts c)

private theorem minStops_at_split {pts : Fin n → Point} {xs : List (Fin n)}
    {contacts : EmptyTriangleDualHorizon.Contacts (Fin n)} (h : MinimumStops pts xs contacts)
    (before after : List (Fin n)) {a : Fin n} (hSplit : xs = before++a::after) :
    ∃ b, (a,b) ∈ contacts ∧ StopSpec pts a after b := by
  induction before generalizing xs contacts with
  | nil =>
    simp only [List.nil_append] at hSplit
    subst xs
    cases h with
    | stop hNil _ => exact ⟨none,List.mem_cons_self,hNil⟩
    | hit hb hFirst _ => exact ⟨some _,List.mem_cons_self,hb,hFirst⟩
  | cons x before ih =>
    simp only [List.cons_append] at hSplit
    subst xs
    cases h with
    | stop hNil hTail =>
      obtain ⟨b,hb,hStop⟩ := ih hTail rfl
      exact ⟨b,List.mem_cons_of_mem _ hb,hStop⟩
    | hit _ _ hTail =>
      obtain ⟨b,hb,hStop⟩ := ih hTail rfl
      exact ⟨b,List.mem_cons_of_mem _ hb,hStop⟩

private theorem replaceContact_keeps (rows : EmptyTriangleDualHorizon.Contacts (Fin n))
    (table : EmptyTriangleDualSweep.Parents n) (a : Fin n) (hAway : a ∉ rows.map Prod.fst) :
    (replaceContact rows table).get a = table.get a := by
  induction rows generalizing table with
  | nil => rfl
  | cons r rows ih =>
    have hNe : a ≠ r.1 := fun he => hAway (by simp [he])
    have hAway' : a ∉ rows.map Prod.fst := fun he => hAway (List.mem_cons_of_mem _ he)
    change (replaceContact rows (setAt table r.1 r.2)).get a = table.get a
    rw [ih _ hAway',get_setAt,ite_eq_right hNe]

private theorem replaceContact_reads (rows : EmptyTriangleDualHorizon.Contacts (Fin n))
    (table : EmptyTriangleDualSweep.Parents n) {a : Fin n} {b : Option (Fin n)}
    (hNd : (rows.map Prod.fst).Nodup) (hMem : (a,b) ∈ rows) : (replaceContact rows table).get a = b := by
  induction rows generalizing table with
  | nil => exact (List.not_mem_nil hMem).elim
  | cons r rows ih =>
    have hNd' := List.nodup_cons.mp hNd
    rcases List.mem_cons.mp hMem with he | he
    · subst r
      change (replaceContact rows (setAt table a b)).get a = b
      rw [replaceContact_keeps rows _ a hNd'.1,get_setAt,ite_eq_left rfl]
    · exact ih _ hNd'.2 he

private theorem mem_drop_iff_pos {xs : List (Fin n)} (hNd : xs.Nodup)
    {a d : Fin n} (ha : a ∈ xs) (hd : d ∈ xs) :
    d ∈ xs.drop (xs.idxOf a+1) ↔ xs.idxOf a < xs.idxOf d := by
  have haLt := List.idxOf_lt_length_of_mem ha
  have hdLt := List.idxOf_lt_length_of_mem hd
  constructor
  · intro he
    obtain ⟨j,hj,hjD⟩ := List.mem_iff_getElem.mp he
    have hBound : xs.idxOf a+1+j < xs.length := by simp only [List.length_drop] at hj; omega
    have hRead : xs[xs.idxOf a+1+j]'hBound = d := by simpa only [List.getElem_drop] using hjD
    have hRank := hNd.idxOf_getElem (xs.idxOf a+1+j) hBound
    rw [hRead] at hRank
    omega
  · intro he
    let j := xs.idxOf d-(xs.idxOf a+1)
    have hj : j < (xs.drop (xs.idxOf a+1)).length := by simp only [List.length_drop,j]; omega
    refine List.mem_iff_getElem.mpr ⟨j,hj,?_⟩
    rw [List.getElem_drop]
    have hEq : xs.idxOf a+1+j = xs.idxOf d := by dsimp [j]; omega
    simp [hEq]

private theorem stops_at_index {pts : Fin n → Point} {xs : List (Fin n)}
    {contacts : EmptyTriangleDualHorizon.Contacts (Fin n)} (h : MinimumStops pts xs contacts)
    (table : EmptyTriangleDualSweep.Parents n) (hNd : xs.Nodup) {a : Fin n} (ha : a ∈ xs) :
    StopSpec pts a (xs.drop (xs.idxOf a+1)) ((replaceContact contacts table).get a) := by
  have hA := List.idxOf_lt_length_of_mem ha
  have hSplit : xs = xs.take (xs.idxOf a)++a::xs.drop (xs.idxOf a+1) := by
    calc
      xs = xs.take (xs.idxOf a)++xs.drop (xs.idxOf a) := (List.take_append_drop _ _).symm
      _ = _ := by rw [List.drop_eq_getElem_cons hA]; simp
  obtain ⟨b,hb,hStop⟩ := minStops_at_split h _ _ hSplit
  have hKeys := minStops_labels h
  have hNd' : (contacts.map Prod.fst).Nodup := by rw [hKeys]; exact hNd
  rw [replaceContact_reads contacts table hNd' hb]
  exact hStop

private theorem reverse_position {xs : List (Fin n)} (hNd : xs.Nodup) {a : Fin n} (ha : a ∈ xs) :
    xs.reverse.idxOf a = xs.length-1-xs.idxOf a := by
  have hPos := List.idxOf_lt_length_of_mem ha
  let i := xs.length-1-xs.idxOf a
  have hi : i < xs.reverse.length := by simp only [List.length_reverse,i]; omega
  have he : xs.length-1-i = xs.idxOf a := by dsimp [i]; omega
  have hRead : xs.reverse[i]'hi = a := by rw [List.getElem_reverse]; simp [he]
  exact (congrArg (fun q => xs.reverse.idxOf q) hRead).symm.trans
    ((List.nodup_reverse.mpr hNd).idxOf_getElem i hi)

private theorem initial_lower_rows (L : Lines n) (ordered : List (Fin n)) :
    (initialCut L ordered).out.lower = replaceContact (initialLower L.leftTurn ordered).out.2 (Vector.replicate n none) := by
  change replaceContact ((initialLower L.leftTurn ordered).out.2.map
      (fun (a,b) => (OrderDual.ofDual a,b.map OrderDual.ofDual))) (Vector.replicate n none) = _
  congr 1
  have he : (fun e : (Fin n)ᵒᵈ × Option ((Fin n)ᵒᵈ) => (OrderDual.ofDual e.1,e.2.map OrderDual.ofDual)) = id := by
    funext x
    obtain ⟨a,b⟩ := x
    cases b <;> rfl
  exact (congrArg (fun f => (initialLower L.leftTurn ordered).out.2.map f) he).trans (List.map_id _)

theorem leftmost_valid (L : Lines n) (ordered : List (Fin n))
    (hSorted : ordered.Pairwise fun a b => (P.pt a).1 < (P.pt b).1)
    (hComplete : ∀ a, a ∈ ordered) (hx : Function.Injective fun i => (P.pt i).1)
    (hTurn : ∀ a b c, L.leftTurn a b c = true ↔ 0 < orient (P.pt a) (P.pt b) (P.pt c)) :
    (leftmostFrontier P ordered hSorted hComplete hx).ValidCut (initialCut L ordered).out := by
  classical
  let F := leftmostFrontier P ordered hSorted hComplete hx
  let order : LinearOrder (Fin n) := LinearOrder.lift' F.position F.positionsDistinct
  let T : @Terrain (Fin n) order := ⟨P.pt,fun {a b} h => (leftmost_ahead ordered hSorted hComplete hx a b).mp h⟩
  have hRank : ordered.Pairwise F.ahead :=
    hSorted.imp (fun {a b} h => (leftmost_ahead ordered hSorted hComplete hx a b).mpr h)
  have hNd := nodup_of_slopeOrder hSorted
  have hNoPast (a b : Fin n) : ¬ F.past a b := by
    intro hp
    rcases hp with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact h2.not_gt ((leftmost_ahead ordered hSorted hComplete hx a b).mp h1)
    · exact h2.not_gt ((leftmost_ahead ordered hSorted hComplete hx b a).mp h1)
  have hUpper := (@EmptyTriangleDualHorizon.initialUpper_verified (Fin n) order T L.leftTurn hTurn ordered hRank).1
  have hLower : MinimumStops P.pt ordered.reverse (initialLower L.leftTurn ordered).out.2 := by
    have hr := (@EmptyTriangleDualHorizon.initialLower_verified (Fin n) order T L.leftTurn hTurn ordered hRank).1
    have hRev : ordered.reverse.map OrderDual.toDual = ordered.reverse := List.map_id _
    rw [hRev] at hr
    exact hr
  refine initialCut_valid F L ordered (leftmost_aligned ordered hSorted hComplete hx) hNoPast ?_ ?_
  · intro a
    let parents := replaceContact (initialUpper L.leftTurn ordered).out.2 (Vector.replicate n none)
    have hStop := stops_at_index hUpper (Vector.replicate n none) hNd (hComplete a)
    change (match parents.get a with | none => F.noUpperStop a | some b => F.UpperStop a b)
    change StopSpec P.pt a (ordered.drop (ordered.idxOf a+1)) (parents.get a) at hStop
    have hSuffix (d : Fin n) : d ∈ ordered.drop (ordered.idxOf a+1) ↔ F.ahead a d :=
      mem_drop_iff_pos hNd (hComplete a) (hComplete d)
    cases hs : parents.get a with
    | none =>
      rw [hs] at hStop
      intro d hd _
      have hm := (hSuffix d).mpr hd
      change ordered.drop (ordered.idxOf a+1) = [] at hStop
      rw [hStop] at hm
      exact List.not_mem_nil hm
    | some q =>
      rw [hs] at hStop
      obtain ⟨hq,hFirst⟩ := hStop
      have hAhead := (hSuffix q).mp hq
      exact ⟨hAhead,(leftmost_ahead ordered hSorted hComplete hx a q).mp hAhead,
        fun d hd _ => hFirst d ((hSuffix d).mpr hd)⟩
  · intro a
    rw [initial_lower_rows]
    let parents := replaceContact (initialLower L.leftTurn ordered).out.2 (Vector.replicate n none)
    have hNdReverse := List.nodup_reverse.mpr hNd
    have hStop := stops_at_index hLower (Vector.replicate n none) hNdReverse (List.mem_reverse.mpr (hComplete a))
    change (match parents.get a with | none => F.noLowerStop a | some b => F.LowerStop a b)
    change StopSpec P.pt a (ordered.reverse.drop (ordered.reverse.idxOf a+1)) (parents.get a) at hStop
    have hSuffix (d : Fin n) : d ∈ ordered.reverse.drop (ordered.reverse.idxOf a+1) ↔ F.ahead d a := by
      rw [mem_drop_iff_pos hNdReverse (List.mem_reverse.mpr (hComplete a)) (List.mem_reverse.mpr (hComplete d)),
        reverse_position hNd (hComplete a),reverse_position hNd (hComplete d)]
      change _ ↔ ordered.idxOf d < ordered.idxOf a
      have hA := List.idxOf_lt_length_of_mem (hComplete a)
      have hD := List.idxOf_lt_length_of_mem (hComplete d)
      omega
    cases hs : parents.get a with
    | none =>
      rw [hs] at hStop
      intro d hd _
      have hm := (hSuffix d).mpr hd
      change ordered.reverse.drop (ordered.reverse.idxOf a+1) = [] at hStop
      rw [hStop] at hm
      exact List.not_mem_nil hm
    | some q =>
      rw [hs] at hStop
      obtain ⟨hq,hFirst⟩ := hStop
      have hAhead := (hSuffix q).mp hq
      exact ⟨hAhead,(leftmost_ahead ordered hSorted hComplete hx q a).mp hAhead,
        fun d hd _ => hFirst d ((hSuffix d).mpr hd)⟩

theorem sweepRows_correct (L : Lines n) (ordered : List (Fin n))
    (hSorted : ordered.Pairwise fun a b => (P.pt a).1 < (P.pt b).1)
    (hComplete : ∀ a, a ∈ ordered) (hx : Function.Injective fun i => (P.pt i).1)
    (hGP : Projection.GeneralPosition P) (hSlope : ∀ a b, L.slope a < L.slope b ↔ (P.pt a).1 < (P.pt b).1)
    (hTurn : ∀ a b c, L.leftTurn a b c = true ↔ 0 < orient (P.pt a) (P.pt b) (P.pt c)) :
    ∃ rows : EmptyTriangleDualRanks.DualRows P, ∀ a, rows.row a = (EmptyTriangleDualSweep.sweepRows L ordered).out.get a :=
  sweepRows_certified (leftmost_valid L ordered hSorted hComplete hx hTurn) hGP hSlope hTurn

end ConvexLean.EmptyTriangleDualBayGeometry
