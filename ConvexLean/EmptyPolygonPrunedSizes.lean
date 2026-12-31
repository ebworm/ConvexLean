import ConvexLean.TrimmedLengths
import ConvexLean.EmptyPolygonSizes

/-! Fixed-size exact counts on the live length-expanded empty-polygon DAG. -/
namespace ConvexLean.EmptyDagSolve

open Cost (Counted)
open Projection (GeneralPosition)
open PathRepresentation (Walk)
open TrimmedLengths

variable {n : ℕ} {P : Input n} {p : Fin n}

def AnchorDAG.labels (A : AnchorDAG P p) (u : Fin A.size) : Bool := (A.emit u).isSome

def AnchorDAG.prunedLengths (A : AnchorDAG P p) (cap : ℕ) : Counted (Sheet ℕ A.size cap) :=
  pruned A.dag A.labels A.source A.target cap

theorem AnchorDAG.prunedLengths_bound (A : AnchorDAG P p) (hGP : GeneralPosition P)
    (hUnique : A.Unambiguous) {cap : ℕ} (u : Fin A.size) (l : Fin (cap+1)) :
    get (A.prunedLengths cap).out u.rev l ≤ PrunedCounts.countCap n (cap+1) := by
  rw [AnchorDAG.prunedLengths,pruned_spec]
  cases hLive : get (mark A.dag A.labels A.target cap).out u l with
  | false => simp
  | true =>
    simp only [ite_true]
    obtain ⟨suffix,hSuffix,hMin,hMax⟩ := (mark_spec A.dag A.labels A.target u l).mp hLive
    unfold AnchorDAG.labels at hMin hMax
    have h := A.live_prefix_count hGP hUnique (k := cap+1) u l suffix hSuffix (by omega) (by omega)
    have he := (A.dag.runLengthsCounted_verified A.labels u cap).1 A.source l
    rw [← A.dag.lengthValue_spec] at he
    rwa [← he]

theorem AnchorDAG.prunedLengths_words (A : AnchorDAG P p) (hGP : GeneralPosition P)
    (hUnique : A.Unambiguous) {cap bits : ℕ} (hBits : n ≤ 2^bits) (u : Fin A.size)
    (l : Fin (cap+1)) :
    get (A.prunedLengths cap).out u.rev l < 2^((cap+2)+bits*(cap+1)+1) := by
  have hn := Nat.zero_lt_of_lt p.isLt
  exact ((A.prunedLengths_bound hGP hUnique u l).trans (PrunedCounts.countCap_bits hn hBits (cap+1))).trans_lt
    (Nat.pow_lt_pow_right (by decide) (by omega))

/-- Any subtotal of the sum used in a live count cell fits the same budget.
    In the ordinary implementation of `List.sum` these are suffix sums. -/
theorem AnchorDAG.prunedSubtotal_bound (A : AnchorDAG P p) (hGP : GeneralPosition P)
    (hUnique : A.Unambiguous) {cap : ℕ} (u : Fin A.size) (l : Fin (cap+1)) (d : ℕ)
    (hLive : get (mark A.dag A.labels A.target cap).out u.rev l = true)
    (hSource : u ≠ A.source.rev) (hEnough : ¬ (l.val = 0 ∧ (A.labels ∘ Fin.rev) u)) :
    ((addends A.dag.transpose.out (A.labels ∘ Fin.rev) u l (get (A.prunedLengths cap).out)).drop d).sum ≤
      PrunedCounts.countCap n (cap+1) := by
  let terms := addends A.dag.transpose.out (A.labels ∘ Fin.rev) u l (get (A.prunedLengths cap).out)
  have ht : (terms.drop d).sum ≤ terms.sum := by
    rw [← List.sum_take_add_sum_drop terms d]
    exact Nat.le_add_left _ _
  have he : terms.sum = get (A.prunedLengths cap).out u l :=
    addends_sum A.dag A.labels A.source A.target u l hLive hSource hEnough
  rw [he] at ht
  exact ht.trans (by simpa only [Fin.rev_rev] using A.prunedLengths_bound hGP hUnique u.rev l)

theorem AnchorDAG.prunedSubtotal_words (A : AnchorDAG P p) (hGP : GeneralPosition P)
    (hUnique : A.Unambiguous) {cap bits : ℕ} (hBits : n ≤ 2^bits) (u : Fin A.size)
    (l : Fin (cap+1)) (d : ℕ)
    (hLive : get (mark A.dag A.labels A.target cap).out u.rev l = true)
    (hSource : u ≠ A.source.rev) (hEnough : ¬ (l.val = 0 ∧ (A.labels ∘ Fin.rev) u)) :
    ((addends A.dag.transpose.out (A.labels ∘ Fin.rev) u l (get (A.prunedLengths cap).out)).drop d).sum <
      2^((cap+2)+bits*(cap+1)+1) := by
  have hn := Nat.zero_lt_of_lt p.isLt
  exact ((A.prunedSubtotal_bound hGP hUnique u l d hLive hSource hEnough).trans
    (PrunedCounts.countCap_bits hn hBits (cap+1))).trans_lt
    (Nat.pow_lt_pow_right (by decide) (by omega))

theorem AnchorDAG.prunedActualSubtotal_words (A : AnchorDAG P p) (hGP : GeneralPosition P)
    (hUnique : A.Unambiguous) {cap bits : ℕ} (hBits : n ≤ 2^bits) (u : Fin A.size)
    (l : Fin (cap+1)) (d : ℕ) (head tail : List (Fin A.size))
    (hNodes : List.finRange A.size = head ++ u :: tail)
    (hLive : get (mark A.dag A.labels A.target cap).out u.rev l = true)
    (hSource : u ≠ A.source.rev) (hEnough : ¬ (l.val = 0 ∧ (A.labels ∘ Fin.rev) u)) :
    let E := A.dag.transpose.out
    let rule := countRule E (A.labels ∘ Fin.rev) A.source.rev
      (fun v r => get (mark A.dag A.labels A.target cap).out v.rev r)
    ((addends E (A.labels ∘ Fin.rev) u l (get (fill E 0 rule tail).out)).drop d).sum <
      2^((cap+2)+bits*(cap+1)+1) := by
  dsimp only
  rw [addends_from_tail A.dag A.labels A.source A.target u l head tail hNodes]
  exact A.prunedSubtotal_words hGP hUnique hBits u l d hLive hSource hEnough

def sizeCountsAtPruned (A : AnchorDAG P p) (cap : ℕ) : Counted (Vector ℕ (cap+1)) :=
  let table := A.prunedLengths cap
  ⟨Vector.ofFn (fun l => get table.out A.target.rev l),table.steps+5*(cap+1)+3⟩

theorem sizeCountsAtPruned_out (A : AnchorDAG P p) (cap : ℕ) :
    (sizeCountsAtPruned A cap).out = (sizeCountsAt A cap).out := by
  apply Vector.ext
  intro i hi
  let l : Fin (cap+1) := ⟨i,hi⟩
  simp only [sizeCountsAtPruned,Vector.getElem_ofFn]
  change get (A.prunedLengths cap).out A.target.rev l = (sizeCountsAt A cap).out[l.val]'l.isLt
  rw [AnchorDAG.prunedLengths,pruned_spec]
  by_cases hp : 2 ≤ l.val
  · have hs : Alive A.dag A.labels A.target A.target cap l.val := by
      exact ⟨[],.nil _,by simpa [DagDP.Indexed.labelCount] using hp,
        by simpa [DagDP.Indexed.labelCount] using Nat.le_of_lt_succ l.isLt⟩
    have hl := (mark_spec A.dag A.labels A.target A.target l).mpr hs
    rw [hl,ite_eq_left rfl]
    simp only [sizeCountsAt,Vector.getElem_ofFn]
    change A.dag.lengthValue A.labels A.target A.source l.val =
      DagDP.Indexed.getLength (A.dag.runLengthsCounted A.labels A.target cap).out A.source l
    have he := (A.dag.runLengthsCounted_verified A.labels A.target cap).1 A.source l
    rw [← A.dag.lengthValue_spec] at he
    exact he.symm
  · have hNo : ¬ Alive A.dag A.labels A.target A.target cap l.val := by
      rintro ⟨suffix,hWalk,hMin,_⟩
      have hw := (A.dag.mem_paths A.target A.target suffix).mpr hWalk
      rw [DagDP.Indexed.paths,ite_eq_left rfl,List.mem_singleton] at hw
      exact hp (by simpa [hw,DagDP.Indexed.labelCount] using hMin)
    have hFalse := Bool.eq_false_of_not_eq_true (fun h => hNo ((mark_spec A.dag A.labels A.target A.target l).mp h))
    simp only [hFalse,Bool.false_eq_true,ite_false,(sizeCountsAt_spec A cap).1 l,List.countP_eq_length_filter]
    have hZero : (A.words.filter fun qs => decide (qs.length = l.val)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro qs hMem
      have hLen := ((A.mem_words qs).mp hMem).1
      exact fun hm => hp ((of_decide_eq_true hm : qs.length = l.val) ▸ hLen)
    simp only [hZero,List.length_nil]

theorem sizeCountsAtPruned_steps (A : AnchorDAG P p) (cap : ℕ) :
    (sizeCountsAtPruned A cap).steps =
      2*((cap+1)*(20*A.size+12*A.dag.arcCount))+16*A.dag.arcCount+20*A.size+5*(cap+1)+23 := by
  simp only [sizeCountsAtPruned,AnchorDAG.prunedLengths,pruned_steps]
  omega

def countSizesFromPruned (prepare : (p : Fin n) → Counted (AnchorDAG P p)) (cap : ℕ) :
    List (Fin n) → Counted (Vector ℕ (cap+1))
  | [] => ⟨Vector.replicate (cap+1) 0,2*(cap+1)+2⟩
  | p :: ps =>
    let here := prepare p
    let row := sizeCountsAtPruned here.out cap
    let rest := countSizesFromPruned prepare cap ps
    let out := Vector.ofFn fun k : Fin (cap+1) => row.out[k.val]'k.isLt+rest.out[k.val]'k.isLt
    ⟨out,here.steps+row.steps+rest.steps+4*(cap+1)+3⟩

theorem countSizesFromPruned_out (prepare : (p : Fin n) → Counted (AnchorDAG P p))
    (cap : ℕ) (ps : List (Fin n)) :
    (countSizesFromPruned prepare cap ps).out = (countSizesFrom prepare cap ps).out := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [countSizesFromPruned,countSizesFrom,sizeCountsAtPruned_out,ih]

theorem countSizesFromPruned_steps (prepare : (p : Fin n) → Counted (AnchorDAG P p))
    (cap : ℕ) (ps : List (Fin n)) :
    (countSizesFromPruned prepare cap ps).steps =
      (ps.map fun p => (prepare p).steps + 2*((cap+1)*(20*(prepare p).out.size+12*(prepare p).out.dag.arcCount))+
        16*(prepare p).out.dag.arcCount+20*(prepare p).out.size+9*(cap+1)+26).sum+2*(cap+1)+2 := by
  induction ps with
  | nil => simp [countSizesFromPruned]
  | cons p ps ih =>
    simp only [countSizesFromPruned,sizeCountsAtPruned_steps,ih,List.map_cons,List.sum_cons,Nat.mul_add]
    omega

noncomputable def countPolygonSizesPruned (P : Input n)
    (prepare : (p : Fin n) → Counted (AnchorDAG (sheared P) p)) (cap : ℕ) :
    Counted (Vector ℕ (cap+1)) := countSizesFromPruned prepare cap (List.finRange n)

theorem countPolygonSizesPruned_correct (P : Input n) (hGP : GeneralPosition P)
    (prepare : (p : Fin n) → Counted (AnchorDAG (sheared P) p)) (hU : ∀ p, (prepare p).out.Unambiguous)
    (cap : ℕ) (l : Fin (cap+1)) :
    (countPolygonSizesPruned P prepare cap).out[l.val]'l.isLt =
      ((actualPolygons P).filter fun s => s.card = l.val+1).card := by
  change (countSizesFromPruned prepare cap (List.finRange n)).out[l.val]'l.isLt = _
  rw [countSizesFromPruned_out]
  exact countPolygonSizes_correct P hGP prepare hU cap l

theorem countSizesFromPruned_suffix (prepare : (p : Fin n) → Counted (AnchorDAG P p))
    (cap : ℕ) (head tail : List (Fin n)) (l : Fin (cap+1)) :
    (countSizesFromPruned prepare cap tail).out[l.val]'l.isLt ≤
      (countSizesFromPruned prepare cap (head ++ tail)).out[l.val]'l.isLt := by
  induction head with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    simp only [List.cons_append,countSizesFromPruned,Vector.getElem_ofFn]
    exact ih.trans (Nat.le_add_left _ _)

theorem countPolygonSizesPruned_bound (P : Input n) (hGP : GeneralPosition P)
    (prepare : (p : Fin n) → Counted (AnchorDAG (sheared P) p)) (hU : ∀ p, (prepare p).out.Unambiguous)
    (cap : ℕ) (l : Fin (cap+1)) :
    (countPolygonSizesPruned P prepare cap).out[l.val]'l.isLt ≤ PrunedCounts.countCap n (cap+1) := by
  rw [countPolygonSizesPruned_correct P hGP prepare hU cap l]
  have hCard : ((actualPolygons P).filter fun s => s.card = l.val+1).card ≤ n.choose (l.val+1) := by
    have hSub : (actualPolygons P).filter (fun s => s.card = l.val+1) ⊆
        (Finset.univ : Finset (Fin n)).powersetCard (l.val+1) := by
      intro s hs
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(Finset.mem_filter.mp hs).2⟩
    simpa only [Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin] using Finset.card_le_card hSub
  by_cases hMin : 3 ≤ l.val+1
  · exact hCard.trans (Finset.single_le_sum (f := fun j : ℕ => n.choose j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hMin,Nat.succ_le_succ (Nat.le_of_lt_succ l.isLt)⟩))
  · have hEmpty : (actualPolygons P).filter (fun s => s.card = l.val+1) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro s hs
      obtain ⟨hMem,hSize⟩ := Finset.mem_filter.mp hs
      exact hMin (hSize ▸ ((mem_actualPolygons P s).mp hMem).1)
    simp [hEmpty]

/-- This bounds each intermediate vector of the all-anchor aggregation, since
    the program sums the vectors in order from the right. -/
theorem countPolygonSizesPruned_subtotal_words (P : Input n) (hGP : GeneralPosition P)
    (prepare : (p : Fin n) → Counted (AnchorDAG (sheared P) p)) (hU : ∀ p, (prepare p).out.Unambiguous)
    (cap bits : ℕ) (hBits : n ≤ 2^bits) (head tail : List (Fin n))
    (hOrder : List.finRange n = head ++ tail) (l : Fin (cap+1)) :
    (countSizesFromPruned prepare cap tail).out[l.val]'l.isLt < 2^((cap+2)+bits*(cap+1)+1) := by
  by_cases hn : 0 < n
  · have h := countSizesFromPruned_suffix prepare cap head tail l
    rw [← hOrder] at h
    exact ((h.trans (countPolygonSizesPruned_bound P hGP prepare hU cap l)).trans
      (PrunedCounts.countCap_bits hn hBits (cap+1))).trans_lt
      (Nat.pow_lt_pow_right (by decide) (by omega))
  · have hn' : n = 0 := by omega
    have he : tail = [] := by
      cases tail with
      | nil => rfl
      | cons p ps => exact (Nat.not_lt_zero p.val (hn' ▸ p.isLt)).elim
    simp [he,countSizesFromPruned]

end ConvexLean.EmptyDagSolve
