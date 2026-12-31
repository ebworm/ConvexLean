import ConvexLean.InitialStarts

/-! From the first nearby predecessor mark to the final doubled window.
    The coverage claim of each window selector is the interface to the
    hitting-set implementation. -/
noncomputable section
namespace ConvexLean.StartWindows

open ChainReplacement (Edge Hit key)
open Cost (Counted)
open Directions (edgeSlope)
open Scan (Path)

variable {n : Nat}

private theorem trail_adjacent_at {a u p v : Fin n} {vs : List (Fin n)} {i : Nat}
    (hu : (a :: vs)[i]? = some u) (hp : (a :: vs)[i + 1]? = some p)
    (hv : (a :: vs)[i + 2]? = some v) :
    ∃ pre post, trail a vs = pre ++ (u, p) :: (p, v) :: post ∧ pre.length = i := by
  induction i generalizing a vs with
  | zero =>
    cases vs with
    | nil => simp at hp
    | cons b bs =>
      cases bs with
      | nil => simp at hv
      | cons c cs =>
        simp at hu hp hv
        subst a b c
        exact ⟨[], trail v cs, rfl, rfl⟩
  | succ i ih =>
    cases vs with
    | nil => simp at hp
    | cons b bs =>
      obtain ⟨pre, post, he, hi⟩ := ih (a := b) (vs := bs) (by simpa only [List.getElem?_cons_succ] using hu)
        (by simpa only [List.getElem?_cons_succ] using hp) (by simpa only [List.getElem?_cons_succ] using hv)
      exact ⟨(a, b) :: pre, post, congrArg ((a, b) :: ·) he, by simp [hi]⟩

def ScaleInvariant (P : Input n) (a b : Fin n) (upper reference : List (Fin n))
    (i t : Nat) (marks : List (Mark n)) : Prop :=
  ∃ lower mark j, mark ∈ marks ∧ i ≤ j ∧ j < i + t ∧
    HitsAt P mark (trail a (lower ++ [b])) j ∧ StrictChains P a b lower upper ∧
    Optimal P (boundary a b lower upper) ∧ AgreesOutside i t (a :: lower ++ [b]) reference

theorem initial_invariant {P : Input n} {a b : Fin n} {lower upper : List (Fin n)}
    {i width : Nat} (S : Finset ℝ) (hChains : StrictChains P a b lower upper)
    (hOptimal : Optimal P (boundary a b lower upper))
    (hRank : ∀ u v, (P.pt u).1 < (P.pt v).1 → u.val < v.val)
    (hSlopes : ∀ e : Edge n, Directions.Rightward P e → edgeSlope P e ∈ S)
    (hPos : 0 < i) (hEnd : i + 8 ≤ lower.length + 1)
    (hDense : ∀ left right, (a :: lower ++ [b])[i - 1]? = some left →
      (a :: lower ++ [b])[i + 8]? = some right → right.val ≤ left.val + width) :
    ScaleInvariant P a b upper (a :: lower ++ [b]) i 4 (initialMarks P (RayRank.sortedMarks S) width).out := by
  let reference := a :: lower ++ [b]
  have hLength : reference.length = lower.length + 2 := by simp [reference]
  let u := reference[i - 1]'(by omega)
  let p := reference[i]'(by omega)
  let v := reference[i + 1]'(by omega)
  let r := reference[i + 8]'(by omega)
  have hu : reference[i - 1]? = some u := List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩
  have hp : reference[i]? = some p := List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩
  have hv : reference[i + 1]? = some v := List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩
  have hr : reference[i + 8]? = some r := List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩
  obtain ⟨pre, post, hTrail, hPre⟩ := trail_adjacent_at (a := a) (vs := lower ++ [b]) hu
    (by rwa [show i - 1 + 1 = i by omega]) (by rwa [show i - 1 + 2 = i + 1 by omega])
  have hGrowth : reference.Pairwise (fun x y => x.val < y.val) :=
    hChains.lowerSorted.imp (fun h => hRank _ _ h)
  have hUp : u.val < p.val := List.pairwise_iff_getElem.mp hGrowth _ _ _ _ (by omega : i - 1 < i)
  have hToR : p.val ≤ r.val := rank_le_of_positions (hGrowth.imp Nat.le_of_lt) (by omega) hp hr
  have hWidth := hDense u r hu hr
  have hNext : (p, v) ∈ trail a (lower ++ [b]) := by simp [hTrail]
  have hRight := xSorted_trail hChains.lowerSorted _ hNext
  have hOrd : (trail a (lower ++ [b])).Pairwise (fun e f => edgeSlope P e < edgeSlope P f) :=
    trail_of_ccw hChains.lowerSorted hChains.lowerTurns
  rw [hTrail] at hOrd
  have hTurn := (List.pairwise_cons.mp (List.pairwise_append.mp hOrd).2.1).1 (p, v) (by simp)
  obtain ⟨mark, hm, hPoint, hLow, hHigh⟩ := initialMarks_between P S width hUp
    (hToR.trans hWidth) (hSlopes _ hRight) hTurn
  refine ⟨lower, mark, i, hm, le_rfl, by omega, ?_, hChains, hOptimal, AgreesOutside.refl _ _ _⟩
  exact ⟨pre, (u, p), (p, v), post, hTrail, by omega, hPoint.symm, hPoint.symm,
    by simpa [key] using hLow, by simpa [key] using hHigh⟩

theorem advance_invariant {P : Input n} {a b : Fin n} {upper reference : List (Fin n)} {i t width : Nat}
    (hx : Function.Injective fun j => (P.pt j).1)
    (hRank : ∀ u v, (P.pt u).1 < (P.pt v).1 → u.val ≤ v.val)
    (hRef : 3 ≤ reference.length + upper.length)
    (hPos : 0 < i) (hSpan : 0 < t) (hWidth : 0 < width) (hEnd : i + 2 * t < reference.length)
    (hDense : ∀ left right, reference[i - 1]? = some left →
      reference[i + 2 * t]? = some right → right.val ≤ left.val + width)
    {current next : List (Mark n)} (inv : ScaleInvariant P a b upper reference i t current)
    (choose : ∀ m ∈ current, ∃ group, m ∈ group ∧
       ∀ c ∈ (roundPool P width t hWidth group).out, ∃ m ∈ next, HitsInternal P m c.chosen.edges) :
    ScaleInvariant P a b upper reference i (2 * t) next := by
  obtain ⟨lower, m, j, hm, hj, hjEnd, hHit, hc, ho, hAgree⟩ := inv
  obtain ⟨group, hg, cover⟩ := choose m hm
  obtain ⟨before, e, f, after, hTrail, hPosHit, he, _, hLow, hHigh⟩ := hHit
  let pre := before ++ [e]
  let suffix := f :: after
  let old := suffix.take t
  let post := suffix.drop t
  have hPreLen : pre.length = j := by simp [pre, hPosHit]
  have hWhole : trail a (lower ++ [b]) = pre ++ suffix := by simpa [pre, suffix, List.append_assoc] using hTrail
  have hEnough : t ≤ suffix.length := by
    have hLen := congrArg List.length hWhole
    simp only [length_trail, List.length_append, List.length_singleton, hPreLen] at hLen
    have hCur := hAgree.1
    simp only [List.length_cons, List.length_append, List.length_nil] at hCur
    omega
  have hOldLen : old.length = t := by simp [old, Nat.min_eq_left hEnough]
  have hPieces : old ++ post = suffix := List.take_append_drop _ _
  have hEdges : trail a (lower ++ [b]) = (pre ++ old) ++ post := by
    rwa [List.append_assoc, hPieces]
  have hPath : Path a b (pre ++ suffix) := by
    rw [← hWhole]
    simpa using trail_path a (lower ++ [b])
  obtain ⟨p, hPrefix, hSuffix⟩ := Path.append_iff.mp hPath
  have hp : p = m.point := (Path.snoc_iff.mp hPrefix).1.trans he
  subst p
  have hTail : Path m.point b (old ++ post) := by rwa [hPieces]
  obtain ⟨q, hOld, hPost⟩ := Path.append_iff.mp hTail
  have hFirst : old.head? = some f := by
    cases t with
    | zero => omega
    | succ _ => rfl
  have hMark : Hit P m.slope pre old := by
    refine ⟨?_, ⟨f, hFirst, hHigh⟩⟩
    intro g hg
    have heq : e = g := by simpa [pre, List.getLast?_concat] using hg
    exact heq ▸ hLow
  let l := reference[i - 1]'(by omega)
  let r := reference[i + 2 * t]'hEnd
  have hl : reference[i - 1]? = some l := List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩
  have hr : reference[i + 2 * t]? = some r := List.getElem?_eq_some_iff.mpr ⟨hEnd, rfl⟩
  have hSize : 3 ≤ (boundary a b lower upper).length := by
    rw [boundary, List.length_append, hAgree.1, List.length_reverse]
    exact hRef
  obtain ⟨lower', mark, k, hmem, hLo, hHi, hHit', _, hChains', hOpt', hAgree'⟩ :=
    preserve_local_round hx group next m hg hc ho hSize hRank hEdges hPrefix hOld hPost hMark hOldLen
      hAgree hPos (by omega) (by omega) hl hr hWidth (hDense l r hl hr) cover
  exact ⟨lower', mark, k, hmem, hLo, hHi, hHit', hChains', hOpt', hAgree'⟩

end ConvexLean.StartWindows
