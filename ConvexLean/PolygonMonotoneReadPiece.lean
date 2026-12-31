import ConvexLean.PolygonMonotoneNoReflexEvents

/-! Read the monotone piece by walking its two boundary chains in opposite
directions from the leftmost vertex. -/

namespace ConvexLean.PolygonVisibility.MonotoneStatus

open Cost (Counted)
open MonotoneTriangulation (Piece endPoint)
noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {S : PolygonSides P R}

def readRising (P : Input n) (next : Equiv.Perm (Fin n)) : ℕ → Fin n → Counted (List (Fin n))
  | 0, _ => ⟨[],4⟩
  | fuel+1, a =>
    let b := next a
    if (P.pt a).1 < (P.pt b).1 then
      let tail := readRising P next fuel b
      ⟨b :: tail.out,tail.steps+20⟩
    else ⟨[],12⟩

theorem readRising_cost (P : Input n) (next : Equiv.Perm (Fin n)) (fuel : ℕ) (a : Fin n) :
    let r := readRising P next fuel a
    r.out.length ≤ fuel ∧ r.steps ≤ 20*fuel+12 := by
  induction fuel generalizing a with
  | zero => simp [readRising]
  | succ fuel ih =>
    obtain ⟨hLen,hCost⟩ := ih (next a)
    by_cases h : (P.pt a).1 < (P.pt (next a)).1
    · simp only [readRising,ite_eq_left h,List.length_cons]
      constructor <;> omega
    · simp [readRising,h]

theorem readRising_of_path (P : Input n) (next : Equiv.Perm (Fin n)) (fuel : ℕ) (a : Fin n)
    (xs : List (Fin n)) (hPath : (a :: xs).IsChain (RowArc P next)) (hFuel : xs.length ≤ fuel)
    (hStop : ¬ (P.pt (endPoint a xs)).1 < (P.pt (next (endPoint a xs))).1) :
    (readRising P next fuel a).out = xs := by
  induction xs generalizing a fuel with
  | nil =>
    have hStop' : ¬ (P.pt a).1 < (P.pt (next a)).1 := hStop
    cases fuel <;> simp [readRising,hStop']
  | cons b xs ih =>
    obtain ⟨hAB,hTail⟩ := List.isChain_cons_cons.mp hPath
    cases fuel with
    | zero => simp at hFuel
    | succ fuel =>
      have hRest := ih fuel b hTail (by simp at hFuel; omega) hStop
      simp only [readRising,hAB.1,ite_eq_left hAB.2,hRest]

def prepareMonotonePiece (P : Input n) (next : Equiv.Perm (Fin n)) (left : Fin n) : Counted (Option (Piece n)) :=
  let lower := readRising P next n left
  let upper := readRising P next.symm n left
  let piece := lower.out.getLast?.bind fun right =>
    if upper.out.getLast? = some right then some ⟨left,right,lower.out.dropLast,upper.out.dropLast⟩ else none
  ⟨piece,lower.steps+upper.steps+12*(lower.out.length+upper.out.length)+12⟩

private theorem at_end_of_reversed_walk (P : Input n) (next : Equiv.Perm (Fin n))
    {left right : Fin n} {xs : List (Fin n)} (h : ((left :: xs) ++ [right]).IsChain (RowArc P next.symm)) :
    (P.pt (next right)).1 < (P.pt right).1 := by
  let p := endPoint left xs
  obtain ⟨pre,hPre⟩ := MonotoneTriangulation.endPoint_split left xs
  have hp : p ∈ (left :: xs).getLast? := by
    rw [hPre,List.getLast?_append]
    simp [p]
  have hArc := (List.isChain_append.mp h).2.2 p hp right (by simp)
  simpa only [← hArc.1,Equiv.apply_symm_apply] using hArc.2

theorem prepareMonotonePiece_verified (B : S.CyclicBoundary) (hCycle : Equiv.Perm.IsCycle B.next)
    (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R) (hExterior : IsPreconnected Rᶜ)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hNoSplit : ∀ v, monotoneVertexKind P B.next v ≠ .split)
    (hNoMerge : ∀ v, monotoneVertexKind P B.next v ≠ .merge)
    (left : Fin n) (hMin : ∀ i ≠ left, (P.pt left).1 < (P.pt i).1) :
    let r := prepareMonotonePiece P B.next left
    (∃ p, r.out = some p ∧ p.Certified P R) ∧ r.steps ≤ 64*n+36 := by
  let lowerRead := readRising P B.next n left
  let upperRead := readRising P B.next.symm n left
  obtain ⟨hLoLen,hLoCost⟩ := readRising_cost P B.next n left
  obtain ⟨hUpLen,hUpCost⟩ := readRising_cost P B.next.symm n left
  refine ⟨?_,?_⟩
  · obtain ⟨right,lower,upper,hPiece,hLower,hUpper⟩ :=
      certified_piece_of_no_split_merge B hCycle hLeft hCompact hExterior hGP hX hNoSplit hNoMerge left hMin
    have hStopL : ¬ (P.pt (endPoint left (lower ++ [right]))).1 < (P.pt (B.next (endPoint left (lower ++ [right])))).1 := by
      rw [MonotoneTriangulation.endPoint_append]
      exact (at_end_of_reversed_walk P B.next hUpper).not_gt
    have hStopU : ¬ (P.pt (endPoint left (upper ++ [right]))).1 < (P.pt (B.next.symm (endPoint left (upper ++ [right])))).1 := by
      rw [MonotoneTriangulation.endPoint_append]
      exact (at_end_of_reversed_walk P B.next.symm (right := right) (by simpa using hLower)).not_gt
    have hLength {xs : List (Fin n)} {next : Equiv.Perm (Fin n)}
        (h : ((left :: xs) ++ [right]).IsChain (RowArc P next)) : (xs ++ [right]).length ≤ n := by
      have hNodup : ((left :: xs) ++ [right]).Nodup :=
        (path_abscissae_increase h).imp (fun h he => h.ne (congrArg (fun i => (P.pt i).1) he))
      have hCount := hNodup.length_le_card
      simp only [Fintype.card_fin,List.length_append,List.length_cons] at hCount ⊢
      omega
    have hReadL := readRising_of_path P B.next n left _ hLower (hLength hLower) hStopL
    have hReadU := readRising_of_path P B.next.symm n left _ hUpper (hLength hUpper) hStopU
    refine ⟨⟨left,right,lower,upper⟩,?_,hPiece⟩
    simp [prepareMonotonePiece,hReadL,hReadU,List.getLast?_append,List.dropLast_concat]
  · change lowerRead.steps+upperRead.steps+12*(lowerRead.out.length+upperRead.out.length)+12 ≤ _
    change lowerRead.steps ≤ _ at hLoCost
    change upperRead.steps ≤ _ at hUpCost
    change lowerRead.out.length ≤ _ at hLoLen
    change upperRead.out.length ≤ _ at hUpLen
    omega

end

end ConvexLean.PolygonVisibility.MonotoneStatus
