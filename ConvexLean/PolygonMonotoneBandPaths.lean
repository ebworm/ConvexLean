import ConvexLean.PolygonMonotoneBandStep
import ConvexLean.PolygonMonotoneStackHistory

/-! Starting at the leftmost vertex, follow the two sides of its band until
they close at a common right endpoint. -/

namespace ConvexLean.PolygonVisibility.MonotoneStatus

open MonotoneTriangulation (endPoint)
noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {S : PolygonSides P R}

def RowArc (P : Input n) (next : Equiv.Perm (Fin n)) (a b : Fin n) : Prop :=
  next a = b ∧ (P.pt a).1 < (P.pt b).1

private theorem chain_extend {r : Fin n → Fin n → Prop} {a : Fin n} {xs : List (Fin n)}
    (h : (a :: xs).IsChain r) {b : Fin n} (hb : r (endPoint a xs) b) :
    ((a :: xs) ++ [b]).IsChain r := by
  induction xs generalizing a with
  | nil => simpa [endPoint] using hb
  | cons x xs ih =>
    obtain ⟨hHead,hTail⟩ := List.isChain_cons_cons.mp h
    exact List.isChain_cons_cons.mpr ⟨hHead,ih hTail hb⟩

private theorem endPoint_extend (a b : Fin n) (xs : List (Fin n)) : endPoint a (xs ++ [b]) = b := by
  rw [MonotoneTriangulation.endPoint_append]
  rfl

private def later (P : Input n) (a : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun b => (P.pt a).1 < (P.pt b).1

private theorem later_mem {P : Input n} {a b : Fin n} : b ∈ later P a ↔ (P.pt a).1 < (P.pt b).1 := by
  simp [later]

private theorem later_card_lt {P : Input n} {a b : Fin n} (h : (P.pt a).1 < (P.pt b).1) :
    (later P b).card < (later P a).card := by
  apply Finset.card_lt_card
  have hSubset : later P b ⊆ later P a := fun _ hu => later_mem.mpr (h.trans (later_mem.mp hu))
  exact Finset.ssubset_iff_subset_ne.mpr ⟨hSubset,fun he => (lt_irrefl _) (later_mem.mp (he.symm ▸ later_mem.mpr h))⟩

private theorem exists_next_column {P : Input n} {a w : Fin n} (h : (P.pt a).1 < (P.pt w).1) :
    ∃ b, (P.pt a).1 < (P.pt b).1 ∧ ∀ i, ¬ (P.pt i).1 ∈ Set.Ioo (P.pt a).1 (P.pt b).1 := by
  obtain ⟨b,hb,hMin⟩ := (later P a).exists_min_image (fun v => (P.pt v).1) ⟨w,later_mem.mpr h⟩
  exact ⟨b,later_mem.mp hb,fun i hi => hi.2.not_ge (hMin i (later_mem.mpr hi.1))⟩

theorem BandSlab.closed_paths {B : S.CyclicBoundary} {start a b e f : Fin n}
    (hBand : BandSlab P B a b e f)
    (hLeft : S.LeftNeighborhood) (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hNoSplit : ∀ v, monotoneVertexKind P B.next v ≠ .split)
    (hNoMerge : ∀ v, monotoneVertexKind P B.next v ≠ .merge)
    (lower upper : List (Fin n))
    (hLower : (start :: lower).IsChain (RowArc P B.next)) (hUpper : (start :: upper).IsChain (RowArc P B.next.symm))
    (hE : endPoint start lower = e) (hF : endPoint start upper = B.next f) :
    ∃ finish lower' upper',
      ((start :: lower') ++ [finish]).IsChain (RowArc P B.next) ∧
      ((start :: upper') ++ [finish]).IsChain (RowArc P B.next.symm) := by
  generalize hSize : (later P b).card = size
  induction size using Nat.strong_induction_on generalizing a b e f lower upper with
  | ind size ih =>
    rcases hBand.event_cases hGP hX (hNoMerge b) with hDone | hLow | hHigh | hOther
    · refine ⟨b,lower,upper,chain_extend hLower ?_,chain_extend hUpper ?_⟩
      · rw [hE]
        exact ⟨hDone.1,hBand.lowerLeft.trans_lt hBand.width⟩
      · rw [hF]
        exact ⟨(B.next.symm_apply_apply f).trans hDone.2,hBand.upperLeft.trans_lt hBand.width⟩
    · obtain ⟨he,hf,hNext⟩ := hLow
      obtain ⟨c,hc,hNo⟩ := exists_next_column hNext
      have hExtend : RowArc P B.next (endPoint start lower) b := by
        rw [hE]
        exact ⟨he,hBand.lowerLeft.trans_lt hBand.width⟩
      apply ih (later P c).card (hSize ▸ later_card_lt hc)
        (hBand.continue_lower hLeft hGP hX he hf hNext hc hNo)
        (lower ++ [b]) upper (chain_extend hLower hExtend) hUpper (endPoint_extend _ _ _) hF rfl
    · obtain ⟨he,hf,hPrev⟩ := hHigh
      obtain ⟨c,hc,hNo⟩ := exists_next_column hPrev
      have hExtend : RowArc P B.next.symm (endPoint start upper) b := by
        rw [hF]
        exact ⟨(B.next.symm_apply_apply f).trans hf,hBand.upperLeft.trans_lt hBand.width⟩
      exact ih (later P c).card (hSize ▸ later_card_lt hc)
        (hBand.continue_upper hLeft hGP hX he hf hPrev hc hNo)
        lower (upper ++ [b]) hLower (chain_extend hUpper hExtend) hE
        ((endPoint_extend _ _ _).trans (B.next.apply_symm_apply b).symm) rfl
    · obtain ⟨he,hf⟩ := hOther
      have hLater := hBand.lowerRight.lt_of_ne (fun h => he (hX h.symm))
      obtain ⟨c,hc,hNo⟩ := exists_next_column hLater
      exact ih (later P c).card (hSize ▸ later_card_lt hc)
        (hBand.continue_unrelated hLeft hGP hX (hNoSplit b) he hf hc hNo)
        lower upper hLower hUpper hE hF rfl

theorem two_paths_of_no_split_merge (B : S.CyclicBoundary) (hLeft : S.LeftNeighborhood)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hNoSplit : ∀ v, monotoneVertexKind P B.next v ≠ .split)
    (hNoMerge : ∀ v, monotoneVertexKind P B.next v ≠ .merge)
    (start : Fin n) (hMin : ∀ i ≠ start, (P.pt start).1 < (P.pt i).1) :
    ∃ finish lower upper,
      ((start :: lower) ++ [finish]).IsChain (RowArc P B.next) ∧
      ((start :: upper) ++ [finish]).IsChain (RowArc P B.next.symm) := by
  have hRight := hMin (B.next start) (S.distinctEndpoints _ (B.outgoing start)).symm
  obtain ⟨b,hb,hNo⟩ := exists_next_column hRight
  have hBand := BandSlab.leftmost B hLeft hX hMin (hNoSplit start) hb hNo
  exact hBand.closed_paths hLeft hGP hX hNoSplit hNoMerge [] [] (by simp) (by simp)
    rfl (B.next.apply_symm_apply start).symm

end

end ConvexLean.PolygonVisibility.MonotoneStatus
