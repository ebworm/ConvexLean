import ConvexLean.Coordinates
import ConvexLean.Cost

/-! The least positive difference of a sorted list occurs at consecutive
positions. The scan ignores tied positions and preserves the empty result. -/

namespace ConvexLean.CoordinateFastShear

open Cost (Counted)

noncomputable section

private def adjacentGaps : List ℝ → List ℝ
  | a :: b :: xs => (b-a) :: adjacentGaps (b :: xs)
  | _ => []

def scanGaps : List ℝ → Counted (Option ℝ)
  | a :: b :: xs =>
    let rest := scanGaps (b :: xs)
    let d := b-a
    ⟨if 0 < d then some (rest.out.elim d (min d)) else rest.out,rest.steps+16⟩
  | _ => ⟨none,4⟩

private theorem scanGaps_out (xs : List ℝ) : (scanGaps xs).out = minPositive (adjacentGaps xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b xs => simp only [scanGaps,adjacentGaps,minPositive,ih]

theorem scanGaps_steps (xs : List ℝ) : (scanGaps xs).steps ≤ 16*xs.length+4 := by
  induction xs with
  | nil => simp [scanGaps]
  | cons a xs ih =>
    cases xs with
    | nil => simp [scanGaps]
    | cons b xs =>
      simp only [scanGaps,List.length_cons]
      simp only [List.length_cons] at ih
      omega

private theorem mem_adjacentGaps_pair {xs : List ℝ} {d : ℝ} (hd : d ∈ adjacentGaps xs) :
    ∃ a ∈ xs, ∃ b ∈ xs, d = b-a := by
  induction xs with
  | nil => simp [adjacentGaps] at hd
  | cons a ys ih =>
    cases ys with
    | nil => simp [adjacentGaps] at hd
    | cons b ys =>
      change d ∈ (b-a) :: adjacentGaps (b :: ys) at hd
      rcases List.mem_cons.mp hd with he | he
      · exact ⟨a,List.mem_cons_self,b,List.mem_cons_of_mem _ List.mem_cons_self,he⟩
      · obtain ⟨p,hp,q,hq,h⟩ := ih he
        exact ⟨p,List.mem_cons_of_mem _ hp,q,List.mem_cons_of_mem _ hq,h⟩

private theorem adjacent_positive_le_between (xs : List ℝ) (hs : xs.Pairwise (· ≤ ·))
    {a b : ℝ} (ha : a ∈ xs) (hb : b ∈ xs) (hab : a < b) :
    ∃ d ∈ adjacentGaps xs, 0 < d ∧ d ≤ b-a := by
  induction xs generalizing a b with
  | nil => simp at ha
  | cons x tail ih =>
    cases tail with
    | nil =>
      simp only [List.mem_singleton] at ha hb
      exact (hab.ne (ha.trans hb.symm)).elim
    | cons y zs =>
      obtain ⟨hHead,hSorted⟩ := List.pairwise_cons.mp hs
      have hbTail : b ∈ y :: zs := (List.mem_cons.mp hb).resolve_left fun he => by
        have hxA : x ≤ a := (List.mem_cons.mp ha).elim (fun h => h.symm ▸ le_rfl) (hHead a)
        exact (not_lt_of_ge (he.symm ▸ hxA)) hab
      rcases List.mem_cons.mp ha with haHead | haTail
      · subst a
        have hXY : x ≤ y := hHead y List.mem_cons_self
        rcases hXY.eq_or_lt with hEq | hLt
        · have hXTail : x ∈ y :: zs := List.mem_cons.mpr (Or.inl hEq)
          obtain ⟨d,hd,hPos,hLe⟩ := ih hSorted hXTail hbTail hab
          exact ⟨d,List.mem_cons_of_mem _ hd,hPos,hLe⟩
        · have hYB : y ≤ b := (List.mem_cons.mp hbTail).elim
            (fun h => h.symm ▸ le_rfl) ((List.pairwise_cons.mp hSorted).1 b)
          exact ⟨y-x,List.mem_cons_self,sub_pos.mpr hLt,sub_le_sub_right hYB _⟩
      · obtain ⟨d,hd,hPos,hLe⟩ := ih hSorted haTail hbTail hab
        exact ⟨d,List.mem_cons_of_mem _ hd,hPos,hLe⟩

private theorem minPositive_exact (xs : List ℝ) :
    (∀ d, minPositive xs = some d → d ∈ xs ∧ 0 < d) ∧
    (∀ d ∈ xs, 0 < d → ∃ g, minPositive xs = some g ∧ g ≤ d) := by
  induction xs with
  | nil => simp [minPositive]
  | cons a xs ih =>
    by_cases hPos : 0 < a
    · cases hTail : minPositive xs with
      | none =>
        have hZero (d : ℝ) (hd : d ∈ xs) : ¬ 0 < d := fun hp => by
          obtain ⟨g,hg,_⟩ := ih.2 d hd hp
          rw [hTail] at hg
          contradiction
        simp only [minPositive,ite_eq_left hPos,hTail,Option.elim_none,Option.some.injEq]
        constructor
        · intro d hd
          subst d
          exact ⟨List.mem_cons_self,hPos⟩
        · intro d hd hp
          rcases List.mem_cons.mp hd with rfl | hIn
          · exact ⟨_,rfl,le_rfl⟩
          · exact (hZero d hIn hp).elim
      | some b =>
        obtain ⟨hBMem,hBPos⟩ := ih.1 b hTail
        have hMem : min a b ∈ a :: xs := by
          rcases le_total a b with h | h
          · simp [min_eq_left h]
          · rw [min_eq_right h]
            exact List.mem_cons_of_mem _ hBMem
        simp only [minPositive,ite_eq_left hPos,hTail,Option.elim_some,Option.some.injEq]
        constructor
        · intro d hd
          subst d
          exact ⟨hMem,lt_min hPos hBPos⟩
        · intro d hd hp
          refine ⟨min a b,rfl,?_⟩
          rcases List.mem_cons.mp hd with rfl | hIn
          · exact min_le_left _ _
          · obtain ⟨g,hg,hLe⟩ := ih.2 d hIn hp
            rw [hTail,Option.some.injEq] at hg
            exact (min_le_right _ _).trans (hg ▸ hLe)
    · rw [minPositive,ite_eq_right hPos]
      constructor
      · intro d hd
        obtain ⟨hMem,hp⟩ := ih.1 d hd
        exact ⟨List.mem_cons_of_mem _ hMem,hp⟩
      · intro d hd hp
        rcases List.mem_cons.mp hd with rfl | hIn
        · exact (hPos hp).elim
        · exact ih.2 d hIn hp

private theorem minPositive_eq_of_domination (xs ys : List ℝ)
    (hXY : ∀ d ∈ xs, 0 < d → ∃ e ∈ ys, 0 < e ∧ e ≤ d)
    (hYX : ∀ d ∈ ys, 0 < d → ∃ e ∈ xs, 0 < e ∧ e ≤ d) :
    minPositive xs = minPositive ys := by
  cases hX : minPositive xs with
  | none =>
    cases hY : minPositive ys with
    | none => rfl
    | some d =>
      obtain ⟨hm,hp⟩ := (minPositive_exact ys).1 d hY
      obtain ⟨e,he,heP,_⟩ := hYX d hm hp
      obtain ⟨g,hg,_⟩ := (minPositive_exact xs).2 e he heP
      rw [hX] at hg
      contradiction
  | some a =>
    obtain ⟨ha,haPos⟩ := (minPositive_exact xs).1 a hX
    obtain ⟨e,he,hePos,heLe⟩ := hXY a ha haPos
    obtain ⟨b,hB,hBLe⟩ := (minPositive_exact ys).2 e he hePos
    obtain ⟨hb,hbPos⟩ := (minPositive_exact ys).1 b hB
    obtain ⟨f,hf,hfPos,hfLe⟩ := hYX b hb hbPos
    obtain ⟨g,hG,hGLe⟩ := (minPositive_exact xs).2 f hf hfPos
    rw [hX,Option.some.injEq] at hG
    rw [hB]
    exact congrArg some (le_antisymm (hG ▸ hGLe.trans hfLe) (hBLe.trans heLe))

theorem scanGaps_eq_minPositive_pairValues {n : ℕ} (P : Input n) (xs : List ℝ)
    (hSorted : xs.Pairwise (· ≤ ·))
    (hX : ∀ x, x ∈ xs ↔ ∃ i : Fin n, (P.pt i).1 = x) :
    (scanGaps xs).out = minPositive (pairValues P fun a b => b.1-a.1) := by
  let paired := pairValues P fun a b => b.1-a.1
  rw [scanGaps_out]
  change minPositive (adjacentGaps xs) = minPositive paired
  have hMem (d : ℝ) : d ∈ paired ↔ ∃ i j : Fin n, (P.pt j).1-(P.pt i).1 = d := by
    constructor
    · intro hd
      obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hd
      obtain ⟨j,_,hj⟩ := List.mem_map.mp hi
      exact ⟨i,j,hj⟩
    · rintro ⟨i,j,rfl⟩
      exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩⟩
  apply minPositive_eq_of_domination
  · intro d hd hp
    obtain ⟨a,ha,b,hb,he⟩ := mem_adjacentGaps_pair hd
    obtain ⟨i,hi⟩ := (hX a).mp ha
    obtain ⟨j,hj⟩ := (hX b).mp hb
    exact ⟨d,(hMem d).mpr ⟨i,j,by rw [hi,hj,he]⟩,hp,le_rfl⟩
  · intro d hd hp
    obtain ⟨i,j,rfl⟩ := (hMem d).mp hd
    exact adjacent_positive_le_between xs hSorted ((hX _).mpr ⟨i,rfl⟩) ((hX _).mpr ⟨j,rfl⟩) (sub_pos.mp hp)

end

end ConvexLean.CoordinateFastShear
