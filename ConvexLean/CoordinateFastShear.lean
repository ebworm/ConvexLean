import ConvexLean.CoordinateFastShearGap

/-! Sort the horizontal coordinates, scan their adjacent gaps, and obtain the
vertical spread from a single extrema pass before materializing the shear. -/

namespace ConvexLean.CoordinateFastShear

open Cost (Counted)

noncomputable section

variable {n : ℕ}

private def scanBounds : List ℝ → Counted (Option (ℝ × ℝ))
  | [] => ⟨none,4⟩
  | x :: xs =>
    let next := scanBounds xs
    let value := match next.out with
      | none => (x,x)
      | some (lo,hi) => (min x lo,max x hi)
    ⟨some value,next.steps+20⟩

private theorem scanBounds_steps (xs : List ℝ) : (scanBounds xs).steps = 20*xs.length+4 := by
  induction xs with
  | nil => rfl
  | cons _ xs ih =>
    change (scanBounds xs).steps+20 = 20*(xs.length+1)+4
    rw [ih,Nat.mul_add]

private theorem scanBounds_none {xs : List ℝ} (h : (scanBounds xs).out = none) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons x xs => simp [scanBounds] at h

private theorem scanBounds_some (xs : List ℝ) {lo hi : ℝ}
    (h : (scanBounds xs).out = some (lo,hi)) :
    lo ∈ xs ∧ hi ∈ xs ∧ ∀ y ∈ xs, lo ≤ y ∧ y ≤ hi := by
  induction xs generalizing lo hi with
  | nil => simp [scanBounds] at h
  | cons x xs ih =>
    cases hTail : (scanBounds xs).out with
    | none =>
      have hx := scanBounds_none hTail
      subst xs
      simp only [scanBounds,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      simp
    | some r =>
      rcases r with ⟨a,b⟩
      obtain ⟨ha,hb,hAB⟩ := ih hTail
      simp only [scanBounds,hTail,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      have hLo : min x a ∈ x :: xs := by
        rcases le_total x a with he | he
        · rw [min_eq_left he]
          exact List.mem_cons_self
        · rw [min_eq_right he]
          exact List.mem_cons_of_mem _ ha
      have hHi : max x b ∈ x :: xs := by
        rcases le_total x b with he | he
        · rw [max_eq_right he]
          exact List.mem_cons_of_mem _ hb
        · rw [max_eq_left he]
          exact List.mem_cons_self
      refine ⟨hLo,hHi,fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨min_le_left _ _,le_max_left _ _⟩
      · exact ⟨(min_le_right _ _).trans (hAB y hy).1,(hAB y hy).2.trans (le_max_right _ _)⟩

private def xValues (P : Input n) : List ℝ := (List.finRange n).map fun i => (P.pt i).1

private def yValues (P : Input n) : List ℝ := (List.finRange n).map fun i => (P.pt i).2

private theorem mem_xValues (P : Input n) (x : ℝ) :
    x ∈ xValues P ↔ ∃ i : Fin n, (P.pt i).1 = x := by simp [xValues]

private theorem mem_yValues (P : Input n) (y : ℝ) :
    y ∈ yValues P ↔ ∃ i : Fin n, (P.pt i).2 = y := by simp [yValues]

private def realLE (a b : ℝ) : Bool := decide (a ≤ b)

private def sortX (P : Input n) : Counted (List ℝ) := Cost.sort realLE 8 (xValues P)

private theorem sortX_sorted (P : Input n) : ((sortX P).out).Pairwise (· ≤ ·) := by
  apply (Cost.sort_pairwise realLE 8 (xValues P) ?_ ?_).imp
  · simp [realLE]
  · intro a b c hab hbc
    exact decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
  · intro a b
    rcases le_total a b with h | h <;> simp [realLE,h]

private theorem sortX_perm (P : Input n) : (sortX P).out.Perm (xValues P) :=
  Cost.sort_perm realLE 8 (xValues P)

private theorem maxNonneg_le_of_bound {xs : List ℝ} {r : ℝ} (hzero : 0 ≤ r)
    (hr : ∀ x ∈ xs, x ≤ r) : maxNonneg xs ≤ r := by
  induction xs with
  | nil => exact hzero
  | cons a xs ih =>
    exact max_le (hr a List.mem_cons_self) (ih (fun x hx => hr x (List.mem_cons_of_mem _ hx)))

private theorem mem_vertical_pairs (P : Input n) {d : ℝ}
    (hd : d ∈ pairValues P (fun a b => a.2-b.2)) :
    ∃ i j : Fin n, (P.pt i).2-(P.pt j).2 = d := by
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hd
  obtain ⟨j,_,hj⟩ := List.mem_map.mp hi
  exact ⟨i,j,hj⟩

private def spread (limits : Option (ℝ × ℝ)) : ℝ := limits.elim 0 (fun b => b.2-b.1)

private theorem scanBounds_eq_verticalSpread (P : Input n) :
    spread (scanBounds (yValues P)).out = verticalSpread P := by
  cases h : (scanBounds (yValues P)).out with
  | none =>
    change 0 = verticalSpread P
    apply le_antisymm (verticalSpread_nonneg P)
    apply maxNonneg_le_of_bound le_rfl
    intro d hd
    obtain ⟨i,_,_⟩ := mem_vertical_pairs P hd
    have hi : (P.pt i).2 ∈ yValues P := (mem_yValues P _).mpr ⟨i,rfl⟩
    rw [scanBounds_none h] at hi
    contradiction
  | some r =>
    rcases r with ⟨lo,hi⟩
    change hi-lo = verticalSpread P
    obtain ⟨hLo,hHi,hBounds⟩ := scanBounds_some (yValues P) h
    obtain ⟨i,hiC⟩ := (mem_yValues P hi).mp hHi
    obtain ⟨j,hjC⟩ := (mem_yValues P lo).mp hLo
    apply le_antisymm
    · have hAbs := (le_abs_self _).trans (abs_vertical_sub_le P i j)
      rwa [hiC,hjC] at hAbs
    · apply maxNonneg_le_of_bound (sub_nonneg.mpr (hBounds hi hHi).1)
      intro d hd
      obtain ⟨u,v,he⟩ := mem_vertical_pairs P hd
      have hu := (hBounds (P.pt u).2 ((mem_yValues P _).mpr ⟨u,rfl⟩)).2
      have hv := (hBounds (P.pt v).2 ((mem_yValues P _).mpr ⟨v,rfl⟩)).1
      rw [← he]
      exact sub_le_sub hu hv

/-- The count includes both coordinate reads, the sort, and both scans. -/
def extrema (P : Input n) : Counted (ℝ × ℝ) :=
  let sorted := sortX P
  let gap := scanGaps sorted.out
  let bounds := scanBounds (yValues P)
  ⟨(gap.out.getD 1,spread bounds.out),sorted.steps+gap.steps+bounds.steps+32*n+24⟩

theorem extrema_out (P : Input n) :
    (extrema P).out = (horizontalGap P,verticalSpread P) := by
  have hMem (x : ℝ) : x ∈ (sortX P).out ↔ ∃ i : Fin n, (P.pt i).1 = x :=
    (sortX_perm P).mem_iff.trans (mem_xValues P x)
  unfold extrema
  dsimp only
  rw [scanGaps_eq_minPositive_pairValues P _ (sortX_sorted P) hMem,
    scanBounds_eq_verticalSpread]
  rfl

theorem extrema_steps (P : Input n) :
    (extrema P).steps ≤ 104*(n.log2+2)*max 1 n+68*n+32 := by
  have hXLen : (xValues P).length = n := by simp [xValues]
  have hYLen : (yValues P).length = n := by simp [yValues]
  have hSortedLen : (sortX P).out.length = n := (sortX_perm P).length_eq.trans hXLen
  have hSort := Cost.sort_steps_log realLE 8 (xValues P)
  rw [hXLen] at hSort
  change (sortX P).steps ≤ 104*(n.log2+2)*max 1 n at hSort
  have hGap := scanGaps_steps (sortX P).out
  rw [hSortedLen] at hGap
  have hBounds := scanBounds_steps (yValues P)
  rw [hYLen] at hBounds
  change (sortX P).steps+(scanGaps (sortX P).out).steps+(scanBounds (yValues P)).steps+32*n+24 ≤ _
  omega

private def materialize (P : Input n) (k : ℝ) : Input n :=
  let coords := Vector.ofFn fun i => shear k (P.pt i)
  { pt := fun i => coords[i.val]'i.isLt
    distinct := fun i j h => P.distinct (shear_injective k (by simpa [coords] using h)) }

def run (P : Input n) : Counted (Input n) :=
  let values := extrema P
  let k := values.out.1 / (2*(1+values.out.2))
  ⟨materialize P k,values.steps+24*n+12⟩

theorem run_out (P : Input n) : (run P).out = sheared P := by
  have h : (run P).out.pt = (sheared P).pt := by
    funext i
    simp only [run,extrema_out,materialize,Vector.getElem_ofFn,sheared,shearCoefficient]
  have input_ext {Q U : Input n} (he : Q.pt = U.pt) : Q = U := by
    cases Q
    cases U
    cases he
    rfl
  exact input_ext h

theorem run_steps_explicit (P : Input n) :
    (run P).steps ≤ 104*(n.log2+2)*max 1 n+92*n+44 := by
  have h := extrema_steps P
  change (extrema P).steps+24*n+12 ≤ _
  omega

theorem run_steps (P : Input n) : (run P).steps ≤ 150*(n.log2+2)*(n+1) := by
  have h := run_steps_explicit P
  let level := n.log2+2
  have hMax : max 1 n ≤ n+1 := max_le (by omega) (by omega)
  have hSort := Nat.mul_le_mul_left (104*level) hMax
  have hLevel : 2 ≤ level := by dsimp [level]; omega
  have hLinear : 92*(n+1) ≤ 46*level*(n+1) :=
    Nat.mul_le_mul_right (n+1) (Nat.mul_le_mul_left 46 hLevel)
  have hBudget : 92*n+44 ≤ 46*level*(n+1) := by
    apply le_trans _ hLinear
    rw [Nat.mul_add]
    omega
  have hRate : 104*level*(n+1)+46*level*(n+1) = 150*level*(n+1) := by
    rw [← Nat.add_mul,← Nat.add_mul]
  exact h.trans ((Nat.add_le_add hSort hBudget).trans_eq hRate)

end

end ConvexLean.CoordinateFastShear
