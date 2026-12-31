import ConvexLean.ConvexCover
import Mathlib.Tactic.Linarith

/-! Harmonic charging and size-weighted costs for the actual greedy trace. -/
namespace ConvexLean.ConvexCover

noncomputable section

variable {n : ℕ} {P : Input n}

def harmonic : ℕ → ℚ
  | 0 => 0
  | n+1 => harmonic n + ((n+1 : ℕ) : ℚ)⁻¹

@[simp] theorem harmonic_zero : harmonic 0 = 0 := rfl

theorem harmonic_succ (n : ℕ) : harmonic (n+1) = harmonic n + ((n+1 : ℕ) : ℚ)⁻¹ := rfl

private theorem harmonic_nonneg (n : ℕ) : 0 ≤ harmonic n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact add_nonneg ih (inv_nonneg.mpr (by positivity))

private theorem harmonic_mono {a b : ℕ} (h : a ≤ b) : harmonic a ≤ harmonic b := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ,harmonic_succ]
    exact (ih (by omega)).trans (le_add_of_nonneg_right (inv_nonneg.mpr (by positivity)))

private theorem harmonic_charge (r b a : ℕ) (ha : r+b ≤ a) :
    (b : ℚ)/a ≤ harmonic (r+b)-harmonic r := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hBase := ih (by omega)
    have hDen : (0 : ℚ) < ((r+b+1 : ℕ) : ℚ) := by positivity
    have hLe : (((r+b+1 : ℕ) : ℚ)) ≤ a := by exact_mod_cast ha
    have hInv : (a : ℚ)⁻¹ ≤ (((r+b+1 : ℕ) : ℚ))⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le hDen hLe
    change (((b+1 : ℕ) : ℚ)/a) ≤ harmonic (r+b+1)-harmonic r
    rw [harmonic_succ,Nat.cast_add,Nat.cast_one,add_div,one_div]
    linarith only [hBase,hInv]

private theorem residual_partition {S A C : VertexSet n} (h : A ⊆ S) :
    ((S \ A) ∩ C).card + (A ∩ C).card = (S ∩ C).card := by
  have hSub : A ∩ C ⊆ S ∩ C := fun x hx => Finset.mem_inter.mpr
    ⟨h (Finset.mem_inter.mp hx).1,(Finset.mem_inter.mp hx).2⟩
  have hEq : (S ∩ C) \ (A ∩ C) = (S \ A) ∩ C := by
    ext x
    simp only [Finset.mem_sdiff,Finset.mem_inter]
    tauto
  rw [← hEq]
  exact Finset.card_sdiff_add_card_eq_card hSub

def potential (S : VertexSet n) (blocks : List (VertexSet n)) : ℚ :=
  (blocks.map fun b => harmonic (S ∩ b).card).sum

private theorem potential_nonneg (S : VertexSet n) (blocks : List (VertexSet n)) : 0 ≤ potential S blocks := by
  induction blocks with
  | nil => exact le_rfl
  | cons b bs ih => exact add_nonneg (harmonic_nonneg _) ih

private theorem sum_difference {α : Type*} (xs : List α) (f g h : α → ℚ)
    (hEach : ∀ x ∈ xs, f x ≤ g x - h x) :
    (xs.map f).sum ≤ (xs.map g).sum - (xs.map h).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hHead := hEach x List.mem_cons_self
    have hTail := ih (fun z hz => hEach z (List.mem_cons_of_mem _ hz))
    simp only [List.map_cons,List.sum_cons]
    linarith only [hHead,hTail]

private theorem charge_sum (A : VertexSet n) (a : ℕ) (blocks : List (VertexSet n)) :
    (blocks.map fun b => ((A ∩ b).card : ℚ)/a).sum =
      ((blocks.map fun b => (A ∩ b).card).sum : ℚ)/a := by
  induction blocks with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_div,ih]

theorem potential_drop (O : Oracle P) (xs : Polygon n) (hx : xs.Nodup)
    (hn : 0 < xs.length) (blocks : List (VertexSet n)) (hCover : Covers P xs.toFinset blocks) :
    1 ≤ potential xs.toFinset blocks - potential (trim xs (O.choose xs hx).out).toFinset blocks := by
  let chosen := (O.choose xs hx).out
  let A := chosen.toFinset
  let S := xs.toFinset
  let a := chosen.length
  have hPick := O.correct xs hx
  have hPos : 0 < a := hPick.length_pos (by
    cases xs with
    | nil => simp at hn
    | cons x xs => exact ⟨x,List.mem_toFinset.mpr List.mem_cons_self⟩)
  have hAR : A.card = a := List.toFinset_card_of_nodup hPick.nodup
  have hCov : ∀ x ∈ A, ∃ b ∈ blocks, x ∈ b := fun x hxA => hCover.2 x (hPick.subset hxA)
  have hMass : (A.card : ℚ) ≤ (blocks.map fun b => (A ∩ b).card).sum := by exact_mod_cast cover_mass hCov
  have hEach (b : VertexSet n) (hb : b ∈ blocks) :
      ((A ∩ b).card : ℚ)/a ≤ harmonic (S ∩ b).card - harmonic ((S \ A) ∩ b).card := by
    have hSplit := residual_partition (C := b) hPick.subset
    have hS : (S ∩ b).card ≤ a := hPick.best _ Finset.inter_subset_left
      (position_subset (hCover.1 b hb) Finset.inter_subset_right)
    rw [← hSplit]
    exact harmonic_charge _ _ _ (hSplit.symm ▸ hS)
  rw [trim_finset]
  change (1 : ℚ) ≤ potential S blocks - potential (S \ A) blocks
  calc
    1 = (A.card : ℚ)/a := by rw [hAR,div_self (by positivity : (a : ℚ) ≠ 0)]
    _ ≤ ((blocks.map fun b => (A ∩ b).card).sum : ℚ)/a :=
      div_le_div_of_nonneg_right hMass (by positivity)
    _ = (blocks.map fun b => ((A ∩ b).card : ℚ)/a).sum := (charge_sum A a blocks).symm
    _ ≤ potential S blocks - potential (S \ A) blocks := sum_difference blocks _ _ _ hEach

theorem run_harmonic (O : Oracle P) (xs : Polygon n) (hx : xs.Nodup)
    (blocks : List (VertexSet n)) (hCover : Covers P xs.toFinset blocks) :
    ((run O xs hx).out.length : ℚ) ≤ potential xs.toFinset blocks := by
  rw [run]
  split
  · rename_i hn
    let pick := (O.choose xs hx).out
    let rest := trim xs pick
    have hDrop := potential_drop O xs hx hn blocks hCover
    have hSub : rest.toFinset ⊆ xs.toFinset := by
      change (trim xs pick).toFinset ⊆ xs.toFinset
      rw [trim_finset]
      exact Finset.sdiff_subset
    have hTail := run_harmonic O rest (trim_nodup hx pick) blocks (hCover.restrict hSub)
    change (((run O rest _).out.length+1 : ℕ) : ℚ) ≤ potential xs.toFinset blocks
    rw [Nat.cast_succ]
    change 1 ≤ potential xs.toFinset blocks - potential rest.toFinset blocks at hDrop
    linarith only [hTail,hDrop]
  · exact potential_nonneg _ _
termination_by xs.length
decreasing_by
  have h := trim_length hx (O.correct xs hx)
  have hX : xs.toFinset.Nonempty := nonempty_toFinset (by assumption)
  have hp := (O.correct xs hx).length_pos hX
  omega

private theorem sum_const_bound {α : Type*} (xs : List α) (f : α → ℚ) (b : ℚ)
    (h : ∀ x ∈ xs, f x ≤ b) : (xs.map f).sum ≤ xs.length*b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hh := h x List.mem_cons_self
    have ht := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul]
    linarith only [hh,ht]

theorem solve_harmonic (O : Oracle P) :
    ((solve O).out.length : ℚ) ≤ (minimum P : ℚ)*harmonic (maximum O) := by
  obtain ⟨blocks,hLen,hCover⟩ := minimum_spec P
  have hU : (List.finRange n).toFinset = (Finset.univ : VertexSet n) := by
    ext i
    simp
  have h := run_harmonic O (List.finRange n) (List.nodup_finRange n) blocks (hU.symm ▸ hCover)
  change ((solve O).out.length : ℚ) ≤ _ at h
  rw [hU] at h
  have hEach (b : VertexSet n) (hb : b ∈ blocks) :
      harmonic (Finset.univ ∩ b).card ≤ harmonic (maximum O) :=
    harmonic_mono ((Finset.card_le_card Finset.inter_subset_right).trans (maximum_spec O (hCover.1 b hb)))
  have hBound := sum_const_bound blocks (fun b => harmonic (Finset.univ ∩ b).card)
    (harmonic (maximum O)) hEach
  rw [hLen] at hBound
  exact h.trans hBound

private theorem nat_sum_const_bound {α : Type*} (xs : List α) (f : α → ℕ) (b : ℕ)
    (h : ∀ x ∈ xs, f x ≤ b) : (xs.map f).sum ≤ xs.length*b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hh := h x List.mem_cons_self
    have ht := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    simpa only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm] using
      Nat.add_le_add hh ht

theorem largest_share (O : Oracle P) (xs : Polygon n) (hx : xs.Nodup)
    (blocks : List (VertexSet n)) (hCover : Covers P xs.toFinset blocks) :
    xs.length ≤ blocks.length*(O.choose xs hx).out.length := by
  have hMass := cover_mass hCover.2
  rw [List.toFinset_card_of_nodup hx] at hMass
  apply hMass.trans
  apply nat_sum_const_bound
  intro b hb
  exact (O.correct xs hx).best _ Finset.inter_subset_left
    (position_subset (hCover.1 b hb) Finset.inter_subset_right)

structure Rate (O : Oracle P) where
  fee : ℕ → ℝ
  nonneg : ∀ n, 0 ≤ fee n
  scaled : ∀ {r n : ℕ}, 0 < r → r ≤ n → fee r ≤ (r : ℝ)*(fee n/n)
  round : ∀ xs hx, 0 < xs.length →
    (((O.choose xs hx).steps+roundOverhead xs.length : ℕ) : ℝ) ≤ fee xs.length

theorem run_weighted_steps (O : Oracle P) (B : Rate O) (N : ℕ) (xs : Polygon n) (hx : xs.Nodup)
    (hN : xs.length ≤ N) (blocks : List (VertexSet n)) (hCover : Covers P xs.toFinset blocks) :
    ((run O xs hx).steps : ℝ) ≤ 2+(blocks.length : ℝ)*xs.length*(B.fee N/N) := by
  rw [run]
  split
  · rename_i hn
    let pick := (O.choose xs hx).out
    let rest := trim xs pick
    have hPart : rest.length+pick.length = xs.length := trim_length hx (O.correct xs hx)
    have hRN : rest.length ≤ N := by omega
    have hSub : rest.toFinset ⊆ xs.toFinset := by
      change (trim xs pick).toFinset ⊆ xs.toFinset
      rw [trim_finset]
      exact Finset.sdiff_subset
    have hTail := run_weighted_steps O B N rest (trim_nodup hx pick) hRN blocks (hCover.restrict hSub)
    have hShare := largest_share O xs hx blocks hCover
    have hReal : (xs.length : ℝ) ≤ (blocks.length : ℝ)*pick.length := by exact_mod_cast hShare
    have hRatio : 0 ≤ B.fee N/N := div_nonneg (B.nonneg _) (by positivity)
    have hRound := (B.round xs hx hn).trans ((B.scaled hn hN).trans (mul_le_mul_of_nonneg_right hReal hRatio))
    have hPart' : (rest.length : ℝ)+(pick.length : ℝ) = xs.length := by exact_mod_cast hPart
    have hSplit : (blocks.length : ℝ)*rest.length*(B.fee N/N)+
        (blocks.length : ℝ)*pick.length*(B.fee N/N) = (blocks.length : ℝ)*xs.length*(B.fee N/N) := by
      rw [← hPart']
      ring
    change (((O.choose xs hx).steps+roundOverhead xs.length+(run O rest _).steps : ℕ) : ℝ) ≤ _
    rw [Nat.cast_add]
    linarith only [hTail,hRound,hSplit]
  · rename_i hn
    change (2 : ℝ) ≤ 2+(blocks.length : ℝ)*xs.length*(B.fee N/N)
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (div_nonneg (B.nonneg _) (by positivity)))
termination_by xs.length
decreasing_by
  have h := trim_length hx (O.correct xs hx)
  have hX : xs.toFinset.Nonempty := nonempty_toFinset (by assumption)
  have hp := (O.correct xs hx).length_pos hX
  omega

theorem solve_weighted_steps (O : Oracle P) (B : Rate O) (hn : 0 < n) :
    ((solve O).steps : ℝ) ≤ 2+(minimum P : ℝ)*B.fee n := by
  obtain ⟨blocks,hLen,hCover⟩ := minimum_spec P
  have hU : (List.finRange n).toFinset = (Finset.univ : VertexSet n) := by ext i; simp
  have h := run_weighted_steps O B n (List.finRange n) (List.nodup_finRange n)
    (by simp) blocks (hU.symm ▸ hCover)
  change ((solve O).steps : ℝ) ≤ _ at h
  rw [List.length_finRange,hLen] at h
  calc
    _ ≤ _ := h
    _ = 2+(minimum P : ℝ)*B.fee n := by
      have hNe : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp [hNe]

theorem solve_weighted_steps_with_cover (O : Oracle P) (B : Rate O) (hn : 0 < n)
    {blocks : List (VertexSet n)} (hCover : Covers P Finset.univ blocks) :
    ((solve O).steps : ℝ) ≤ 2+(blocks.length : ℝ)*B.fee n := by
  have h : (minimum P : ℝ) ≤ blocks.length := by exact_mod_cast minimum_le hCover
  exact (solve_weighted_steps O B hn).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right h (B.nonneg _)))

end
end ConvexLean.ConvexCover
