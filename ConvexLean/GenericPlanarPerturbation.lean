import ConvexLean.FiniteStability
import ConvexLean.Projection

/-! Perturb a finite configuration into general position while staying local. -/

namespace ConvexLean

open Filter
open scoped Topology

noncomputable section

def genericDirection {n : ℕ} (i : Fin n) : Point := (i.val, (i.val : ℝ) ^ 2)

def genericMove {n : ℕ} (P : Fin n → Point) (t : ℝ) (i : Fin n) : Point := P i + t • genericDirection i

theorem genericMove_zero {n : ℕ} (P : Fin n → Point) (i : Fin n) : genericMove P 0 i = P i := by simp [genericMove]

theorem genericMove_continuous {n : ℕ} (P : Fin n → Point) (i : Fin n) :
    Continuous (fun t => genericMove P t i) := by unfold genericMove; fun_prop

theorem eventually_left_turn {X : Type*} [TopologicalSpace X] {t : X} {a b c : X → Point}
    (ha : ContinuousAt a t) (hb : ContinuousAt b t) (hc : ContinuousAt c t)
    (h : 0 < orient (a t) (b t) (c t)) : ∀ᶠ x in 𝓝 t, 0 < orient (a x) (b x) (c x) := by
  have hCont : ContinuousAt (fun x => orient (a x) (b x) (c x)) t :=
    ((hb.fst.sub ha.fst).mul (hc.snd.sub ha.snd)).sub ((hb.snd.sub ha.snd).mul (hc.fst.sub ha.fst))
  exact hCont.tendsto.eventually (Ioi_mem_nhds h)

private theorem eventually_nonzero_at_zero {f : ℝ → ℝ} (hf : ContinuousAt f 0) (h : f 0 ≠ 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), f t ≠ 0 := hf.tendsto.eventually (IsOpen.mem_nhds isClosed_singleton.isOpen_compl h)

private theorem eventually_nonzero_quadratic (a b c : ℝ) (hc : c ≠ 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t → a + b * t + c * t ^ 2 ≠ 0 := by
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      exact Eventually.of_forall (fun _ ht => by simp [hc, ht.ne'])
    · have h := eventually_nonzero_at_zero (f := fun t => b + c * t) (by fun_prop) (by simpa using hb)
      exact h.mono (fun t h' ht => by
        rw [show 0 + b * t + c * t ^ 2 = t * (b + c * t) by ring]
        exact mul_ne_zero ht.ne' h')
  · exact (eventually_nonzero_at_zero (f := fun t => a + b * t + c * t ^ 2)
      (by fun_prop) (by simpa using ha)).mono (fun _ ht _ => ht)

theorem genericDirection_orient_ne {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    orient (genericDirection a) (genericDirection b) (genericDirection c) ≠ 0 := by
  have h (u v : Fin n) (he : u ≠ v) : (u.val : ℝ) - v.val ≠ 0 := by
    apply sub_ne_zero.mpr
    intro hEq
    exact he (Fin.ext (by exact_mod_cast hEq))
  have he : orient (genericDirection a) (genericDirection b) (genericDirection c) =
      ((b.val : ℝ) - a.val) * ((c.val : ℝ) - a.val) * ((c.val : ℝ) - b.val) := by
    unfold genericDirection orient
    ring
  rw [he]
  exact mul_ne_zero (mul_ne_zero (h b a hab.symm) (h c a hac.symm)) (h c b hbc.symm)

theorem eventually_genericMove {n : ℕ} (P : Fin n → Point) : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t →
    (Function.Injective fun i => (genericMove P t i).1) ∧
    ∀ a b c, a ≠ b → a ≠ c → b ≠ c → orient (genericMove P t a) (genericMove P t b) (genericMove P t c) ≠ 0 := by
  classical
  have hPair : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ a b : Fin n, a ≠ b → 0 < t → (genericMove P t a).1 ≠ (genericMove P t b).1 := by
    apply Filter.eventually_all.mpr; intro a
    apply Filter.eventually_all.mpr; intro b
    by_cases he : a = b
    · exact Eventually.of_forall (fun _ hn => (hn he).elim)
    · by_cases hx : (P a).1 = (P b).1
      · exact Eventually.of_forall (fun t _ ht hEq => by
          change (P a).1 + t * (a.val : ℝ) = (P b).1 + t * (b.val : ℝ) at hEq
          rw [hx] at hEq
          have h := mul_left_cancel₀ ht.ne' (add_left_cancel hEq)
          exact he (Fin.ext (by exact_mod_cast h)))
      · have hC := (genericMove_continuous P a).fst.sub (genericMove_continuous P b).fst
        have h := eventually_nonzero_at_zero hC.continuousAt (by simpa [genericMove_zero, sub_ne_zero] using hx)
        exact h.mono (fun _ ht _ _ => sub_ne_zero.mp ht)
  have hTriple : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c → 0 < t →
      orient (genericMove P t a) (genericMove P t b) (genericMove P t c) ≠ 0 := by
    apply Filter.eventually_all.mpr; intro a
    apply Filter.eventually_all.mpr; intro b
    apply Filter.eventually_all.mpr; intro c
    by_cases he : a ≠ b ∧ a ≠ c ∧ b ≠ c
    · let x (i : Fin n) := P i - P a
      let v (i : Fin n) := genericDirection i - genericDirection a
      let coef := (x b).1 * (v c).2 + (v b).1 * (x c).2 - ((x b).2 * (v c).1 + (v b).2 * (x c).1)
      have hForm (t : ℝ) : orient (genericMove P t a) (genericMove P t b) (genericMove P t c) =
          orient (P a) (P b) (P c) + coef * t + orient (genericDirection a) (genericDirection b) (genericDirection c) * t ^ 2 := by
        unfold orient genericMove coef x v
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      exact (eventually_nonzero_quadratic _ _ _ (genericDirection_orient_ne he.1 he.2.1 he.2.2)).mono
        (fun t ht _ _ _ hPos => by rw [hForm]; exact ht hPos)
    · exact Eventually.of_forall (fun _ hab hac hbc => (he ⟨hab, hac, hbc⟩).elim)
  refine (hPair.and hTriple).mono (fun t ht hPos => ⟨?_, fun a b c hab hac hbc => ht.2 a b c hab hac hbc hPos⟩)
  intro a b he
  by_contra hn
  exact ht.1 a b hn hPos he

end
end ConvexLean
