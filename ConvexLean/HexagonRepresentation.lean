import ConvexLean.PathRepresentation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

/-! The path-splicing and distinct-node argument for ordinary hexagons. -/

namespace ConvexLean.PathRepresentation

variable {N A : Type*}

theorem LabeledDAG.split_emission (D : LabeledDAG N A) (xs : List N) (pre post : List A) (a : A)
    (h : D.read xs = pre ++ a :: post) :
    ∃ ys u zs, xs = ys ++ u :: zs ∧ D.label u = some a ∧ D.read ys = pre ∧ D.read zs = post := by
  induction xs generalizing pre with
  | nil => simp [LabeledDAG.read] at h
  | cons v vs ih =>
    cases hv : D.label v with
    | none =>
      have h' : D.read vs = pre ++ a :: post := by simpa [LabeledDAG.read, hv] using h
      obtain ⟨ys, u, zs, rfl, hu, hY, hZ⟩ := ih pre h'
      exact ⟨v :: ys, u, zs, rfl, hu, by simpa [LabeledDAG.read, hv] using hY, hZ⟩
    | some b =>
      cases pre with
      | nil =>
        have h' : b :: D.read vs = a :: post := by simpa [LabeledDAG.read, hv] using h
        obtain ⟨rfl, hTail⟩ := List.cons.inj h'
        exact ⟨[], v, vs, rfl, hv, rfl, hTail⟩
      | cons w ws =>
        have h' : b :: D.read vs = w :: (ws ++ a :: post) := by simpa [LabeledDAG.read, hv] using h
        obtain ⟨rfl, hTail⟩ := List.cons.inj h'
        obtain ⟨ys, u, zs, rfl, hu, hY, hZ⟩ := ih ws hTail
        exact ⟨v :: ys, u, zs, rfl, hu, by simp [LabeledDAG.read, hv, ← hY], hZ⟩

theorem Walk.end_of_snoc {arc : N → N → Prop} {u v w : N} {xs : List N}
    (h : Walk arc u v (xs ++ [w])) : v = w := by
  obtain ⟨_, _, ht⟩ := Walk.append_iff.mp h
  cases ht with
  | cons _ h => cases h; rfl

theorem LabeledDAG.spell_split (D : LabeledDAG N A) {pre post : List A} {a : A}
    (h : D.Spells (pre ++ a :: post)) :
    ∃ u ys zs, D.label u = some a ∧ Walk D.arc D.source u (ys ++ [u]) ∧
      Walk D.arc u D.sink zs ∧ D.read ys = pre ∧ D.read zs = post := by
  obtain ⟨xs, hx, hr⟩ := h
  obtain ⟨ys, u, zs, rfl, hu, hY, hZ⟩ := D.split_emission xs pre post a hr
  change Walk D.arc D.source D.sink (ys ++ u :: zs) at hx
  have hWalk : Walk D.arc D.source D.sink ((ys ++ [u]) ++ zs) := by simpa [List.append_assoc] using hx
  obtain ⟨v, hPre, hPost⟩ := Walk.append_iff.mp hWalk
  cases hPre.end_of_snoc
  exact ⟨u, ys, zs, hu, hPre, hPost, hY, hZ⟩

namespace Hexagons

abbrev Letter := Fin 6 × ℕ

def beforeU (i k s : ℕ) : List Letter := [(2, k), (5, s), (0, i)]
def afterU (j r : ℕ) : List Letter := [(1, j), (4, r)]

def word (i j k l r s : ℕ) : List Letter := beforeU i k s ++ (3, l) :: afterU j r

def tight (i j k : ℕ) : List Letter := word i j k (i + j) (j + k) (k + i)

def Sound (D : LabeledDAG N Letter) : Prop :=
  ∀ i j k l r s, D.Spells (word i j k l r s) → i + j ≤ l ∧ j + k ≤ r ∧ k + i ≤ s

theorem tight_injection {J : Type*} (D : LabeledDAG N Letter) (hSound : Sound D)
    (index : J → ℕ × ℕ × ℕ) (hi : Function.Injective index)
    (hComplete : ∀ j, D.Spells (tight (index j).1 (index j).2.1 (index j).2.2)) :
    ∃ f : J → N, Function.Injective f ∧ ∀ j, D.label (f j) = some (3, (index j).1 + (index j).2.1) := by
  classical
  let i (x : J) := (index x).1
  let j (x : J) := (index x).2.1
  let k (x : J) := (index x).2.2
  have hs (x : J) := D.spell_split (pre := beforeU (i x) (k x) (k x + i x))
    (post := afterU (j x) (j x + k x)) (a := (3, i x + j x)) (hComplete x)
  choose f ys zs hLabel hPre hPost hReadPre hReadPost using hs
  refine ⟨f, ?_, hLabel⟩
  intro x y hEq
  have hSame : i x + j x = i y + j y := by
    have h := hLabel x
    rw [hEq] at h
    have h := h.symm.trans (hLabel y)
    exact congrArg Prod.snd (Option.some.inj h)
  have hPY := hPre y
  have hSY := hPost y
  rw [← hEq] at hPY hSY
  obtain ⟨ha, hb⟩ := D.splice (hLabel x) (hPre x) hPY (hPost x) hSY
  rw [hReadPre x, hReadPost y] at ha
  rw [hReadPre y, hReadPost x] at hb
  have ha' := hSound (i x) (j y) (k x) (i x + j x) (j y + k y) (k x + i x) ha
  have hb' := hSound (i y) (j x) (k y) (i x + j x) (j x + k x) (k y + i y) hb
  have hj : j x = j y := by omega
  have hi' : i x = i y := by omega
  have hk : k x = k y := by omega
  exact hi (Prod.ext hi' (Prod.ext hj hk))

theorem canonical_lower_bound [Fintype N] (D : LabeledDAG N Letter) (m : ℕ) (hSound : Sound D)
    (hComplete : ∀ i j k : Fin m, D.Spells (tight i j k)) : m ^ 3 ≤ Fintype.card N := by
  let index (x : Fin m × Fin m × Fin m) : ℕ × ℕ × ℕ := (x.1, x.2.1, x.2.2)
  have hInj : Function.Injective index := by
    intro x y he
    exact Prod.ext (Fin.ext (congrArg Prod.fst he))
      (Prod.ext (Fin.ext (congrArg (fun z => z.2.1) he)) (Fin.ext (congrArg (fun z => z.2.2) he)))
  obtain ⟨f, hf, _⟩ := tight_injection D hSound index hInj (fun x => hComplete x.1 x.2.1 x.2.2)
  simpa [Nat.pow_succ, Nat.mul_assoc] using Fintype.card_le_of_injective f hf

theorem fixed_anchor_lower_bound [Fintype N] (D : LabeledDAG N Letter) {m : ℕ} (k : Fin m) (hSound : Sound D)
    (hComplete : ∀ i j : Fin m, D.Spells (tight i j k)) : m ^ 2 ≤ Fintype.card N := by
  let index (x : Fin m × Fin m) : ℕ × ℕ × ℕ := (x.1, x.2, k)
  have hInj : Function.Injective index := by
    intro x y he
    exact Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg (fun z => z.2.1) he))
  obtain ⟨f, hf, _⟩ := tight_injection D hSound index hInj (fun x => hComplete x.1 x.2)
  simpa [Nat.pow_succ] using Fintype.card_le_of_injective f hf

end Hexagons
end ConvexLean.PathRepresentation
