import ConvexLean.PathRepresentation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod

/-! A bounded label counter restricts a DAG to a prescribed polygon size. -/

namespace ConvexLean.PathRepresentation.LabeledDAG

variable {N A : Type*} (D : LabeledDAG N A)

def labelCost (v : N) : ℕ := if (D.label v).isSome then 1 else 0

def exactLength (k : ℕ) : LabeledDAG (N × Fin (k + 1)) A where
  arc a b := D.arc a.1 b.1 ∧ b.2.val = a.2.val + D.labelCost b.1
  rank a := D.rank a.1
  advances h := D.advances h.1
  label a := D.label a.1
  source := (D.source, ⟨0, Nat.succ_pos _⟩)
  sink := (D.sink, ⟨k, Nat.lt_succ_self _⟩)
  source_ne_sink h := D.source_ne_sink (congrArg Prod.fst h)
  source_empty := D.source_empty
  sink_empty := D.sink_empty

theorem exactLength_read (k : ℕ) (xs : List (N × Fin (k + 1))) :
    (D.exactLength k).read xs = D.read (xs.map Prod.fst) := by
  rw [LabeledDAG.read, LabeledDAG.read, List.filterMap_map]
  rfl

theorem read_cons_length (y : N) (ys : List N) :
    (D.read (y :: ys)).length = D.labelCost y + (D.read ys).length := by
  unfold LabeledDAG.read labelCost
  cases h : D.label y <;> simp [h, Nat.add_comm]

theorem exactLength_walk {k : ℕ} {a b : N × Fin (k + 1)} {xs : List (N × Fin (k + 1))}
    (h : Walk (D.exactLength k).arc a b xs) :
    Walk D.arc a.1 b.1 (xs.map Prod.fst) ∧ b.2.val = a.2.val + (D.read (xs.map Prod.fst)).length := by
  induction h with
  | nil => exact ⟨.nil _, (Nat.add_zero _).symm⟩
  | @cons x y z ys hArc _ ih =>
    refine ⟨.cons hArc.1 ih.1, ?_⟩
    have hPos := hArc.2
    have he := ih.2
    rw [List.map_cons, D.read_cons_length]
    omega

theorem exactLength_lift {k : ℕ} {a b : N} {xs : List N} (h : Walk D.arc a b xs) (available : ℕ)
    (hBudget : available + (D.read xs).length ≤ k) :
    ∃ ys : List (N × Fin (k + 1)), ys.map Prod.fst = xs ∧
      Walk (D.exactLength k).arc (a, ⟨available, by omega⟩)
        (b, ⟨available + (D.read xs).length, Nat.lt_succ_of_le hBudget⟩) ys := by
  induction h generalizing available with
  | nil a =>
    have hZero : (D.read ([] : List N)).length = 0 := rfl
    have ha : available ≤ k := by omega
    refine ⟨[], rfl, ?_⟩
    convert (Walk.nil (arc := (D.exactLength k).arc) (a, ⟨available, Nat.lt_succ_of_le ha⟩)) using 1
    simp [hZero]
  | @cons x y z ys hArc _ ih =>
    let next := available + D.labelCost y
    have hNext : next + (D.read ys).length ≤ k := by rw [D.read_cons_length] at hBudget; dsimp [next]; omega
    obtain ⟨tail, hProj, hTail⟩ := ih next hNext
    let y' := (y, (⟨next, by omega⟩ : Fin (k + 1)))
    refine ⟨y' :: tail, by simp [y', hProj], ?_⟩
    have hEnd : (⟨next + (D.read ys).length, Nat.lt_succ_of_le hNext⟩ : Fin (k + 1)) =
        ⟨available + (D.read (y :: ys)).length, Nat.lt_succ_of_le hBudget⟩ :=
      Fin.ext (by
        change next + (D.read ys).length = available + (D.read (y :: ys)).length
        rw [D.read_cons_length]
        dsimp [next]
        omega)
    simpa only [hEnd] using (Walk.cons (show (D.exactLength k).arc (x, ⟨available, by omega⟩) y' from ⟨hArc, rfl⟩) hTail)

theorem exactLength_spells {k : ℕ} {w : List A} :
    (D.exactLength k).Spells w ↔ D.Spells w ∧ w.length = k := by
  constructor
  · rintro ⟨xs, hPath, hRead⟩
    rw [D.exactLength_read] at hRead
    have h := D.exactLength_walk hPath
    refine ⟨⟨xs.map Prod.fst, h.1, hRead⟩, ?_⟩
    rw [← hRead]
    have he := h.2
    change k = 0 + (D.read (xs.map Prod.fst)).length at he
    simpa only [Nat.zero_add] using he.symm
  · rintro ⟨⟨xs, hPath, hRead⟩, hLen⟩
    have he : (D.read xs).length = k := by rw [hRead, hLen]
    obtain ⟨ys, hProj, hWalk⟩ := D.exactLength_lift (k := k) hPath 0 (by simp [he])
    refine ⟨ys, ?_, ?_⟩
    · simpa only [LabeledDAG.Path, exactLength, he, Nat.zero_add] using hWalk
    · rw [D.exactLength_read, hProj, hRead]

private theorem exactLength_unique_walk {k : ℕ} {a b : N × Fin (k + 1)} {xs ys : List (N × Fin (k + 1))}
    (hx : Walk (D.exactLength k).arc a b xs) (hy : Walk (D.exactLength k).arc a b ys)
    (he : xs.map Prod.fst = ys.map Prod.fst) : xs = ys := by
  induction hx generalizing ys with
  | nil => simpa using he.symm
  | @cons s u t us hArc _ ih =>
    cases hy with
    | nil => simp at he
    | @cons _ v _ vs hArc' hTail' =>
      obtain ⟨hHead, hTail⟩ := List.cons.inj he
      have hv : u = v := Prod.ext hHead (Fin.ext (hArc.2.trans (by rw [hHead, ← hArc'.2])))
      subst v
      exact congrArg (List.cons u) (ih hTail' hTail)

theorem exactLength_unambiguous {k : ℕ} (hD : D.Unambiguous) : (D.exactLength k).Unambiguous := by
  intro xs ys hx hy hRead
  apply D.exactLength_unique_walk hx hy
  exact hD _ _ (D.exactLength_walk hx).1 (D.exactLength_walk hy).1 (by simpa only [D.exactLength_read] using hRead)

open scoped Classical in
theorem exactLength_arc_count [Fintype N] (k : ℕ) :
    (Finset.univ.filter (fun e : (N × Fin (k + 1)) × (N × Fin (k + 1)) => (D.exactLength k).arc e.1 e.2)).card ≤
      (k + 1) * (Finset.univ.filter (fun e : N × N => D.arc e.1 e.2)).card := by
  classical
  let sourceSet := Finset.univ.filter (fun e : (N × Fin (k + 1)) × (N × Fin (k + 1)) => (D.exactLength k).arc e.1 e.2)
  let targetSet := (Finset.univ : Finset (Fin (k + 1))).product (Finset.univ.filter (fun e : N × N => D.arc e.1 e.2))
  let encode (e : (N × Fin (k + 1)) × (N × Fin (k + 1))) := (e.1.2, e.1.1, e.2.1)
  have hCard := Finset.card_le_card_of_injOn (s := sourceSet) (t := targetSet) encode (by
    intro e he
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.1⟩⟩) (by
      rintro ⟨⟨a, i⟩, ⟨b, j⟩⟩ h₁ ⟨⟨c, p⟩, ⟨d, q⟩⟩ h₂ he
      have hab := (Finset.mem_filter.mp h₁).2.2
      have hcd := (Finset.mem_filter.mp h₂).2.2
      obtain ⟨rfl, hPair⟩ := Prod.mk.inj he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
      have hj : j = q := Fin.ext (hab.trans hcd.symm)
      subst q
      rfl)
  simpa [sourceSet, targetSet] using hCard

open scoped Classical in
theorem exactLength_size [Fintype N] (k : ℕ) :
    let V := N × Fin (k + 1)
    Fintype.card V + (Finset.univ.filter (fun e : V × V => (D.exactLength k).arc e.1 e.2)).card ≤
      (k + 1) * (Fintype.card N + (Finset.univ.filter (fun e : N × N => D.arc e.1 e.2)).card) := by
  have h := D.exactLength_arc_count k
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm (Fintype.card N) (k + 1)]
  rw [Nat.mul_add]
  exact Nat.add_le_add_left h _

end ConvexLean.PathRepresentation.LabeledDAG
