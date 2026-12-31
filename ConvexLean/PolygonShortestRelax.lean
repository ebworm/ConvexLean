import ConvexLean.PolygonDirectVisibilityTable
import ConvexLean.VisibilityDeltaGeodesic

/-! Counted all-neighbor relaxation for shortest walks to one fixed target. -/
namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)

noncomputable section

structure WalkChoice (n : ℕ) where
  path : List (Fin n)
  distance : ℝ
  hops : ℕ

def WalkChoice.key {n : ℕ} (w : WalkChoice n) : ℝ ×ₗ ℕ := toLex (w.distance, w.hops)

def WalkChoice.prepend {n : ℕ} (P : Input n) (a b : Fin n) (tail : WalkChoice n) : WalkChoice n :=
  ⟨b :: tail.path, euclideanDistance (P.pt a) (P.pt b) + tail.distance, tail.hops + 1⟩

private def preferWalk {n : ℕ} : Option (WalkChoice n) → Option (WalkChoice n) → Option (WalkChoice n)
  | none, b => b
  | a, none => a
  | some a, some b => if a.key ≤ b.key then some a else some b

def LeastWalkChoice {n : ℕ} (eligible : WalkChoice n → Prop) : Option (WalkChoice n) → Prop
  | none => ∀ w, ¬ eligible w
  | some best => eligible best ∧ ∀ w, eligible w → best.key ≤ w.key

theorem leastWalkChoice_congr {n : ℕ} {A B : WalkChoice n → Prop} {w : Option (WalkChoice n)}
    (hEq : ∀ u, A u ↔ B u) (h : LeastWalkChoice A w) : LeastWalkChoice B w := by
  cases w with
  | none => exact fun u hu => h u ((hEq u).mpr hu)
  | some best => exact ⟨(hEq best).mp h.1, fun u hu => h.2 u ((hEq u).mpr hu)⟩

private theorem leastWalkChoice_single {n : ℕ} (w : Option (WalkChoice n)) : LeastWalkChoice (fun u => w = some u) w := by
  cases w with
  | none => simp [LeastWalkChoice]
  | some best =>
    refine ⟨rfl, fun w hw => ?_⟩
    have he := Option.some.inj hw
    subst w
    exact le_rfl

private theorem preferWalk_least {n : ℕ} {A B : WalkChoice n → Prop} {a b : Option (WalkChoice n)}
    (ha : LeastWalkChoice A a) (hb : LeastWalkChoice B b) : LeastWalkChoice (fun w => A w ∨ B w) (preferWalk a b) := by
  cases a with
  | none =>
    cases b with
    | none => exact fun w h => h.elim (ha w) (hb w)
    | some b => exact ⟨Or.inr hb.1, fun w hw => hb.2 w (hw.resolve_left (ha w))⟩
  | some a =>
    cases b with
    | none => exact ⟨Or.inl ha.1, fun w hw => ha.2 w (hw.resolve_right (hb w))⟩
    | some b =>
      by_cases he : a.key ≤ b.key
      · simp only [preferWalk, ite_eq_left he]
        exact ⟨Or.inl ha.1, fun w hw => hw.elim (ha.2 w) (fun h => he.trans (hb.2 w h))⟩
      · simp only [preferWalk, ite_eq_right he]
        exact ⟨Or.inr hb.1, fun w hw => hw.elim (fun h => (le_of_not_ge he).trans (ha.2 w h)) (hb.2 w)⟩

variable {n : ℕ} {P : Input n} {R : Set Point}

abbrev WalkTable (n : ℕ) := Vector (Option (WalkChoice n)) n

def extendAt (sight : SightTable P R) (old : WalkTable n) (a b : Fin n) : Option (WalkChoice n) :=
  if sight.entries[a.val][b.val] then old[b.val].map (WalkChoice.prepend P a b) else none

private def leastExtension (sight : SightTable P R) (old : WalkTable n) (a : Fin n) :
    List (Fin n) → Counted (Option (WalkChoice n))
  | [] => ⟨none, 4⟩
  | b :: tail =>
    let rest := leastExtension sight old a tail
    ⟨preferWalk (extendAt sight old a b) rest.out, rest.steps + 48⟩

private theorem leastExtension_least (sight : SightTable P R) (old : WalkTable n) (a : Fin n) (sites : List (Fin n)) :
    LeastWalkChoice (fun w => ∃ b ∈ sites, extendAt sight old a b = some w) (leastExtension sight old a sites).out := by
  induction sites with
  | nil => simp [leastExtension, LeastWalkChoice]
  | cons b tail ih =>
    refine leastWalkChoice_congr (fun w => ?_) (preferWalk_least (leastWalkChoice_single (extendAt sight old a b)) ih)
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]

private theorem leastExtension_steps (sight : SightTable P R) (old : WalkTable n) (a : Fin n) (sites : List (Fin n)) :
    (leastExtension sight old a sites).steps = 48 * sites.length + 4 := by
  induction sites with
  | nil => rfl
  | cons b tail ih => simp only [leastExtension, ih, List.length_cons, Nat.mul_succ]

def relaxWalks (sight : SightTable P R) (old : WalkTable n) : Counted (WalkTable n) :=
  let sites := List.finRange n
  let next := Vector.ofFn fun a : Fin n => preferWalk old[a.val] (leastExtension sight old a sites).out
  ⟨next, (48 * n + 16) * n + 8 * n + 4⟩

theorem relaxWalks_least (sight : SightTable P R) (old : WalkTable n) (a : Fin n) :
    LeastWalkChoice (fun w => old[a.val] = some w ∨ ∃ b, extendAt sight old a b = some w)
      (relaxWalks sight old).out[a.val] := by
  have h := preferWalk_least (leastWalkChoice_single old[a.val]) (leastExtension_least sight old a (List.finRange n))
  simpa only [relaxWalks, Vector.getElem_ofFn, List.mem_finRange, true_and] using h

end
end ConvexLean.PolygonVisibility.ParentJournal
