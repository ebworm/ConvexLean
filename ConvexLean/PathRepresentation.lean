import Mathlib.Data.List.Nodup

/-! Labeled acyclic path representations (Definition 3.2 and Lemma 3.3).
A walk records the destinations of its arcs, so concatenation counts a shared
endpoint only once when reading the labels. -/

namespace ConvexLean.PathRepresentation

variable {N A : Type*} {arc : N → N → Prop}

inductive Walk (arc : N → N → Prop) : N → N → List N → Prop
  | nil (u : N) : Walk arc u u []
  | cons {u v w : N} {vs : List N} : arc u v → Walk arc v w vs → Walk arc u w (v :: vs)

namespace Walk

theorem append {a b c : N} {xs ys : List N} (hx : Walk arc a b xs) (hy : Walk arc b c ys) :
    Walk arc a c (xs ++ ys) := by
  induction hx with
  | nil => exact hy
  | cons h _ ih => exact .cons h (ih hy)

theorem append_iff {a c : N} {xs ys : List N} :
    Walk arc a c (xs ++ ys) ↔ ∃ b, Walk arc a b xs ∧ Walk arc b c ys := by
  constructor
  · intro h
    induction xs generalizing a with
    | nil => exact ⟨a, .nil _, h⟩
    | cons v vs ih =>
      cases h with
      | cons hav ht =>
        obtain ⟨b, h₁, h₂⟩ := ih ht
        exact ⟨b, .cons hav h₁, h₂⟩
  · rintro ⟨_, hx, hy⟩
    exact hx.append hy

theorem rank_lt_of_mem (rank : N → ℕ) (hRank : ∀ {u v}, arc u v → rank u < rank v)
    {a b : N} {xs : List N} (h : Walk arc a b xs) {x : N} (hx : x ∈ xs) : rank a < rank x := by
  induction h with
  | nil => simp at hx
  | cons hArc _ ih =>
    rcases List.mem_cons.mp hx with rfl | ht
    · exact hRank hArc
    · exact Nat.lt_trans (hRank hArc) (ih ht)

theorem nodup_of_rank (rank : N → ℕ) (hRank : ∀ {u v}, arc u v → rank u < rank v)
    {a b : N} {xs : List N} (h : Walk arc a b xs) : (a :: xs).Nodup := by
  induction h with
  | nil => simp
  | @cons u v w vs hArc hTail ih =>
    refine List.nodup_cons.mpr ⟨?_, ih⟩
    intro hu
    exact Nat.lt_irrefl _ ((hTail.cons hArc).rank_lt_of_mem rank hRank hu)

end Walk

structure LabeledDAG (N A : Type*) where
  arc : N → N → Prop
  rank : N → ℕ
  advances : ∀ {u v}, arc u v → rank u < rank v
  label : N → Option A
  source : N
  sink : N
  source_ne_sink : source ≠ sink
  source_empty : label source = none
  sink_empty : label sink = none

namespace LabeledDAG

variable (D : LabeledDAG N A)

def read (xs : List N) : List A := xs.filterMap D.label

def Path (xs : List N) : Prop := Walk D.arc D.source D.sink xs

def Spells (word : List A) : Prop := ∃ xs, D.Path xs ∧ D.read xs = word

def Represents (language : List A → Prop) : Prop := ∀ w, D.Spells w ↔ language w

def Unambiguous : Prop := ∀ xs ys, D.Path xs → D.Path ys → D.read xs = D.read ys → xs = ys

theorem path_nodup {xs : List N} (h : D.Path xs) : (D.source :: xs).Nodup :=
  h.nodup_of_rank D.rank D.advances

/-- Swapping suffixes at the same labeled vertex gives two source-to-sink paths.
The two prefix lists stop immediately before that vertex. -/
theorem splice {m : N} {letter : A} {pre₁ pre₂ post₁ post₂ : List N}
    (hm : D.label m = some letter)
    (hpre₁ : Walk D.arc D.source m (pre₁ ++ [m]))
    (hpre₂ : Walk D.arc D.source m (pre₂ ++ [m]))
    (hpost₁ : Walk D.arc m D.sink post₁) (hpost₂ : Walk D.arc m D.sink post₂) :
    D.Spells (D.read pre₁ ++ letter :: D.read post₂) ∧
      D.Spells (D.read pre₂ ++ letter :: D.read post₁) := by
  constructor
  · exact ⟨_, hpre₁.append hpost₂, by simp [read, hm]⟩
  · exact ⟨_, hpre₂.append hpost₁, by simp [read, hm]⟩

end LabeledDAG
end ConvexLean.PathRepresentation
