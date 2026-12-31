import ConvexLean.CliquePrefix
import Mathlib.Data.Fintype.Fin

/-! Entry points of the ordered output lists from Section 3.3. -/

namespace ConvexLean.CliquePrefix

open OrderedGraph PathRepresentation

variable {n : ℕ} {G : OrderedGraph (Fin n)} (groups : Groups G)

def OutputOrdered : Prop :=
  ∀ (v : Fin n) ⦃a b : Fin n⦄, G.edge v a → G.edge v b → a ≤ b →
    groups.output v a ≤ groups.output v b

open Classical in
noncomputable def compatibleOutputs (x v : Fin n) : Finset (Fin n) :=
  (Finset.univ.filter fun y => G.edge v y ∧ G.edge x y).image (groups.output v)

/-- With no compatible output, the entry is past the end of the list. -/
noncomputable def firstOutput (x v : Fin n) : WithTop (Fin n) :=
  (compatibleOutputs groups x v).min

theorem firstOutput_iff (hX : G.Capped) (hOrder : OutputOrdered groups)
    {x v w : Fin n} (hx : G.edge x v) (hw : G.edge v w) :
    firstOutput groups x v ≤ (groups.output v w : WithTop (Fin n)) ↔ G.edge x w := by
  classical
  constructor
  · intro h
    have hn : firstOutput groups x v ≠ ⊤ := by
      intro he
      rw [he] at h
      exact WithTop.not_top_le_coe _ h
    obtain ⟨i, hi⟩ := WithTop.ne_top_iff_exists.mp hn
    have hm : i ∈ compatibleOutputs groups x v := Finset.mem_of_min hi.symm
    obtain ⟨y, hy, hiy⟩ := Finset.mem_image.mp hm
    obtain ⟨hvy, hxy⟩ := (Finset.mem_filter.mp hy).2
    rw [← hi, ← hiy, WithTop.coe_le_coe] at h
    rcases h.eq_or_lt with he | hl
    · exact (groups.same_column hx hvy hw he).mp hxy
    · have hyw : y < w := by
        by_contra! hwy
        exact (not_le_of_gt hl) (hOrder v hw hvy hwy)
      exact G.row_suffix hX hx hvy hyw hw hxy
  · intro h
    apply Finset.min_le
    exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, h⟩, rfl⟩

theorem firstOutput_mono {x x' v : Fin n} (hX : G.Capped) (hxx : x < x')
    (hx : G.edge x v) (hx' : G.edge x' v) :
    firstOutput groups x v ≤ firstOutput groups x' v := by
  classical
  apply Finset.min_mono
  intro i hi
  obtain ⟨w, hw, he⟩ := Finset.mem_image.mp hi
  obtain ⟨hvw, hxw⟩ := (Finset.mem_filter.mp hw).2
  exact Finset.mem_image.mpr
    ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw, G.column_prefix hX hxx hx hx' hvw hxw⟩, he⟩

namespace SuffixList

def step (count a b : ℕ) : Prop := b = a + 1 ∧ b < count

def Route (count start stop : ℕ) (xs : List ℕ) : Prop :=
  Walk (step count) start stop xs ∧ stop < count

private theorem walk_shape {count a b : ℕ} {xs : List ℕ} (h : Walk (step count) a b xs) :
    a ≤ b ∧ xs = List.range' (a + 1) (b - a) := by
  induction h with
  | nil => simp
  | @cons a v b vs hStep _ ih =>
    rcases hStep with ⟨rfl, _⟩
    have he : b - a = (b - (a + 1)) + 1 := by omega
    refine ⟨by omega, ?_⟩
    rw [he, List.range'_succ, ih.2]

private theorem walk_range (count : ℕ) (a d : ℕ) (h : a + d < count) :
    Walk (step count) a (a + d) (List.range' (a + 1) d) := by
  induction d generalizing a with
  | zero => exact .nil _
  | succ d ih =>
    have he : a + (d + 1) = (a + 1) + d := by omega
    change Walk (step count) a (a + (d + 1)) (List.range' (a + 1) (d + 1))
    rw [he, List.range'_succ]
    exact .cons ⟨rfl, by omega⟩ (ih (a + 1) (by omega))

/-- A forward choice list has exactly one route to each output in its suffix. -/
theorem route_iff {count start stop : ℕ} {xs : List ℕ} :
    Route count start stop xs ↔
      start ≤ stop ∧ stop < count ∧ xs = List.range' (start + 1) (stop - start) := by
  constructor
  · rintro ⟨h, hstop⟩
    obtain ⟨hs, he⟩ := walk_shape h
    exact ⟨hs, hstop, he⟩
  · rintro ⟨hs, hstop, rfl⟩
    have he : start + (stop - start) = stop := by omega
    refine ⟨?_, hstop⟩
    simpa only [he] using walk_range count start (stop - start) (by omega)

theorem unique_exit {count start stop : ℕ} (hstart : start ≤ stop) (hstop : stop < count) :
    ∃! xs, Route count start stop xs :=
  ⟨_, route_iff.mpr ⟨hstart, hstop, rfl⟩, fun _ h => (route_iff.mp h).2.2⟩

end SuffixList
end ConvexLean.CliquePrefix
