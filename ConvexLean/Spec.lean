import Mathlib.Analysis.Convex.Independent
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-! Draft mathematical interface for Definition 1.1, ordinary branch.
    n may be zero. No general-position hypothesis. -/
noncomputable section
namespace ConvexLean

abbrev Point := ℝ × ℝ

structure Input (n : ℕ) where
  pt : Fin n → Point
  distinct : Function.Injective pt

def orient (a b c : Point) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

def InConvexPosition (S : Set Point) : Prop :=
  ConvexIndependent ℝ ((↑) : S → Point)

theorem position_iff (S : Set Point) :
    InConvexPosition S ↔ ∀ x ∈ S, x ∉ convexHull ℝ (S \ {x}) :=
  convexIndependent_set_iff_notMem_convexHull_sdiff

theorem position_iff_extreme (S : Set Point) (hS : S.Finite) :
    InConvexPosition S ↔ (convexHull ℝ S).extremePoints ℝ = S := by
  constructor
  · intro h
    refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
    intro x hx
    by_contra hn
    apply (position_iff S).mp h x hx
    have hs : (convexHull ℝ S).extremePoints ℝ ⊆ S \ {x} := by
      intro y hy
      refine ⟨extremePoints_convexHull_subset hy, ?_⟩
      intro he
      have hyx : y = x := he
      exact hn (hyx ▸ hy)
    have hc := closure_convexHull_extremePoints (hS.isCompact_convexHull ℝ)
      (convex_convexHull ℝ S)
    have hx' := subset_convexHull ℝ S hx
    rw [← hc] at hx'
    have hfin : (S \ {x}).Finite := hS.subset Set.sdiff_subset
    exact closure_minimal (convexHull_mono hs) (hfin.isClosed_convexHull ℝ) hx'
  · intro h
    have he := (convex_convexHull ℝ S).convexIndependent_extremePoints
    rw [h] at he
    exact he

variable {n : ℕ}

def pts (P : Input n) (s : Finset (Fin n)) : Set Point :=
  P.pt '' (s : Set (Fin n))

/-- The closing copy of the first point is omitted. For length ≤ 2 the
    triple condition is vacuous. Equivalence to a boundary traversal is a goal. -/
def CCW (P : Input n) (vs : List (Fin n)) : Prop :=
  ∀ a b c, List.Sublist [a, b, c] vs → 0 < orient (P.pt a) (P.pt b) (P.pt c)

structure Optimal (P : Input n) (vs : List (Fin n)) : Prop where
  nodup : vs.Nodup
  order : CCW P vs
  valid : InConvexPosition (pts P vs.toFinset)
  best : ∀ s : Finset (Fin n), InConvexPosition (pts P s) → s.card ≤ vs.length

end ConvexLean
