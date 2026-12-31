import ConvexLean.RayDyadicReverse

/-! Read a dyadic block from the already prepared terrain directory. -/

namespace ConvexLean.RayPreprocess

open RaySearch RayLayout
open Cost (Counted)

variable {V : Type*} [LinearOrder V]

def descendRaw {T : Terrain V} (slot : ℕ → Option V) (d : ℕ) :
    (k base : ℕ) → Directory T (padded slot base (d + k)) →
    (i : Fin (2 ^ k)) → Directory T (padded slot (base + i.val * 2 ^ d) d)
  | 0, base, dir, i => by
    have h : base + i.val * 2 ^ d = base := by
      have hi : i.val < 1 := i.isLt
      have he : i.val = 0 := by omega
      simp
    exact h.symm ▸ dir
  | k + 1, base, .fork _ l r, i =>
    if hLeft : i.val < 2 ^ k then
      descendRaw slot d k base l ⟨i.val, hLeft⟩
    else
      have he : i.val - 2 ^ k < 2 ^ k := by
        have hi : i.val < 2 ^ k + 2 ^ k := by simpa only [Nat.pow_succ, Nat.mul_two] using i.isLt
        omega
      let a := descendRaw slot d k (base + 2 ^ (d + k)) r ⟨i.val - 2 ^ k, he⟩
      have hBase : base + 2 ^ (d + k) + (i.val - 2 ^ k) * 2 ^ d = base + i.val * 2 ^ d := by
        rw [Nat.pow_add, Nat.mul_comm (2 ^ d) (2 ^ k), Nat.add_assoc, ← Nat.add_mul,
          Nat.add_sub_cancel' (Nat.le_of_not_gt hLeft)]
      hBase ▸ a

/-- The traversal reads one directory fork at each of the `k` levels. -/
def descend {T : Terrain V} (slot : ℕ → Option V) (d k base : ℕ)
    (dir : Directory T (padded slot base (d + k))) (i : Fin (2 ^ k)) :
    Counted (Directory T (padded slot (base + i.val * 2 ^ d) d)) :=
  ⟨descendRaw slot d k base dir i, 12 * k + 6⟩

theorem descend_steps {T : Terrain V} (slot : ℕ → Option V) (d k base : ℕ)
    (dir : Directory T (padded slot base (d + k))) (i : Fin (2 ^ k)) :
    (descend slot d k base dir i).steps = 12 * k + 6 := rfl

end ConvexLean.RayPreprocess
