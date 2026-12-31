import ConvexLean.CutProgram
import ConvexLean.RayMerge

/-! Bottom-up lists of marked key blocks for the offline time tree. -/
namespace ConvexLean.CutSchedule.OfflineTimeTree

open Cost (Counted)

def keysAt : Option Operation → List ℕ
  | none => []
  | some (.write _ j _) => [j]
  | some (.query _ lo hi) => squash [min lo (hi - 1), max lo (hi - 1)]

theorem keysAt_order (op : Option Operation) : (keysAt op).Pairwise (· < ·) := by
  cases op with
  | none => simp [keysAt]
  | some op =>
    cases op with
    | write => simp [keysAt]
    | query => apply squash_ascending; simp [le_trans (min_le_left _ _) (le_max_left _ _)]

inductive Tree
  | leaf (op : Option Operation)
  | fork (keys : List ℕ) (left right : Tree)

def Tree.keys : Tree → List ℕ
  | .leaf op => keysAt op
  | .fork keys _ _ => keys

def Tree.q : Tree → ℕ
  | .leaf op => (keysAt op).length
  | .fork keys left right => keys.length + left.q + right.q

def Tree.nodes : Tree → ℕ
  | .leaf _ => 1
  | .fork _ left right => left.nodes + right.nodes + 1

def build (atTime : ℕ → Option Operation) (base : ℕ) : ℕ → Counted Tree
  | 0 => ⟨.leaf (atTime base), 16⟩
  | h+1 =>
    let l := build atTime base h
    let r := build atTime (base + 2 ^ h) h
    let joined := RayMerge.merge l.out.keys r.out.keys
    let parents := squash (joined.out.map (· / 2))
    ⟨.fork parents l.out r.out,
      l.steps + r.steps + joined.steps + 8 * (l.out.keys.length + r.out.keys.length) + 24⟩

theorem build_order (atTime : ℕ → Option Operation) (base h : ℕ) :
    (build atTime base h).out.keys.Pairwise (· < ·) := by
  induction h generalizing base with
  | zero => exact keysAt_order (atTime base)
  | succ h ih =>
    let l := (build atTime base h).out.keys
    let r := (build atTime (base + 2 ^ h) h).out.keys
    change (squash ((RayMerge.merge l r).out.map (· / 2))).Pairwise (· < ·)
    apply squash_ascending
    rw [List.pairwise_map]
    exact (RayMerge.merge_spec l r (ih base) (ih (base + 2 ^ h))).1.imp
      (fun h => Nat.div_le_div_right h.le)

def Occupied (atTime : ℕ → Option Operation) (base h j : ℕ) : Prop :=
  ∃ i, base ≤ i ∧ i < base + 2 ^ h ∧ ∃ key ∈ keysAt (atTime i), key / 2 ^ h = j

theorem build_keys (atTime : ℕ → Option Operation) (base h j : ℕ) :
    j ∈ (build atTime base h).out.keys ↔ Occupied atTime base h j := by
  induction h generalizing base j with
  | zero =>
    change j ∈ keysAt (atTime base) ↔ _
    constructor
    · intro hj
      exact ⟨base, le_rfl, by simp, j, hj, by simp⟩
    · rintro ⟨i, hLo, hHi, key, hKey, hDiv⟩
      have he : i = base := by simp only [Nat.pow_zero] at hHi; omega
      subst i
      have hk : key = j := by simpa using hDiv
      exact hk ▸ hKey
  | succ h ih =>
    let l := (build atTime base h).out.keys
    let r := (build atTime (base + 2 ^ h) h).out.keys
    have hMerge := (RayMerge.merge_spec l r (build_order atTime base h)
      (build_order atTime (base + 2 ^ h) h)).2.1
    have hM (k : ℕ) : k ∈ (RayMerge.merge l r).out ↔ k ∈ l ∨ k ∈ r := by
      rw [← List.mem_toFinset, hMerge, Finset.mem_union, List.mem_toFinset, List.mem_toFinset]
    change j ∈ squash ((RayMerge.merge l r).out.map (· / 2)) ↔ _
    rw [squash_mem, List.mem_map]
    constructor
    · rintro ⟨k, hk, rfl⟩
      rcases (hM k).mp hk with hk | hk
      · obtain ⟨i, hLo, hHi, x, hx, hDiv⟩ := (ih base k).mp hk
        exact ⟨i, hLo, by rw [Nat.pow_succ]; omega, x, hx,
          by rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, hDiv]⟩
      · obtain ⟨i, hLo, hHi, x, hx, hDiv⟩ := (ih (base + 2 ^ h) k).mp hk
        exact ⟨i, by omega, by rw [Nat.pow_succ]; omega, x, hx,
          by rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, hDiv]⟩
    · rintro ⟨i, hLo, hHi, x, hx, hDiv⟩
      refine ⟨x / 2 ^ h, (hM _).mpr ?_, ?_⟩
      · by_cases hLeft : i < base + 2 ^ h
        · exact Or.inl ((ih base _).mpr ⟨i, hLo, hLeft, x, hx, rfl⟩)
        · exact Or.inr ((ih (base + 2 ^ h) _).mpr ⟨i, by omega, by rw [Nat.pow_succ] at hHi; omega, x, hx, rfl⟩)
      · rwa [Nat.div_div_eq_div_mul, ← Nat.pow_succ]

theorem build_nodes (atTime : ℕ → Option Operation) (base h : ℕ) :
    (build atTime base h).out.nodes = 2 * 2 ^ h - 1 := by
  induction h generalizing base with
  | zero => rfl
  | succ h ih =>
    have hp : 0 < (2 : ℕ) ^ h := Nat.pow_pos (by decide)
    simp only [build, Tree.nodes, ih, Nat.pow_succ]
    omega

theorem build_steps (atTime : ℕ → Option Operation) (base h : ℕ) :
    let b := build atTime base h
    b.steps + 24 * b.out.keys.length ≤ 24 * b.out.q + 28 * b.out.nodes := by
  induction h generalizing base with
  | zero => simp [build, Tree.keys, Tree.q, Tree.nodes]; omega
  | succ h ih =>
    let l := build atTime base h
    let r := build atTime (base + 2 ^ h) h
    let joined := RayMerge.merge l.out.keys r.out.keys
    let parents := squash (joined.out.map (· / 2))
    have hL := ih base
    have hR := ih (base + 2 ^ h)
    have hMerge : joined.steps ≤ 16 * (l.out.keys.length + r.out.keys.length) + 4 :=
      (RayMerge.merge_spec _ _ (build_order atTime base h) (build_order atTime (base + 2 ^ h) h)).2.2
    change l.steps + r.steps + joined.steps + 8 * (l.out.keys.length + r.out.keys.length) + 24 +
      24 * parents.length ≤ 24 * (parents.length + l.out.q + r.out.q) +
        28 * (l.out.nodes + r.out.nodes + 1)
    change l.steps + 24 * l.out.keys.length ≤ 24 * l.out.q + 28 * l.out.nodes at hL
    change r.steps + 24 * r.out.keys.length ≤ 24 * r.out.q + 28 * r.out.nodes at hR
    omega

end ConvexLean.CutSchedule.OfflineTimeTree
