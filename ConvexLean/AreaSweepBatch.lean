import ConvexLean.AreaSweepEdit

/-! Process a row of starts or stops at its comparison abscissa. -/
namespace ConvexLean.AreaEnvelope

open BalancedStatus (Balanced size)
open Cost (Counted)
open MeetingTree (Tree)
open scoped Classical

noncomputable section

variable {n : ℕ}

private def batchBands (edit : Fin n → Tree n → Counted (Tree n)) : List (Fin n) → Tree n → Counted (Tree n)
  | [], tree => ⟨tree, 4⟩
  | u :: todo, tree =>
    let here := edit u tree
    let rest := batchBands edit todo here.out
    ⟨rest.out, here.steps + rest.steps + 8⟩

def removeSweepBands (P : Input n) (bands : Fin n → SweepBand) (x : ℝ) : List (Fin n) → Tree n → Counted (Tree n) :=
  batchBands (eraseSweepBand P bands x)

def addSweepBands (P : Input n) (bands : Fin n → SweepBand) (x : ℝ) : List (Fin n) → Tree n → Counted (Tree n) :=
  batchBands (insertSweepBand P bands x)

private theorem sweepTree_log {P : Input n} {bands : Fin n → SweepBand} {x : ℝ} {tree : Tree n}
    (h : Balanced P tree) (hOrder : SweepOrder bands x tree) : (size tree).log2 ≤ n.log2 := by
  have hDistinct : tree.lines.Nodup := List.nodup_iff_pairwise_ne.mpr
    (hOrder.imp fun hlt hEq => by subst_vars; exact (lt_irrefl _ hlt))
  have hCap : size tree ≤ n := by
    rw [h.size_eq, ← List.toFinset_card_of_nodup hDistinct]
    simpa using Finset.card_le_univ tree.lines.toFinset
  by_cases he : size tree = 0
  · simp [he]
  · exact (Nat.le_log2 ((Nat.pos_of_ne_zero he).trans_le hCap).ne').mpr ((Nat.log2_self_le he).trans hCap)

theorem removeSweepBands_verified (P : Input n) (bands : Fin n → SweepBand) (x : ℝ)
    (ids : List (Fin n)) (tree : Tree n) (h : Balanced P tree) (hOrder : SweepOrder bands x tree)
    (hIds : ids.Nodup) (hPresent : ∀ v ∈ ids, v ∈ tree.lines) :
    let r := removeSweepBands P bands x ids tree
    Balanced P r.out ∧ SweepOrder bands x r.out ∧
      (∀ v, v ∈ r.out.lines ↔ v ∈ tree.lines ∧ v ∉ ids) ∧
      r.steps ≤ ids.length * (640 * n.log2 + 412) + 4 := by
  induction ids generalizing tree with
  | nil => simpa [removeSweepBands, batchBands] using And.intro h hOrder
  | cons u rest ih =>
    let here := eraseSweepBand P bands x u tree
    let later := removeSweepBands P bands x rest here.out
    obtain ⟨hNext, hNewOrder, hRemoved⟩ := eraseSweepBand_verified P bands x u tree h hOrder (hPresent u List.mem_cons_self)
    obtain ⟨hNo, hTail⟩ := List.nodup_cons.mp hIds
    have hRest (v : Fin n) (hv : v ∈ rest) : v ∈ here.out.lines :=
      (hRemoved v).mpr ⟨fun he => hNo (he ▸ hv), hPresent v (List.mem_cons_of_mem _ hv)⟩
    obtain ⟨hBalanced, hOrdered, hMember, hLater⟩ := ih here.out hNext hNewOrder hTail hRest
    have hLog := sweepTree_log h hOrder
    have hHere : here.steps ≤ 640 * n.log2 + 404 :=
      (eraseSweepBand_steps P bands x u tree h).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hLog) _)
    refine ⟨hBalanced, hOrdered, ?_, ?_⟩
    · intro v
      change v ∈ later.out.lines ↔ _
      rw [hMember, hRemoved, List.mem_cons]
      tauto
    · change here.steps + later.steps + 8 ≤ _
      change later.steps ≤ _ at hLater
      rw [List.length_cons, Nat.succ_mul]
      omega

theorem addSweepBands_verified (P : Input n) (bands : Fin n → SweepBand) (x : ℝ)
    (ids : List (Fin n)) (tree : Tree n) (h : Balanced P tree) (hOrder : SweepOrder bands x tree)
    (hSep : ∀ u v, u ≠ v → Disjoint (bands u).openRegion (bands v).openRegion)
    (hIds : ids.Nodup) (hFresh : ∀ v ∈ ids, v ∉ tree.lines)
    (hActive : ∀ v ∈ tree.lines, (bands v).active x) (hNew : ∀ v ∈ ids, (bands v).active x) :
    let r := addSweepBands P bands x ids tree
    Balanced P r.out ∧ SweepOrder bands x r.out ∧
      (∀ v, v ∈ r.out.lines ↔ v ∈ tree.lines ∨ v ∈ ids) ∧
      r.steps ≤ ids.length * (640 * n.log2 + 412) + 4 := by
  induction ids generalizing tree with
  | nil => simpa [addSweepBands, batchBands] using And.intro h hOrder
  | cons u rest ih =>
    let here := insertSweepBand P bands x u tree
    let later := addSweepBands P bands x rest here.out
    have hu := hNew u List.mem_cons_self
    obtain ⟨hNext, hNewOrder, hAdded⟩ := insertSweepBand_verified P bands x u tree h hOrder
      (hFresh u List.mem_cons_self) hSep hActive hu
    obtain ⟨hNo, hTail⟩ := List.nodup_cons.mp hIds
    have hRest (v : Fin n) (hv : v ∈ rest) : v ∉ here.out.lines := by
      rw [hAdded]
      exact fun he => he.elim (fun he => hNo (he ▸ hv)) (hFresh v (List.mem_cons_of_mem _ hv))
    have hAll (v : Fin n) (hv : v ∈ here.out.lines) : (bands v).active x := by
      rcases (hAdded v).mp hv with rfl | hv
      · exact hu
      · exact hActive v hv
    obtain ⟨hBalanced, hOrdered, hMember, hLater⟩ := ih here.out hNext hNewOrder hTail hRest hAll
      (fun v hv => hNew v (List.mem_cons_of_mem _ hv))
    have hLog := sweepTree_log h hOrder
    have hHere : here.steps ≤ 640 * n.log2 + 404 :=
      (insertSweepBand_steps P bands x u tree h).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hLog) _)
    refine ⟨hBalanced, hOrdered, ?_, ?_⟩
    · intro v
      change v ∈ later.out.lines ↔ _
      rw [hMember, hAdded, List.mem_cons]
      tauto
    · change here.steps + later.steps + 8 ≤ _
      change later.steps ≤ _ at hLater
      rw [List.length_cons, Nat.succ_mul]
      omega

end
end ConvexLean.AreaEnvelope
