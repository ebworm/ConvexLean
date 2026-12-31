import ConvexLean.AreaSweepBand
import ConvexLean.BalancedStatus

/-! Locate a symbolic query by binary search in the active vertical bands. -/
namespace ConvexLean.AreaEnvelope

open BalancedStatus (Balanced size rank atRank)
open Cost (Counted)
open MeetingTree (Tree)
open scoped Classical

noncomputable section

variable {n : ℕ} {P : Input n}

def SweepOrder (bands : Fin n → SweepBand) (x : ℝ) (tree : Tree n) : Prop :=
  tree.lines.Pairwise fun u v => (bands u).lower.eval x < (bands v).lower.eval x

theorem SweepOrder.move {bands : Fin n → SweepBand} {x y : ℝ} {tree : Tree n} (hOrder : SweepOrder bands x tree)
    (hSep : ∀ u v, u ≠ v → Disjoint (bands u).openRegion (bands v).openRegion)
    (hOld : ∀ u ∈ tree.lines, (bands u).active x) (hNew : ∀ u ∈ tree.lines, (bands u).active y) :
    SweepOrder bands y tree := by
  apply List.Pairwise.imp_of_mem _ hOrder
  intro u v hu hv hlt
  have hne : u ≠ v := fun he => by subst v; exact lt_irrefl _ hlt
  exact (bands u).lower_order_fixed (bands v) (hSep u v hne) (hOld u hu) (hOld v hv) (hNew u hu) (hNew v hv) hlt

def belowQuery (q : Point) (band : SweepBand) : Bool :=
  decide (FirstPositive (q.2 - band.lower.eval q.1) (-band.lower.slope) 1)

def locateSweepBand (bands : Fin n → SweepBand) (tree : Tree n) (q : Point) : Counted (Option (Fin n)) :=
  let boundary := rank (fun v => belowQuery q (bands v)) 32 tree
  if boundary.out = 0 then ⟨none, boundary.steps + 8⟩ else
    let selection := atRank tree (boundary.out - 1)
    ⟨selection.out, boundary.steps + selection.steps + 8⟩

theorem locateSweepBand_steps (bands : Fin n → SweepBand) (tree : Tree n) (q : Point) (h : Balanced P tree) :
    (locateSweepBand bands tree q).steps ≤ 176 * (size tree).log2 + 112 := by
  let test := fun v => belowQuery q (bands v)
  have hRank := BalancedStatus.rank_steps_log h test 32
  simp only [show 32 + 32 = 64 by decide, Nat.mul_add, Nat.mul_assoc] at hRank
  by_cases hz : (rank (fun v => belowQuery q (bands v)) 32 tree).out = 0
  · simp only [locateSweepBand, ite_eq_left hz]
    change (rank test 32 tree).steps + 8 ≤ _
    omega
  · have hRead := BalancedStatus.atRank_steps_log h ((rank test 32 tree).out - 1)
    simp only [locateSweepBand, ite_eq_right hz]
    change (rank test 32 tree).steps + (atRank tree ((rank test 32 tree).out - 1)).steps + 8 ≤ _
    omega

theorem locateSweepBand_at (bands : Fin n → SweepBand) (tree : Tree n) (q p : Point) (h : Balanced P tree)
    (hSep : ∀ u v, u ≠ v → Disjoint (bands u).openRegion (bands v).openRegion)
    (hOrder : SweepOrder bands p.1 tree) (hActive : ∀ v ∈ tree.lines, (bands v).active p.1)
    (hBelow : ∀ v ∈ tree.lines, belowQuery q (bands v) = true ↔ (bands v).lower.eval p.1 < p.2)
    {winner : Fin n} (hWinner : winner ∈ tree.lines) (hPoint : p ∈ (bands winner).openRegion) :
    (locateSweepBand bands tree q).out = some winner := by
  let test := fun v => belowQuery q (bands v)
  have hPrefix : tree.lines.Pairwise fun u v => test v = true → test u = true := by
    apply List.Pairwise.imp_of_mem _ hOrder
    intro u v hu hv huv ht
    exact (hBelow u hu).mpr (huv.trans ((hBelow v hv).mp ht))
  have hRank := BalancedStatus.rank_spec h test 32 hPrefix
  obtain ⟨pre, post, he⟩ := List.append_of_mem hWinner
  have hOrder' := hOrder
  change tree.lines.Pairwise _ at hOrder'
  rw [he] at hOrder'
  have hPre : ∀ v ∈ pre, test v = true := by
    intro v hv
    have hlt := (List.pairwise_append.mp hOrder').2.2 v hv winner List.mem_cons_self
    exact (hBelow v (he.symm ▸ List.mem_append_left _ hv)).mpr (hlt.trans hPoint.2.1)
  have hPost : ∀ v ∈ post, ¬ test v = true := by
    intro v hv hTest
    have hMem : v ∈ tree.lines := he.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hv)
    have hlt := (List.pairwise_cons.mp (List.pairwise_append.mp hOrder').2.1).1 v hv
    have hne : winner ≠ v := fun he => by subst v; exact lt_irrefl _ hlt
    have hAbove := ((bands winner).vertical_apart (bands v) (hSep winner v hne) hPoint.1 (hActive v hMem)).resolve_right
      (fun hBad => (hlt.trans ((bands v).gap p.1 (hActive v hMem).1 (hActive v hMem).2)).not_ge hBad)
    exact (hPoint.2.2.trans_le hAbove).not_ge ((hBelow v hMem).mp hTest).le
  have hAt : test winner = true := (hBelow winner hWinner).mpr hPoint.2.1
  have hCount : tree.lines.countP test = pre.length + 1 := by
    rw [he, List.countP_append, List.countP_cons, hAt, List.countP_eq_length.mpr hPre, List.countP_eq_zero.mpr hPost]
    simp
  have hIndex : (rank (fun v => belowQuery q (bands v)) 32 tree).out = pre.length + 1 := hRank.trans hCount
  simp only [locateSweepBand, hIndex, ite_eq_right (by omega : pre.length + 1 ≠ 0), Nat.add_sub_cancel]
  rw [BalancedStatus.atRank_spec h, he, List.getElem?_append_right le_rfl, Nat.sub_self]
  rfl

end
end ConvexLean.AreaEnvelope
