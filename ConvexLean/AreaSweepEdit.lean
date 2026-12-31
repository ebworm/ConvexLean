import ConvexLean.AreaSweepLookup
import ConvexLean.StatusEvents

/-! Insert and delete one band in logarithmic time using the order at a common abscissa. -/
namespace ConvexLean.AreaEnvelope

open BalancedStatus (Balanced size rank insertAt eraseAt)
open Cost (Counted)
open MeetingTree (Tree)
open scoped Classical

noncomputable section

variable {n : ℕ}

private def belowBand (bands : Fin n → SweepBand) (x : ℝ) (u v : Fin n) : Bool :=
  decide ((bands v).lower.eval x < (bands u).lower.eval x)

private theorem band_prefix {bands : Fin n → SweepBand} {x : ℝ} {tree : Tree n} (h : SweepOrder bands x tree)
    (u : Fin n) : tree.lines.Pairwise fun v w => belowBand bands x u w = true → belowBand bands x u v = true :=
  h.imp fun hlt hTest => decide_eq_true (hlt.trans (of_decide_eq_true hTest))

def insertSweepBand (P : Input n) (bands : Fin n → SweepBand) (x : ℝ) (u : Fin n) (tree : Tree n) : Counted (Tree n) :=
  let index := rank (belowBand bands x u) 32 tree
  let edit := insertAt P u tree index.out
  ⟨edit.out, index.steps + edit.steps + 12⟩

theorem insertSweepBand_steps (P : Input n) (bands : Fin n → SweepBand) (x : ℝ) (u : Fin n) (tree : Tree n)
    (h : Balanced P tree) : (insertSweepBand P bands x u tree).steps ≤ 640 * (size tree).log2 + 404 := by
  have hRank := BalancedStatus.rank_steps_log h (belowBand bands x u) 32
  have hInsert := BalancedStatus.insertAt_steps_log (u := u) h (rank (belowBand bands x u) 32 tree).out
  change (rank (belowBand bands x u) 32 tree).steps +
    (insertAt P u tree (rank (belowBand bands x u) 32 tree).out).steps + 12 ≤ _
  simp only [Nat.add_mul, Nat.mul_add] at hRank
  omega

theorem insertSweepBand_verified (P : Input n) (bands : Fin n → SweepBand) (x : ℝ) (u : Fin n) (tree : Tree n)
    (h : Balanced P tree) (hOrder : SweepOrder bands x tree) (fresh : u ∉ tree.lines)
    (hSep : ∀ i j, i ≠ j → Disjoint (bands i).openRegion (bands j).openRegion)
    (hActive : ∀ v ∈ tree.lines, (bands v).active x) (hNew : (bands u).active x) :
    let r := insertSweepBand P bands x u tree
    Balanced P r.out ∧ SweepOrder bands x r.out ∧ ∀ v, v ∈ r.out.lines ↔ v = u ∨ v ∈ tree.lines := by
  let test := belowBand bands x u
  have hPrefix := band_prefix hOrder u
  have hRank := BalancedStatus.rank_spec h test 32 hPrefix
  have hLen : tree.lines.countP test ≤ tree.lines.length := List.countP_le_length
  have hIndex : (rank test 32 tree).out ≤ size tree := by rw [hRank, h.size_eq]; exact hLen
  obtain ⟨hOut, hLines, _, _⟩ := BalancedStatus.insertAt_spec (u := u) h _ hIndex
  have hLines' : (insertSweepBand P bands x u tree).out.lines = tree.lines.insertIdx (tree.lines.countP test) u := by
    change (insertAt P u tree (rank test 32 tree).out).out.lines = _
    rw [hLines, hRank]
  refine ⟨hOut, ?_, ?_⟩
  · change (insertSweepBand P bands x u tree).out.lines.Pairwise _
    rw [hLines']
    apply StatusEvents.ordered_insert_at_count test hOrder hPrefix (fun _ _ he => of_decide_eq_true he)
    intro v hv ht
    have hn : u ≠ v := fun he => fresh (he.symm ▸ hv)
    have hne := (bands u).lower_ne (bands v) (hSep u v hn) hNew (hActive v hv)
    exact lt_of_le_of_ne (le_of_not_gt fun he => ht (decide_eq_true he)) hne
  · intro v
    rw [hLines', List.mem_insertIdx hLen]

def eraseSweepBand (P : Input n) (bands : Fin n → SweepBand) (x : ℝ) (u : Fin n) (tree : Tree n) : Counted (Tree n) :=
  let index := rank (belowBand bands x u) 32 tree
  let edit := eraseAt P tree index.out
  ⟨edit.out, index.steps + edit.steps + 12⟩

theorem eraseSweepBand_steps (P : Input n) (bands : Fin n → SweepBand) (x : ℝ) (u : Fin n) (tree : Tree n)
    (h : Balanced P tree) : (eraseSweepBand P bands x u tree).steps ≤ 640 * (size tree).log2 + 404 := by
  have hRank := BalancedStatus.rank_steps_log h (belowBand bands x u) 32
  have hErase := BalancedStatus.eraseAt_steps_log h (rank (belowBand bands x u) 32 tree).out
  change (rank (belowBand bands x u) 32 tree).steps +
    (eraseAt P tree (rank (belowBand bands x u) 32 tree).out).steps + 12 ≤ _
  simp only [Nat.add_mul, Nat.mul_add] at hRank
  omega

theorem eraseSweepBand_verified (P : Input n) (bands : Fin n → SweepBand) (x : ℝ) (u : Fin n) (tree : Tree n)
    (h : Balanced P tree) (hOrder : SweepOrder bands x tree) (hu : u ∈ tree.lines) :
    let r := eraseSweepBand P bands x u tree
    Balanced P r.out ∧ SweepOrder bands x r.out ∧ ∀ v, v ∈ r.out.lines ↔ v ≠ u ∧ v ∈ tree.lines := by
  let test := belowBand bands x u
  obtain ⟨before, after, hSplit⟩ := List.append_of_mem hu
  have hOrder' := hOrder
  change tree.lines.Pairwise _ at hOrder'
  rw [hSplit] at hOrder'
  obtain ⟨hBefore, hAfter, hAcross⟩ := List.pairwise_append.mp hOrder'
  obtain ⟨hAfterU, hAfter⟩ := List.pairwise_cons.mp hAfter
  have hFirst (v : Fin n) (hv : v ∈ before) : test v = true :=
    decide_eq_true (hAcross v hv u List.mem_cons_self)
  have hLater (v : Fin n) (hv : v ∈ after) : ¬ test v = true := fun he =>
    (hAfterU v hv).not_ge (of_decide_eq_true he).le
  have hSelf : test u = false := decide_eq_false (lt_irrefl _)
  have hCount : (rank test 32 tree).out = before.length := by
    rw [BalancedStatus.rank_spec h test 32 (band_prefix hOrder u), hSplit, List.countP_append, List.countP_cons,
      hSelf, List.countP_eq_length.mpr hFirst, List.countP_eq_zero.mpr hLater]
    simp
  have hi : (rank test 32 tree).out < size tree := by rw [hCount, h.size_eq, hSplit]; simp
  obtain ⟨hChecked, hLines, _, _⟩ := BalancedStatus.eraseAt_spec h _ hi
  have hLine : (eraseSweepBand P bands x u tree).out.lines = before ++ after := by
    change (eraseAt P tree (rank test 32 tree).out).out.lines = _
    rw [hLines, hCount, hSplit, List.eraseIdx_append_of_length_le le_rfl, Nat.sub_self]
    rfl
  refine ⟨hChecked, ?_, ?_⟩
  · change (eraseSweepBand P bands x u tree).out.lines.Pairwise _
    rw [hLine, List.pairwise_append]
    exact ⟨hBefore, hAfter, fun v hv w hw => hAcross v hv w (List.mem_cons_of_mem _ hw)⟩
  · intro v
    rw [hLine, hSplit, List.mem_append, List.mem_append, List.mem_cons]
    constructor
    · rintro (hv | hv)
      · exact ⟨fun he => (lt_irrefl _ (he ▸ hAcross v hv u List.mem_cons_self)), Or.inl hv⟩
      · exact ⟨fun he => (lt_irrefl _ (he ▸ hAfterU v hv)), Or.inr (Or.inr hv)⟩
    · rintro ⟨hne, hv | hv | hv⟩
      · exact Or.inl hv
      · exact (hne hv).elim
      · exact Or.inr hv

end
end ConvexLean.AreaEnvelope
