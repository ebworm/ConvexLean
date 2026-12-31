import ConvexLean.PolygonFunnelFanEdit

/-! Build the next side's active angular tree using symbolic comparisons
at its start. The work is logarithmic per listed visible vertex. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)
open BalancedStatus (Balanced size)
open MeetingTree (Tree)

noncomputable section

variable {n : ℕ} {P : Input n}

def buildMovingFan (P : Input n) (e : Fin n × Fin n) : List (Fin n) → Counted (Tree n)
  | [] => ⟨.nil,8⟩
  | v :: tail =>
    let old := buildMovingFan P e tail
    let edit := editVisibleFan P old.out v true (fun u => (movingFanComparison P e 0 u v).out)
    ⟨edit.out.tree,old.steps+edit.steps+16⟩

private theorem log2_monotone {a b : ℕ} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases ha : a = 0
  · simp [ha]
  · exact (Nat.le_log2 ((Nat.pos_of_ne_zero ha).trans_le h).ne').mpr ((Nat.log2_self_le ha).trans h)

theorem buildMovingFan_verified (P : Input n) (e : Fin n × Fin n) (active : List (Fin n)) (hDistinct : active.Nodup)
    (key : Fin n → ℕ ×ₗ ℝ)
    (hComparison : ∀ u ∈ active, ∀ v ∈ active, (movingFanComparison P e 0 u v).out = true ↔ key u < key v)
    (hKeys : ∀ u ∈ active, ∀ v ∈ active, u ≠ v → key u ≠ key v) :
    let result := buildMovingFan P e active
    Balanced P result.out ∧ result.out.lines.Pairwise (fun u v => key u < key v) ∧
    (∀ u, u ∈ result.out.lines ↔ u ∈ active) ∧ result.out.lines.length = active.length ∧
    result.steps ≤ (800*n.log2+520)*active.length+8 := by
  classical
  induction active with
  | nil => simp [buildMovingFan,MeetingTree.Tree.lines,Balanced.nil]
  | cons v tail ih =>
    obtain ⟨hFresh,hTail⟩ := List.nodup_cons.mp hDistinct
    let old := buildMovingFan P e tail
    let test := fun u => (movingFanComparison P e 0 u v).out
    let changed := editVisibleFan P old.out v true test
    obtain ⟨hBalanced,hOrder,hMem,hLen,hSteps⟩ := ih hTail
      (fun u hu w hw => hComparison u (List.mem_cons_of_mem _ hu) w (List.mem_cons_of_mem _ hw))
      (fun u hu w hw => hKeys u (List.mem_cons_of_mem _ hu) w (List.mem_cons_of_mem _ hw))
    have hTest (u : Fin n) (hu : u ∈ old.out.lines) : test u = true ↔ key u < key v :=
      hComparison u (List.mem_cons_of_mem _ ((hMem u).mp hu)) v List.mem_cons_self
    have hNoMem : v ∉ old.out.lines := fun hv => hFresh ((hMem v).mp hv)
    obtain ⟨hNew,hNewLines,_,_,hEditSteps⟩ := editVisibleFan_verified true test key hBalanced hOrder hTest hNoMem
    have hShape : changed.out.tree.lines = old.out.lines.insertIdx (old.out.lines.countP test) v := hNewLines
    have hPrefix : old.out.lines.Pairwise fun a b => test b = true → test a = true := by
      apply List.Pairwise.imp_of_mem _ hOrder
      intro a b ha hb hOrder hPassing
      exact (hTest a ha).mpr (hOrder.trans ((hTest b hb).mp hPassing))
    have hSize : size old.out ≤ n := by
      rw [hBalanced.size_eq,hLen]
      have hCard := Finset.card_le_univ (s := tail.toFinset)
      rwa [List.toFinset_card_of_nodup hTail,Fintype.card_fin] at hCard
    have hi : old.out.lines.countP test ≤ old.out.lines.length := List.countP_le_length
    refine ⟨hNew,?_,?_,?_,?_⟩
    · change changed.out.tree.lines.Pairwise _
      rw [hShape]
      apply StatusEvents.ordered_insert_at_count test hOrder hPrefix (fun u hu ht => (hTest u hu).mp ht)
      intro u hu hLimit
      have hNe : v ≠ u := fun hEq => hNoMem (hEq.symm ▸ hu)
      exact lt_of_le_of_ne (le_of_not_gt fun he => hLimit ((hTest u hu).mpr he))
        (hKeys v List.mem_cons_self u (List.mem_cons_of_mem _ ((hMem u).mp hu)) hNe)
    · intro u
      change u ∈ changed.out.tree.lines ↔ _
      rw [hShape,List.mem_insertIdx hi,hMem,List.mem_cons]
    · change changed.out.tree.lines.length = _
      rw [hShape,List.length_insertIdx_of_le_length hi,hLen,List.length_cons]
    · have hBound := Nat.mul_le_mul_left 800 (log2_monotone hSize)
      change old.steps+changed.steps+16 ≤ (800*n.log2+520)*(tail.length+1)+8
      change old.steps ≤ _ at hSteps
      change changed.steps ≤ 800*(size old.out).log2+504 at hEditSteps
      rw [Nat.mul_succ]
      omega

end

end ConvexLean.PolygonVisibility.ParentJournal
