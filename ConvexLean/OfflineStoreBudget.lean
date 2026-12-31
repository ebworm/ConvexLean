import ConvexLean.OfflineRun
import ConvexLean.VisibleTotals

/-! The counted offline traversal appends binary aggregate nodes and
    charges at least one step per append. -/

namespace ConvexLean.CutSchedule.OfflineTimeTree

open QueryAggregates QueryAggregates.OfflineGaps
open VisibleTotals (Binary)

private theorem join_budget (g : Store) (a b : Option ℕ) (h : Binary g) :
    Binary (join g a b).1 ∧ (join g a b).1.size ≤ g.size + 1 := by
  cases a <;> cases b <;> simp [join, h, Binary.push]

private theorem attach_budget (g : Store) (a : Option ℕ) (h : Binary g) :
    Binary (attachArrival g a).out.1 ∧ (attachArrival g a).out.1.size ≤
      g.size + (attachArrival g a).steps := by
  cases a <;> simp [attachArrival, h, Binary.push]

private theorem endpoints_budget (g : Store) (a b c : Option ℕ) (h : Binary g) :
    Binary (queryEndpoints g a b c).out.1 ∧ (queryEndpoints g a b c).out.1.size ≤
      g.size + (queryEndpoints g a b c).steps := by
  let l := join g a b
  let r := join l.1 l.2 c
  let q := attachArrival r.1 r.2
  obtain ⟨hL, hLS⟩ := join_budget g a b h
  obtain ⟨hR, hRS⟩ := join_budget l.1 l.2 c hL
  obtain ⟨hQ, hQS⟩ := attach_budget r.1 r.2 hR
  refine ⟨hQ, ?_⟩
  change q.out.1.size ≤ g.size + (q.steps + 24)
  change l.1.size ≤ g.size + 1 at hLS
  change r.1.size ≤ l.1.size + 1 at hRS
  change q.out.1.size ≤ r.1.size + q.steps at hQS
  omega

private theorem coalesce_budget (g : Store) (a : Option ℕ) (ps : List Piece) (h : Binary g) :
    Binary (coalesce g a ps).out.1 ∧ (coalesce g a ps).out.1.size ≤ g.size + (coalesce g a ps).steps := by
  induction ps generalizing g a with
  | nil => exact ⟨h, by simp [coalesce]⟩
  | cons p ps ih =>
    cases p with
    | gap b =>
      obtain ⟨hJ, hJS⟩ := join_budget g a b h
      obtain ⟨hR, hRS⟩ := ih (join g a b).1 (join g a b).2 hJ
      refine ⟨hR, ?_⟩
      simp only [coalesce]
      omega
    | block i t =>
      obtain ⟨hR, hRS⟩ := ih g none h
      refine ⟨hR, ?_⟩
      simp only [coalesce]
      omega

private theorem refine_budget (g : Store) (wanted : List ℕ) (ps : List Piece) (h : Binary g) :
    Binary (refineListed g wanted ps).out.1 ∧
      (refineListed g wanted ps).out.1.size ≤ g.size + (refineListed g wanted ps).steps := by
  obtain ⟨hR, hRS⟩ := coalesce_budget g none (restrict wanted (split (fun _ => true) ps)).out.1 h
  refine ⟨hR, ?_⟩
  simp only [refineListed]
  omega

private theorem restore_budget (g : Store) (ps : List Piece) (fresh : Updated) (h : Binary g) :
    Binary (restore g ps fresh).out.store ∧
      (restore g ps fresh).out.store.size ≤ g.size + (restore g ps fresh).steps := by
  induction ps generalizing g fresh with
  | nil => exact ⟨h, by simp [restore]⟩
  | cons p ps ih =>
    cases p with
    | gap a =>
      obtain ⟨hR, hRS⟩ := ih g fresh h
      refine ⟨hR, ?_⟩
      simp only [restore]
      omega
    | block i t =>
      cases t with
      | leaf a =>
        obtain ⟨hR, hRS⟩ := ih g (takeBlock i (.leaf a) fresh).2 h
        refine ⟨hR, ?_⟩
        simp only [restore]
        omega
      | branch width old l r =>
        let a := takeBlock (2 * i) l fresh
        let b := takeBlock (2 * i + 1) r a.2
        let merged := join g a.1.root b.1.root
        obtain ⟨hM, hMS⟩ := join_budget g a.1.root b.1.root h
        obtain ⟨hR, hRS⟩ := ih merged.1 b.2 hM
        refine ⟨hR, ?_⟩
        change (restore merged.1 ps b.2).out.store.size ≤ g.size + ((restore merged.1 ps b.2).steps + 36)
        change merged.1.size ≤ g.size + 1 at hMS
        omega

private theorem leaf_budget (s : Runtime) (op : Option Operation) (h : Binary s.store) :
    Binary (runLeaf s op).out.store ∧ (runLeaf s op).out.store.size ≤ s.store.size + (runLeaf s op).steps := by
  unfold runLeaf
  split
  · split
    · exact ⟨h.push (by decide), by simp [installLeaf]⟩
    · exact ⟨h, Nat.le_add_right _ _⟩
  · split
    · rename_i a _ _ _
      obtain ⟨hA, hAS⟩ := attach_budget s.store a h
      refine ⟨hA, ?_⟩
      simp only [record]
      omega
    · exact ⟨h, Nat.le_add_right _ _⟩
  · split
    · rename_i a m _ b _ _ _
      obtain ⟨hA, hAS⟩ := endpoints_budget s.store a m b h
      refine ⟨hA, ?_⟩
      simp only [record]
      omega
    · exact ⟨h, Nat.le_add_right _ _⟩
  · exact ⟨h, Nat.le_add_right _ _⟩

theorem visit_store_budget (t : Tree) (s : Runtime) (h : Binary s.store) :
    Binary (visit t s).out.store ∧ (visit t s).out.store.size ≤ s.store.size + (visit t s).steps := by
  induction t generalizing s with
  | leaf op => exact leaf_budget s op h
  | fork _ l r ihL ihR =>
    let dl := refineListed s.store l.keys s.pieces
    let l' := visit l ⟨dl.out.1, dl.out.2, s.records⟩
    let ul := restore l'.out.store s.pieces (blocks l'.out.pieces)
    let dr := refineListed ul.out.store r.keys ul.out.pieces
    let r' := visit r ⟨dr.out.1, dr.out.2, l'.out.records⟩
    let ur := restore r'.out.store ul.out.pieces (blocks r'.out.pieces)
    obtain ⟨hDL, hDLS⟩ := refine_budget s.store l.keys s.pieces h
    obtain ⟨hL, hLS⟩ := ihL ⟨dl.out.1, dl.out.2, s.records⟩ hDL
    obtain ⟨hUL, hULS⟩ := restore_budget l'.out.store s.pieces (blocks l'.out.pieces) hL
    obtain ⟨hDR, hDRS⟩ := refine_budget ul.out.store r.keys ul.out.pieces hUL
    obtain ⟨hR, hRS⟩ := ihR ⟨dr.out.1, dr.out.2, l'.out.records⟩ hDR
    obtain ⟨hUR, hURS⟩ := restore_budget r'.out.store ul.out.pieces (blocks r'.out.pieces) hR
    refine ⟨hUR, ?_⟩
    change ur.out.store.size ≤ s.store.size + (dl.steps + l'.steps + ul.steps + dr.steps + r'.steps + ur.steps +
      4 * l'.out.pieces.length + 4 * r'.out.pieces.length + 16)
    change dl.out.1.size ≤ s.store.size + dl.steps at hDLS
    change l'.out.store.size ≤ dl.out.1.size + l'.steps at hLS
    change ul.out.store.size ≤ l'.out.store.size + ul.steps at hULS
    change dr.out.1.size ≤ ul.out.store.size + dr.steps at hDRS
    change r'.out.store.size ≤ dr.out.1.size + r'.steps at hRS
    change ur.out.store.size ≤ r'.out.store.size + ur.steps at hURS
    omega

end ConvexLean.CutSchedule.OfflineTimeTree
