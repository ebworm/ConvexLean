import ConvexLean.OfflineRestore

/-! The constant-time leaves of the offline interval engine. A query
    consumes the endpoint leaves and their intervening gap. Outer gaps
    stay outside its aggregate. -/
namespace ConvexLean.QueryAggregates.OfflineGaps

open Cost (Counted)
open SegmentQueries (Tree present present_append)

def attachArrival (g : Store) (root : Option ℕ) : Counted (Store × Option ℕ) :=
  match root with
  | none => ⟨(g, none), 4⟩
  | some i => ⟨(g.push ⟨false, [i]⟩, some g.size), 12⟩

theorem attachArrival_steps (g : Store) (root : Option ℕ) : (attachArrival g root).steps ≤ 12 := by
  cases root <;> simp [attachArrival]

structure ArrivalSound (g : Store) (A : Finset ℕ) (ans : Counted (Store × Option ℕ)) : Prop where
  growth : Extends g ans.out.1
  forward : Forward ans.out.1
  paths : OptionalMatches ans.out.1 A ans.out.2

theorem attachArrival_sound {g : Store} {A : Finset ℕ} {root : Option ℕ}
    (hg : Forward g) (h : OptionalMatches g A root) : ArrivalSound g A (attachArrival g root) := by
  cases root with
  | none => exact ⟨Extends.refl g, hg, h⟩
  | some a =>
    exact ⟨Extends.push g _, forward_push hg (by simpa using h.valid), matches_fresh_input hg h⟩

def queryEndpoints (g : Store) (left between right : Option ℕ) : Counted (Store × Option ℕ) :=
  let a := join g left between
  let b := join a.1 a.2 right
  let new := attachArrival b.1 b.2
  ⟨new.out, new.steps + 24⟩

theorem queryEndpoints_steps (g : Store) (left between right : Option ℕ) :
    (queryEndpoints g left between right).steps ≤ 36 := by
  exact Nat.add_le_add_right (attachArrival_steps _ _) 24

theorem queryEndpoints_sound {g : Store} {L M R : Finset ℕ} {l m r : Option ℕ}
    (hg : Forward g) (hL : OptionalMatches g L l) (hM : OptionalMatches g M m)
    (hR : OptionalMatches g R r) (hLM : Disjoint L M) (hLR : Disjoint (L ∪ M) R) :
    ArrivalSound g (L ∪ M ∪ R) (queryEndpoints g l m r) ∧ (queryEndpoints g l m r).steps ≤ 36 := by
  let a := join g l m
  let b := join a.1 a.2 r
  have hA := join_spec hg hL hM hLM
  have hExt := join_extends g l m
  have hB := join_spec hA.1 hA.2 (hR.extend hExt hA.1) hLR
  have hQ := attachArrival_sound hB.1 hB.2
  exact ⟨⟨hExt.trans ((join_extends a.1 a.2 r).trans hQ.growth), hQ.forward, hQ.paths⟩,
    queryEndpoints_steps _ _ _ _⟩

def installLeaf (g : Store) (key : ℕ) (before after : Option ℕ) : Counted (Store × List Piece) :=
  ⟨(g.push ⟨true, []⟩, [.gap before, .block key (.leaf (some g.size)), .gap after]), 16⟩

theorem installLeaf_sound {g : Store} {A B : Finset ℕ} {before after : Option ℕ} (key : ℕ)
    (hg : Forward g) (hBefore : OptionalMatches g A before) (hAfter : OptionalMatches g B after)
    (hD : Disjoint A B) :
    let ans := installLeaf g key before after
    Extends g ans.out.1 ∧ Forward ans.out.1 ∧ Tracks ans.out.1 ans.out.2 (A ∪ ({g.size} ∪ B)) := by
  have hf : Forward (g.push ⟨true,[]⟩) := forward_push (entry := ⟨true,[]⟩) hg (by simp)
  have he := Extends.push g ⟨true,[]⟩
  have fresh {C : Finset ℕ} {a : Option ℕ} (h : OptionalMatches g C a) : g.size ∉ C := by
    intro hx
    cases a with
    | none => exact Finset.notMem_empty _ (h ▸ hx)
    | some a => exact (Nat.lt_irrefl _ (h.outputs_valid _ hx).1)
  have hA : Disjoint A ({g.size} : Finset ℕ) := Finset.disjoint_singleton_right.mpr (fresh hBefore)
  have hB : Disjoint ({g.size} : Finset ℕ) B := Finset.disjoint_singleton_left.mpr (fresh hAfter)
  have hm : Tree.Valid (g.push ⟨true,[]⟩) (.leaf (some g.size)) := by
    simpa [Tree.Valid, present, OptionalMatches] using matches_fresh_output g hg
  have ht : Tracks (g.push ⟨true,[]⟩) [.gap after] B := by
    simpa only [Finset.union_empty] using
      (Tracks.cons (p := .gap after) (hAfter.extend he hf) Tracks.nil (by simp))
  refine ⟨he, hf, .cons (p := .gap before) (hBefore.extend he hf)
    (.cons (p := .block key (.leaf (some g.size))) ⟨hm, by simp [Tree.contents, present]⟩
      ht hB) ?_⟩
  exact Finset.disjoint_union_right.mpr ⟨hA, hD⟩

end ConvexLean.QueryAggregates.OfflineGaps
