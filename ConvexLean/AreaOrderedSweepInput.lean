import ConvexLean.AreaOrderedDirectoryBase
import ConvexLean.AreaOrderedChildMerge
import ConvexLean.AreaUpperCapTransport
import ConvexLean.AreaCompleteUpperChildren
import ConvexLean.AreaStrictUpperVertices

/-! Rebase the closed rows and sorted cap tapes of two child hulls. -/
namespace ConvexLean.AreaBuckets

open AreaEnvelope
open Cost (Counted)

noncomputable section

structure OrderedHullCaps (ws : List Write) (directory : CertifiedOrderedDirectory 14 ws) where
  tape : List (UpperMergeMarker directory.retained.length)
  valid : UpperChildCapTape (fun i => ((indexedWrites directory.retained).get i).lift) Finset.univ directory.rows tape
  mass : tape.length ≤ 16 * directory.retained.length
  strict : ∀ i : Fin directory.retained.length, ∃ q,
    StrictSupport (Set.range fun j => ((indexedWrites directory.retained).get j).lift)
      ((indexedWrites directory.retained).get i).lift q

abbrev OrderedHullState := OrderedDirectoryState 14 OrderedHullCaps

def orderedHullEmpty : Counted (OrderedHullState []) :=
  let base := prepareEmptyOrderedDirectory 14
  ⟨⟨base.out, ⟨[], ⟨.nil, by simp, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
    Nat.zero_le _, fun i => Fin.elim0 i⟩⟩, base.steps⟩

def orderedHullOne (w : Write) : Counted (OrderedHullState [w]) := by
  let base := prepareOneOrderedDirectory 14 (by decide) w
  let lift := fun i : Fin 1 => ((indexedWrites [w]).get i).lift
  have hStrict (i : Fin 1) (q : Point) : StrictSupport (Set.range lift) (lift i) q := by
    rintro _ ⟨j, rfl⟩ hne
    exact (hne (congrArg lift (Subsingleton.elim j i))).elim
  have hDomain (i : Fin 1) : upperOrdinateDomain (lift '' (↑(Finset.univ : Finset (Fin 1)) : Set (Fin 1))) (lift i) = Set.univ := by
    rw [Finset.coe_univ, Set.image_univ]
    apply Set.eq_univ_of_forall
    intro y
    exact ⟨0, hStrict i (0, y)⟩
  refine ⟨⟨base.out, ⟨[], ⟨.nil, by simp, ?_, ?_⟩, Nat.zero_le _, fun i => ⟨(0, 0), hStrict i _⟩⟩⟩, base.steps⟩
  · intro i _ p hp y hy
    change p ∈ (prepareSingletonBoundary.out.getD i.val (emptyBoundaryCursor _)).remaining at hp
    rw [prepareSingletonBoundary_read i] at hp
    obtain rfl := List.mem_singleton.mp hp
    cases hy
  · intro i _ y hy
    let j : Fin 1 := i
    have hIn : y ∈ frontier (upperOrdinateDomain (lift '' (↑(Finset.univ : Finset (Fin 1)) : Set (Fin 1))) (lift j)) := hy
    rw [hDomain j, frontier_univ] at hIn
    exact hIn.elim

theorem CertifiedOrderedDirectory.retained_ne_nil {cap : ℕ} {ws : List Write}
    (d : CertifiedOrderedDirectory cap ws) (hs : ws ≠ []) : d.retained ≠ [] := by
  obtain ⟨p, hp, _⟩ := d.envelope hs (0, 0)
  intro he
  obtain ⟨w, hw, _⟩ := hp
  simp [he] at hw

theorem joinedChildLift_turn {left right : List Write} (good : OrderedSiteList (left ++ right))
    (a b c : Fin (left.length + right.length)) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    orient (joinedChildLift left right a).1 (joinedChildLift left right b).1 (joinedChildLift left right c).1 ≠ 0 :=
  orderedLift_turn good _ _ _ (fun e => ab (Fin.cast_injective _ e))
    (fun e => ac (Fin.cast_injective _ e)) (fun e => bc (Fin.cast_injective _ e))

private theorem strictChildren_extreme {n : ℕ} (lift : Fin n → Lift) (block : Finset (Fin n))
    {m : ℕ} (rename : Fin m ↪ Fin n) (hBlock : block = Finset.univ.map rename)
    (child : Fin m → Lift) (hLift : lift ∘ rename = child)
    (hStrict : ∀ i, ∃ q, StrictSupport (Set.range child) (child i) q) :
    lift '' (block : Set (Fin n)) ⊆ (convexHull ℝ (lift '' (block : Set (Fin n)))).extremePoints ℝ := by
  subst block
  have hSet : lift '' ((Finset.univ.map rename : Finset (Fin n)) : Set (Fin n)) = Set.range child := by
    ext x
    constructor
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
      exact ⟨i, congrFun hLift i |>.symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨rename i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩, congrFun hLift i⟩
  rw [hSet]
  rintro _ ⟨i, rfl⟩
  obtain ⟨q, hq⟩ := hStrict i
  exact StrictSupport.extreme (Set.finite_range child) ⟨i, rfl⟩ hq

theorem orderedChildSweep_static {left right : List Write} (first : OrderedHullState left) (second : OrderedHullState right)
    (good : OrderedSiteList (left ++ right)) :
    let a := first.directory.retained
    let b := second.directory.retained
    let L := Finset.univ.map (leftBoundaryIndex a.length b.length)
    let R := Finset.univ.map (rightBoundaryIndex a.length b.length)
    let lift := joinedChildLift a b
    let isLeft := fun i : Fin (a.length + b.length) => decide (i.val < a.length)
    let rows := (concatBoundaryRows first.directory.rows second.directory.rows).out
    IndexedUpperStatic lift isLeft (List.finRange (a.length + b.length)) L R rows := by
  intro a b L R lift isLeft rows
  obtain ⟨hLeft, hRight⟩ := concatOrderedDirectories_closed first.directory second.directory
  have hL : lift ∘ leftBoundaryIndex a.length b.length = fun i => ((indexedWrites a).get i).lift := by
    funext i
    exact joinedChildLift_left a b i
  have hR : lift ∘ rightBoundaryIndex a.length b.length = fun i => ((indexedWrites b).get i).lift := by
    funext i
    exact joinedChildLift_right a b i
  refine ⟨boundaryBlocks_union _ _, ?_, fun _ hi _ hj => boundaryBlocks_separated hi hj,
    fun i => (decide_eq_true_iff).trans (mem_leftBoundaryBlock i).symm, hLeft, hRight,
    strictChildren_extreme lift L (leftBoundaryIndex _ _) rfl _ hL first.extra.strict,
    strictChildren_extreme lift R (rightBoundaryIndex _ _) rfl _ hR second.extra.strict,
    joinedChildLift_turn (good.sublist (first.directory.retained_sublist.append second.directory.retained_sublist))⟩
  rw [show L ∪ R = Finset.univ from boundaryBlocks_union _ _]
  ext i
  simp

end
end ConvexLean.AreaBuckets
