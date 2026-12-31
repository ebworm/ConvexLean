import ConvexLean.PolygonFunnelBranches
import ConvexLean.PolygonCrosscutGeodesics
import Mathlib.GroupTheory.Perm.Fin

/-! Realize the two funnel arms and portal as a closed trace, preserving the
provenance of each side as a shortest-path tree edge or the portal. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open PathRepresentation (Walk)
open PolygonWinding (Trace)

variable {n : ℕ} {P : Input n} {R : Set Point} {root : Fin n}

/-- Directed trace obtained from a permutation without fixed points on an
injectively labelled finite set. -/
def Trace.ofRotation {k : ℕ} (label : Fin k → Fin n) (hLabel : Function.Injective label)
    (next : Equiv.Perm (Fin k)) (hMoves : ∀ i, next i ≠ i) : Trace n where
  edges := Finset.univ.image fun i : Fin k => (label i,label (next i))
  distinct := by
    intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact fun h => hMoves i (hLabel h.symm)
  incident := by
    intro p hp
    obtain ⟨edge,hEdge,hEnds⟩ := hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hEdge
    have hAt : ∃ j, label j = p := hEnds.elim (fun h => ⟨i,h⟩) (fun h => ⟨next i,h⟩)
    obtain ⟨j,rfl⟩ := hAt
    refine ⟨label (next.symm j),label (next j),?_,?_,?_⟩
    · exact Finset.mem_image.mpr ⟨next.symm j,Finset.mem_univ _,
        Prod.ext rfl (congrArg label (next.apply_symm_apply j))⟩
    · exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    · intro f hf hFEnds
      obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hf
      rcases hFEnds with h | h
      · have hSame := hLabel h
        subst l
        exact Or.inr rfl
      · have hSame : l = next.symm j := (next.symm_apply_apply l).symm.trans (congrArg next.symm (hLabel h))
        exact Or.inl (Prod.ext (congrArg label hSame) h)

private theorem rotate_index (i : Fin n) : (finRotate n i).val = (i.val+1)%n := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [coe_finRotate]
    by_cases h : i = Fin.last n
    · subst i
      simp
    · rw [ite_eq_right h,Nat.mod_eq_of_lt]
      exact Nat.succ_lt_succ (Fin.val_lt_last h)

private theorem rotate_moves {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : finRotate k i ≠ i := by
  intro h
  have hVal := congrArg Fin.val h
  rw [rotate_index] at hVal
  by_cases hLt : i.val+1 < k
  · rw [Nat.mod_eq_of_lt hLt] at hVal
    omega
  · have he : i.val+1 = k := by have := i.isLt; omega
    rw [he,Nat.mod_self] at hVal
    omega

def Trace.ofCycle (cycle : List (Fin n)) (hSimple : cycle.Nodup) (hLength : 2 ≤ cycle.length) : Trace n :=
  Trace.ofRotation (fun i => cycle[i.val])
    (fun i j he => Fin.ext (hSimple.eq_of_getElem_eq i.isLt j.isLt he))
    (finRotate cycle.length) (rotate_moves hLength)

theorem Trace.mem_ofCycle_edges {cycle : List (Fin n)} (hSimple : cycle.Nodup)
    (hLength : 2 ≤ cycle.length) {edge : Fin n × Fin n} :
    edge ∈ (Trace.ofCycle cycle hSimple hLength).edges ↔
      ∃ i : Fin cycle.length, edge = (cycle[i.val],cycle[(finRotate _ i).val]) := by
  change edge ∈ Finset.univ.image (fun i : Fin cycle.length => (cycle[i.val],cycle[(finRotate _ i).val])) ↔ _
  simp only [Finset.mem_image,Finset.mem_univ,true_and,eq_comm]

private theorem rotate_twice_moves {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    finRotate k (finRotate k i) ≠ i := by
  intro h
  have hVal := congrArg Fin.val h
  rw [rotate_index,rotate_index] at hVal
  by_cases hFirst : i.val+1 < k
  · rw [Nat.mod_eq_of_lt hFirst] at hVal
    by_cases hSecond : i.val+1+1 < k
    · rw [Nat.mod_eq_of_lt hSecond] at hVal
      omega
    · have he : i.val+1+1 = k := by omega
      rw [he,Nat.mod_self] at hVal
      omega
  · have he : i.val+1 = k := by have := i.isLt; omega
    rw [he,Nat.mod_self,zero_add,Nat.mod_eq_of_lt (show 1 < k by omega)] at hVal
    omega

/-- A simple cycle with at least three vertices never uses an edge in both directions. -/
theorem Trace.ofCycle_no_reverse {cycle : List (Fin n)} (hSimple : cycle.Nodup)
    (hLength : 3 ≤ cycle.length) {p q : Fin n}
    (hPortal : (p,q) ∈ (Trace.ofCycle cycle hSimple ((by decide : 2 ≤ 3).trans hLength)).edges) :
    (q,p) ∉ (Trace.ofCycle cycle hSimple ((by decide : 2 ≤ 3).trans hLength)).edges := by
  intro hReverse
  obtain ⟨i,hi⟩ := (Trace.mem_ofCycle_edges hSimple _).mp hPortal
  obtain ⟨j,hj⟩ := (Trace.mem_ofCycle_edges hSimple _).mp hReverse
  have hLabel : Function.Injective (fun k : Fin cycle.length => cycle[k.val]) :=
    fun k l he => Fin.ext (hSimple.eq_of_getElem_eq k.isLt l.isLt he)
  have hNext : j = finRotate _ i := hLabel ((congrArg Prod.fst hj).symm.trans (congrArg Prod.snd hi))
  have hPrev : finRotate _ j = i := hLabel ((congrArg Prod.snd hj).symm.trans (congrArg Prod.fst hi))
  rw [hNext] at hPrev
  exact rotate_twice_moves hLength i hPrev

private theorem walk_last {V : Type*} {arc : V → V → Prop} {s t : V} {xs : List V}
    (h : Walk arc s t xs) : (s :: xs).getLast? = some t := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simpa only [List.getLast?_cons_cons] using ih

private theorem walk_arc_at {V : Type*} {arc : V → V → Prop} {s t : V} {xs : List V}
    (h : Walk arc s t xs) (i : ℕ) (hi : i+1 < (s :: xs).length) :
    arc ((s :: xs)[i]'(Nat.lt_of_succ_lt hi)) ((s :: xs)[i+1]'hi) := by
  induction h generalizing i with
  | nil => simp at hi
  | @cons a b c tail hAB _ ih =>
    cases i with
    | zero => exact hAB
    | succ i =>
      have hi' : i+1 < (b :: tail).length := by simp only [List.length_cons] at hi ⊢; omega
      exact ih i hi'

/-- Closing a simple walk into a trace preserves the relation on its arcs. -/
theorem Trace.ofCycle_arcs {arc : Fin n → Fin n → Prop} {cycle : List (Fin n)}
    (hSimple : cycle.Nodup) (hLength : 2 ≤ cycle.length) {start : Fin n}
    (hStart : cycle.head? = some start) (hWalk : Walk arc start start (cycle.tail ++ [start]))
    {edge : Fin n × Fin n} (hEdge : edge ∈ (Trace.ofCycle cycle hSimple hLength).edges) : arc edge.1 edge.2 := by
  obtain ⟨i,rfl⟩ := (Trace.mem_ofCycle_edges hSimple hLength).mp hEdge
  obtain ⟨tail,hTail⟩ := List.head?_eq_some_iff.mp hStart
  have hList : start :: (cycle.tail ++ [start]) = cycle ++ [start] := by rw [hTail]; rfl
  have hi : i.val+1 < (start :: (cycle.tail ++ [start])).length := by rw [hList,List.length_append]; simp
  have hArc := walk_arc_at hWalk i.val hi
  have hLeft : (start :: (cycle.tail ++ [start]))[i.val] = cycle[i.val] := by
    simpa only [hList] using (List.getElem_append_left (as := cycle) (bs := [start]) i.isLt)
  by_cases hBefore : i.val+1 < cycle.length
  · have hNext : (finRotate cycle.length i).val = i.val+1 := by rw [rotate_index,Nat.mod_eq_of_lt hBefore]
    have hRight : (start :: (cycle.tail ++ [start]))[i.val+1] = cycle[(finRotate cycle.length i).val] := by
      simp only [hList,List.getElem_append_left hBefore,hNext]
    exact hLeft ▸ hRight ▸ hArc
  · have hAtEnd : i.val+1 = cycle.length := by have := i.isLt; omega
    have hNext : (finRotate cycle.length i).val = 0 := by rw [rotate_index,hAtEnd,Nat.mod_self]
    have hRight : (start :: (cycle.tail ++ [start]))[i.val+1] = cycle[(finRotate cycle.length i).val] := by
      have hLast : ((start :: tail) ++ [start])[(start :: tail).length]'(by simp) = start := by
        simp only [List.getElem_append_right le_rfl,Nat.sub_self,List.getElem_cons_zero]
      simpa only [hAtEnd,hNext,hTail,List.getElem_cons_zero,List.tail_cons,List.cons_append] using hLast
    exact hLeft ▸ hRight ▸ hArc

private theorem widen_walk {V : Type*} {arc rel : V → V → Prop}
    (hRel : ∀ {a b}, arc a b → rel a b) {a b : V} {xs : List V} (h : Walk arc a b xs) : Walk rel a b xs := by
  induction h with
  | nil => exact .nil _
  | cons hEdge _ ih => exact .cons (hRel hEdge) ih

private theorem tree_arm {cusp target : Fin n} (F : RootPaths P R root)
    {arm : List (Fin n)} (hArm : F.paths target = F.paths cusp ++ arm) :
    Walk F.TreeEdge cusp target arm := by
  have hPath := F.walk_edges target
  rw [hArm] at hPath
  obtain ⟨mid,hPre,hPost⟩ := Walk.append_iff.mp hPath
  have hMid := Option.some.inj ((walk_last hPre).symm.trans (walk_last (F.walk_edges cusp)))
  rw [hMid] at hPost
  exact hPost

namespace FunnelBoundary

variable {F : RootPaths P R root} {p q : Fin n}

def trace (B : FunnelBoundary F p q) : Trace n :=
  Trace.ofCycle B.cycleVertices B.cycleVertices_nodup ((by decide : 2 ≤ 3).trans B.cycleVertices_length)

theorem trace_edge_provenance (B : FunnelBoundary F p q) {e : Fin n × Fin n}
    (he : e ∈ B.trace.edges) : e = (p,q) ∨ F.TreeEdge e.1 e.2 := by
  let arc (u v : Fin n) := (u,v) = (p,q) ∨ F.TreeEdge u v
  have hA := tree_arm F B.left_path
  have hB := tree_arm F B.right_path
  have hBack := walk_reverse F.treeEdge_symm hB
  have hQ : (B.cusp :: B.v :: B.right).reverse.head? = some q := by rw [List.head?_reverse,walk_last hB]
  obtain ⟨trail,hTrail⟩ := List.head?_eq_some_iff.mp hQ
  have hA' : Walk arc B.cusp p (B.u :: B.left) := widen_walk Or.inr hA
  have hB' : Walk arc q B.cusp ((B.cusp :: B.v :: B.right).reverse.tail) := widen_walk Or.inr hBack
  have hCycle : Walk arc B.cusp B.cusp ((B.u :: B.left) ++ q :: (B.cusp :: B.v :: B.right).reverse.tail) :=
    hA'.append (.cons (Or.inl rfl) hB')
  rw [hTrail,List.tail_cons] at hCycle
  have hEq : q :: trail = (B.v :: B.right).reverse ++ [B.cusp] := by
    simpa only [List.reverse_cons] using hTrail.symm
  have hTraceWalk : Walk arc B.cusp B.cusp (B.cycleVertices.tail ++ [B.cusp]) := by
    change Walk arc B.cusp B.cusp (((B.u :: B.left) ++ (B.v :: B.right).reverse) ++ [B.cusp])
    simpa only [hEq,List.append_assoc] using hCycle
  have hStart : B.cycleVertices.head? = some B.cusp := rfl
  exact Trace.ofCycle_arcs B.cycleVertices_nodup ((by decide : 2 ≤ 3).trans B.cycleVertices_length)
    hStart hTraceWalk he

theorem trace_subset_region (B : FunnelBoundary F p q) : B.trace.support P ⊆ R := by
  intro w hw
  obtain ⟨e,he,hEdge⟩ := hw
  rcases B.trace_edge_provenance he with rfl | hTree
  · exact B.portal hEdge
  · exact F.treeEdge_visible hTree hEdge

theorem portal_mem_trace (B : FunnelBoundary F p q) : (p,q) ∈ B.trace.edges := by
  let stem := B.cusp :: B.u :: B.left
  let tail := (B.v :: B.right).reverse
  have hLength : 2 ≤ B.cycleVertices.length := (by decide : 2 ≤ 3).trans B.cycleVertices_length
  apply (Trace.mem_ofCycle_edges B.cycleVertices_nodup hLength).mpr
  have hStem : 0 < stem.length := by simp [stem]
  have hTail : 0 < tail.length := by simp [tail]
  have hLen : B.cycleVertices.length = stem.length + tail.length := by
    change (stem ++ tail).length = _
    exact List.length_append
  let i : Fin B.cycleVertices.length := ⟨stem.length-1,by omega⟩
  have hi : i.val < stem.length := by dsimp [i]; omega
  have hj : i.val+1 = stem.length := by dsimp [i]; omega
  have hNext : (finRotate B.cycleVertices.length i).val = stem.length := by
    rw [rotate_index,hj,Nat.mod_eq_of_lt (by omega)]
  have hLast : stem.getLast? = some p := walk_last (F.suffix_from_cusp B.left_path)
  have hFirst : tail.head? = some q := by
    have hRight := walk_last (F.suffix_from_cusp B.right_path)
    change (B.v :: B.right).reverse.head? = some q
    rw [List.head?_reverse]
    simpa only [List.getLast?_cons_cons] using hRight
  refine ⟨i,Prod.ext ?_ ?_⟩
  · change p = (stem ++ tail)[i.val]
    rw [List.getElem_append_left hi]
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (show stem.length-1 < stem.length by omega)] at hLast
    exact (Option.some.inj hLast).symm
  · change q = (stem ++ tail)[(finRotate B.cycleVertices.length i).val]
    have hIndex : stem.length ≤ (finRotate B.cycleVertices.length i).val := hNext.ge
    rw [List.getElem_append_right hIndex]
    simp only [hNext,Nat.sub_self]
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hTail] at hFirst
    exact (Option.some.inj hFirst).symm

end FunnelBoundary

end ConvexLean.PolygonVisibility.ParentJournal
