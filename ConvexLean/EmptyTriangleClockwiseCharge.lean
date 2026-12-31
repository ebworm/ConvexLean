import ConvexLean.EmptyTriangleClockwiseWeightEdit

namespace ConvexLean.EmptyTriangleClockwiseIndex

open EmptyTriangleDualSweep (Lines)
open EmptyTriangleClockwiseWeight (Tree Context UpperPath)

variable {n : Nat} {P : Input n}

theorem UpperCut.depth_eq {source target : Shape n} {depth : Nat} (h : UpperCut source target depth) :
    source.upperDepth = depth+target.upperDepth := by
  induction h with
  | here => simp
  | higher h ih => simp [Shape.upperDepth,ih]; omega

theorem UpperCut.graft_weights {source target : Shape n} {depth : Nat}
    (h : UpperCut source target depth) (position : Fin n → Nat) (a : Fin n) :
    ∃ path : UpperPath, source.weightTree position = path.plug (target.weightTree position) ∧
      (source.graftUpper a depth).weightTree position = path.plug (.fork (.leaf (position a)) (target.weightTree position)) ∧
      path.length = depth := by
  induction h with
  | here => exact ⟨.edge,rfl,rfl,rfl⟩
  | higher h ih =>
    rename_i i upper lower target depth
    obtain ⟨path,hSource,hGraft,hLength⟩ := ih
    exact ⟨.vertex path (lower.weightTree position),by simp [Shape.weightTree,UpperPath.plug,hSource],
      by simp [Shape.graftUpper,Shape.weightTree,UpperPath.plug,hGraft],by simp [UpperPath.length,hLength]⟩

theorem Shifted.charge {t : Index n} {shape : Shape n} {a b : Fin n} {r : ReadyBranches shape a b}
    {hit : Hit n} (sh : Shifted P t shape r hit) (L : Lines n) (p q : Fin n → Nat) (i : Nat)
    (hLeaves : shape.leaves.Nodup) (ha : p a = i) (hb : p b = i+1) (ha' : q a = i+1) (hb' : q b = i)
    (hOther : ∀ j, j ≠ a → j ≠ b → p j = q j) (hTop : (r.lower.weightTree q).top = i+2)
    (hHit : (descend L (t.removeReady a b) a (n+1) (.lower b) ((t.removeReady a b).joints.get b).stop).out = some hit) :
    (update L t a b).steps+24*(sh.next.weightTree q).weight ≤ 24*(shape.weightTree p).weight+112 := by
  obtain ⟨pruned,frame,target,depth,hBefore,hAfter,hCut,hTarget⟩ := sh.insertion
  have hPrune := pruned.weight_delta hLeaves p q i ha hb hb' hOther
  have hLocate : Locate (.lower b) ((t.removeReady a b).joints.get b).stop r.lower .root none pruned.next := by
    have hAt := pruned.turn.subshape pruned.indexed
    have hCarrier : ((t.removeReady a b).joints.get b).stop = r.carrier := by
      generalize h : r.carrier = carrier at hAt ⊢
      cases hAt with | fork _ hStop _ _ => exact hStop
    rw [hCarrier]
    exact pruned.turn.join (.lower .here)
  have hLower := hLocate.subshape pruned.indexed
  obtain ⟨selected,visits,hSelected,hPhysical,hSteps,_⟩ := descend_hit_path hLower hHit
  have hSame := hTarget.shape_unique hPhysical
  subst selected
  have hDepth := hCut.depth_eq
  have hVisitDepth := hSelected.depth_eq
  have hVisits : visits = depth := by omega
  obtain ⟨path,hLowerBefore,hLowerAfter,hPathDepth⟩ := hCut.graft_weights q a
  have hTargetTop : (target.weightTree q).top = i+2 := by
    simpa only [hLowerBefore,UpperPath.top_plug] using hTop
  have hSplit := path.split_weight i (target.weightTree q) hTargetTop
  rw [← hLowerBefore] at hSplit
  have hGraft : (r.lower.graftUpper a depth).weightTree q =
      path.plug (.fork (.leaf (i+1)) (target.weightTree q)) := by simpa only [ha'] using hLowerAfter
  rw [← hGraft,hPathDepth] at hSplit
  let lowerBefore := (Shape.fork b pruned.upper r.lower).weightTree q
  let lowerAfter := (Shape.fork b pruned.upper (r.lower.graftUpper a depth)).weightTree q
  have he : lowerBefore.top = lowerAfter.top := rfl
  have hFrame := (frame.weightContext q).weight_change he
  change ((frame.weightContext q).plug lowerBefore).weight+lowerAfter.weight =
    ((frame.weightContext q).plug lowerAfter).weight+lowerBefore.weight at hFrame
  rw [← frame.weight_plug,← frame.weight_plug,← hBefore,← hAfter] at hFrame
  change (pruned.next.weightTree q).weight+
      ((pruned.upper.weightTree q).top+(pruned.upper.weightTree q).weight+((r.lower.graftUpper a depth).weightTree q).weight) =
    (sh.next.weightTree q).weight+
      ((pruned.upper.weightTree q).top+(pruned.upper.weightTree q).weight+(r.lower.weightTree q).weight) at hFrame
  change (descend L (t.removeReady a b) a (n+1) (.lower b) ((t.removeReady a b).joints.get b).stop).steps+64+
      24*(sh.next.weightTree q).weight ≤ 24*(shape.weightTree p).weight+112
  omega

theorem Shape.weightTree_leaves (shape : Shape n) (position : Fin n → Nat) :
    (shape.weightTree position).leaves = shape.leaves.length := by
  induction shape with
  | dummy | leaf => rfl
  | fork i u l hu hl => simp [Shape.weightTree,Shape.leaves,Tree.leaves,hu,hl]

theorem Shape.weightTree_isBounded (shape : Shape n) (position : Fin n → Nat)
    (hPos : ∀ i, position i ≤ n) : (shape.weightTree position).Bounded n := by
  induction shape with
  | dummy => exact Nat.le_refl _
  | leaf i => exact hPos i
  | fork i u l hu hl => exact ⟨hu,hl⟩

theorem Model.weight_rate {t : Index n} {ordered : List (Fin n)} {parents : EmptyTriangleDualSweep.Parents n}
    (m : Model P t ordered parents) (position : Fin n → Nat) (hPos : ∀ i, position i ≤ n) :
    (m.shape.weightTree position).weight ≤ 2*n*(ordered.length+1) := by
  have h := Tree.weight_le_of_bounded (m.shape.weightTree_isBounded position hPos)
  rw [m.shape.weightTree_leaves,m.leaves,List.length_append,List.length_map] at h
  exact (Nat.le_add_right _ _).trans h

end ConvexLean.EmptyTriangleClockwiseIndex
