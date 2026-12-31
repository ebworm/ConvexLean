import ConvexLean.EmptyTriangleClockwiseShift

namespace ConvexLean.EmptyTriangleClockwiseIndex

open EmptyTriangleClockwiseWeight (Tree Context UpperPath remove_ready_weight)

variable {n : Nat} {P : Input n}

def extendContext : Context → Context → Context
  | .root, outside => outside
  | .up parent sibling, outside => .up (extendContext parent outside) sibling
  | .down sibling parent, outside => .down sibling (extendContext parent outside)

@[simp] theorem extendContext_plug (ctx outside : Context) (target : Tree) :
    (extendContext ctx outside).plug target = outside.plug (ctx.plug target) := by
  induction ctx generalizing target with
  | root => rfl
  | up parent sibling ih => exact ih _
  | down sibling parent ih => exact ih _

def Frame.weightContext (position : Fin n → Nat) : Frame n → Context
  | .hole => .root
  | .upper _ inner lo => extendContext (inner.weightContext position) (.up .root (lo.weightTree position))
  | .lower _ up inner => extendContext (inner.weightContext position) (.down (up.weightTree position) .root)

theorem Frame.weight_plug (frame : Frame n) (position : Fin n → Nat) (target : Shape n) :
    (frame.plug target).weightTree position = (frame.weightContext position).plug (target.weightTree position) := by
  induction frame with
  | hole => rfl
  | upper j inner lower ih | lower j lower inner ih =>
    simp [Frame.plug,Frame.weightContext,Shape.weightTree,Context.plug,ih]

theorem Shape.weightTree_congr (shape : Shape n) {p q : Fin n → Nat}
    (h : ∀ i, some i ∈ shape.leaves → p i = q i) : shape.weightTree p = shape.weightTree q := by
  induction shape with
  | dummy => rfl
  | leaf i => exact congrArg Tree.leaf (h i (by simp [Shape.leaves]))
  | fork i u l hu hl =>
    exact congrArg₂ Tree.fork (hu (fun j hj => h j (List.mem_append_left _ hj)))
      (hl (fun j hj => h j (List.mem_append_right _ hj)))

theorem EditContext.leaves_subset {slot edge : Edge n} {stop line : Option (Fin n)} {before after old new : Shape n}
    (hEdit : EditContext slot stop old new edge line before after) : old.leaves ⊆ before.leaves := by
  obtain ⟨pre,post,hOld,_⟩ := hEdit.leaves_splice
  intro j hj
  rw [hOld]
  simp [hj]

theorem EditContext.weight_context {slot edge : Edge n} {stop line : Option (Fin n)} {before after old new : Shape n}
    (hEdit : EditContext slot stop old new edge line before after) (hDistinct : before.leaves.Nodup)
    (p q : Fin n → Nat) (hSame : ∀ i, some i ∈ before.leaves → some i ∉ old.leaves → p i = q i) :
    ∃ ctx : Context,
      before.weightTree p = ctx.plug (old.weightTree p) ∧ after.weightTree q = ctx.plug (new.weightTree q) := by
  induction hEdit with
  | here => exact ⟨.root,rfl,rfl⟩
  | upper hEdit hEdge hSibling hJoints ih =>
    rename_i edge line i upper upper' lower
    obtain ⟨hU,hL,hSep⟩ := List.nodup_append.mp hDistinct
    obtain ⟨ctx,hBefore,hAfter⟩ := ih hU (fun j hj hOld => hSame j (List.mem_append_left _ hj) hOld)
    have hFix := lower.weightTree_congr (fun j hj => hSame j (List.mem_append_right _ hj)
      (fun he => hSep (some j) (hEdit.leaves_subset he) (some j) hj rfl))
    exact ⟨extendContext ctx (.up .root (lower.weightTree p)),
      by simp [Shape.weightTree,Context.plug,hBefore],by simp [Shape.weightTree,Context.plug,hAfter,← hFix]⟩
  | lower hEdit hEdge hSibling hJoints ih =>
    rename_i edge line i upper lower lower'
    obtain ⟨hU,hL,hSep⟩ := List.nodup_append.mp hDistinct
    obtain ⟨ctx,hBefore,hAfter⟩ := ih hL (fun j hj hOld => hSame j (List.mem_append_right _ hj) hOld)
    have hFix := upper.weightTree_congr (fun j hj => hSame j (List.mem_append_left _ hj)
      (fun he => hSep (some j) hj (some j) (hEdit.leaves_subset he) rfl))
    exact ⟨extendContext ctx (.down (upper.weightTree p) .root),
      by simp [Shape.weightTree,Context.plug,hBefore],by simp [Shape.weightTree,Context.plug,hAfter,← hFix]⟩

theorem Pruned.weight_delta {t : Index n} {shape : Shape n} {a b : Fin n} {r : ReadyBranches shape a b}
    (pruned : Pruned P t shape r) (hUnique : shape.leaves.Nodup) (p q : Fin n → Nat) (i : Nat)
    (ha : p a = i) (hb : p b = i+1) (hb' : q b = i)
    (hSame : ∀ j, j ≠ a → j ≠ b → p j = q j) :
    (shape.weightTree p).weight = (pruned.next.weightTree q).weight+2*i+1 := by
  obtain ⟨ctx,hOld,hNew⟩ := pruned.edit.weight_context hUnique p q (fun j _ hj =>
    hSame j (fun he => hj (by simp [Shape.leaves,he])) (fun he => hj (by simp [Shape.leaves,he])))
  rw [hOld,hNew]
  simpa only [Shape.weightTree,ha,hb,hb'] using remove_ready_weight ctx i

end ConvexLean.EmptyTriangleClockwiseIndex
