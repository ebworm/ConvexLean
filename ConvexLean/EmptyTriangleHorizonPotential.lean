import ConvexLean.Cost

/-! External path length accounts for the two local edits of a horizon tree.
    The swept line loses one leaf and inserts it at a split on the new bay. -/
namespace ConvexLean.EmptyTriangleHorizonPotential

inductive Tree where
  | leaf
  | fork (left right : Tree)

def Tree.leaves : Tree → Nat
  | .leaf => 1
  | .fork left right => left.leaves+right.leaves

def Tree.externalAt (depth : Nat) : Tree → Nat
  | .leaf => depth
  | .fork left right => left.externalAt (depth+1)+right.externalAt (depth+1)

theorem Tree.externalAt_shift (tree : Tree) (depth : Nat) :
    tree.externalAt (depth+1) = tree.externalAt depth+tree.leaves := by
  induction tree generalizing depth with
  | leaf => rfl
  | fork left right ihl ihr =>
    simp only [Tree.externalAt,Tree.leaves,ihl,ihr]
    omega

inductive Context where
  | root
  | left (parent : Context) (sibling : Tree)
  | right (sibling : Tree) (parent : Context)

def Context.depth : Context → Nat
  | .root => 0
  | .left parent _ | .right _ parent => parent.depth+1

def Context.plug : Context → Tree → Tree
  | .root, selected => selected
  | .left parent sibling, selected => parent.plug (.fork selected sibling)
  | .right sibling parent, selected => parent.plug (.fork sibling selected)

private theorem external_equation (ctx : Context) (a b : Tree) :
    (ctx.plug a).externalAt 0+b.externalAt ctx.depth = (ctx.plug b).externalAt 0+a.externalAt ctx.depth := by
  induction ctx generalizing a b with
  | root => simp [Context.plug,Context.depth,Nat.add_comm]
  | left parent sibling ih =>
    have h := ih (.fork a sibling) (.fork b sibling)
    simp only [Context.plug,Context.depth,Tree.externalAt] at h ⊢
    omega
  | right sibling parent ih =>
    have h := ih (.fork sibling a) (.fork sibling b)
    simp only [Context.plug,Context.depth,Tree.externalAt] at h ⊢
    omega

/-- Old adjacent ready leaves merge to the surviving line's new left end. -/
theorem prune_ready (ctx : Context) :
    (ctx.plug (.fork .leaf .leaf)).externalAt 0 = (ctx.plug .leaf).externalAt 0+ctx.depth+2 := by
  have h := external_equation ctx (.fork .leaf .leaf) .leaf
  simp only [Tree.externalAt] at h
  omega

/-- The split lengthens the root path of each leaf below the hit segment. -/
theorem insert_contact (ctx : Context) (target : Tree) :
    (ctx.plug (.fork target .leaf)).externalAt 0 = (ctx.plug target).externalAt 0+ctx.depth+1+target.leaves := by
  have h := external_equation ctx (.fork target .leaf) target
  simp only [Tree.externalAt,Tree.externalAt_shift] at h
  omega

/-- Once the visited old segments are charged to distinct leaves below the
    hit segment, the cost is covered by external path length plus one. -/
theorem horizon_update_charge (remove insert : Context) (target : Tree) (visits : Nat)
    (hMiddle : remove.plug .leaf = insert.plug target) (hDepth : remove.depth ≤ insert.depth)
    (hVisits : visits ≤ target.leaves) :
    (remove.plug (.fork .leaf .leaf)).externalAt 0+visits ≤
      (insert.plug (.fork target .leaf)).externalAt 0+1 := by
  rw [prune_ready,insert_contact,hMiddle]
  omega

end ConvexLean.EmptyTriangleHorizonPotential
