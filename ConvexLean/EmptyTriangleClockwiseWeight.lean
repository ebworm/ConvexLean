import ConvexLean.Cost

/-! Charge an upper horizon update to the indices of the highest cut
    leaves below its edges. This accounts for the clockwise search, which
    starts at the stored stop and descends toward the next cut leaf. -/
namespace ConvexLean.EmptyTriangleClockwiseWeight

inductive Tree where
  | leaf (index : Nat)
  | fork (upper lower : Tree)

def Tree.top : Tree → Nat
  | .leaf i => i
  | .fork upper _ => upper.top

def Tree.leaves : Tree → Nat
  | .leaf _ => 1
  | .fork upper lower => upper.leaves+lower.leaves

def Tree.weight : Tree → Nat
  | .leaf i => i
  | .fork upper lower => upper.top+upper.weight+lower.weight

def Tree.Bounded (cap : Nat) : Tree → Prop
  | .leaf i => i ≤ cap
  | .fork upper lower => upper.Bounded cap ∧ lower.Bounded cap

theorem Tree.top_le_of_bounded {t : Tree} {cap : Nat} (h : t.Bounded cap) : t.top ≤ cap := by
  induction t with
  | leaf i => exact h
  | fork u l ihu _ => exact ihu h.1

theorem Tree.weight_le_of_bounded {t : Tree} {cap : Nat} (h : t.Bounded cap) :
    t.weight+cap ≤ 2*cap*t.leaves := by
  induction t with
  | leaf i =>
    change i ≤ cap at h
    simp only [Tree.weight,Tree.leaves,Nat.mul_one]
    omega
  | fork u l ihu ihl =>
    have hu := ihu h.1
    have hl := ihl h.2
    have ht := top_le_of_bounded h.1
    simp only [Tree.weight,Tree.leaves,Nat.mul_add]
    omega

inductive Context where
  | root
  | up (parent : Context) (lower : Tree)
  | down (upper : Tree) (parent : Context)

def Context.plug : Context → Tree → Tree
  | .root, t => t
  | .up parent lower, t => parent.plug (.fork t lower)
  | .down upper parent, t => parent.plug (.fork upper t)

theorem Context.top_congr (ctx : Context) {old new : Tree} (hTop : old.top = new.top) :
    (ctx.plug old).top = (ctx.plug new).top := by
  induction ctx generalizing old new with
  | root => exact hTop
  | up parent lower ih => exact ih (old := .fork old lower) (new := .fork new lower) hTop
  | down upper parent ih => exact ih (old := .fork upper old) (new := .fork upper new) rfl

theorem Context.weight_change (ctx : Context) {old new : Tree} (hTop : old.top = new.top) :
    (ctx.plug old).weight+new.weight = (ctx.plug new).weight+old.weight := by
  induction ctx generalizing old new with
  | root => exact Nat.add_comm _ _
  | up parent lower ih =>
    have h := ih (old := .fork old lower) (new := .fork new lower) hTop
    simp only [Context.plug,Tree.weight,hTop] at h ⊢
    omega
  | down upper parent ih =>
    have h := ih (old := .fork upper old) (new := .fork upper new) rfl
    simp only [Context.plug,Tree.weight] at h ⊢
    omega

inductive UpperPath where
  | edge
  | vertex (upper : UpperPath) (lower : Tree)

def UpperPath.plug : UpperPath → Tree → Tree
  | .edge, t => t
  | .vertex upper lower, t => .fork (upper.plug t) lower

def UpperPath.length : UpperPath → Nat
  | .edge => 0
  | .vertex upper _ => upper.length+1

@[simp] theorem UpperPath.top_plug (path : UpperPath) (t : Tree) : (path.plug t).top = t.top := by
  induction path with
  | edge => rfl
  | vertex upper lower ih => exact ih

theorem UpperPath.split_weight (path : UpperPath) (i : Nat) (target : Tree) (ht : target.top = i+2) :
    (path.plug target).weight+2*(i+1) = (path.plug (.fork (.leaf (i+1)) target)).weight+path.length := by
  induction path with
  | edge => simp [UpperPath.plug,UpperPath.length,Tree.top,Tree.weight]; omega
  | vertex upper lower ih =>
    simp only [UpperPath.plug,Tree.weight,UpperPath.top_plug,Tree.top,UpperPath.length,ht]
    omega

theorem remove_ready_weight (ctx : Context) (i : Nat) :
    (ctx.plug (.fork (.leaf i) (.leaf (i+1)))).weight = (ctx.plug (.leaf i)).weight+2*i+1 := by
  have h := ctx.weight_change (old := .fork (.leaf i) (.leaf (i+1))) (new := .leaf i) rfl
  simp only [Tree.weight,Tree.top] at h
  omega

/-- The search starts by jumping to the common ancestor. Its descending
    path, below that ancestor, follows upper edges until the hit. -/
theorem clockwise_update_charge (outside remove : Context) (descend : UpperPath)
    (i visits : Nat) (target : Tree) (hTarget : target.top = i+2)
    (hVisits : visits ≤ descend.length+1) :
    (outside.plug (.fork (remove.plug (.leaf i))
        (descend.plug (.fork (.leaf (i+1)) target)))).weight+visits ≤
      (outside.plug (.fork (remove.plug (.fork (.leaf i) (.leaf (i+1))))
        (descend.plug target))).weight+2 := by
  have hRemove := remove_ready_weight remove i
  have hInsert := descend.split_weight i target hTarget
  have hTop := remove.top_congr (old := .fork (.leaf i) (.leaf (i+1))) (new := .leaf i) rfl
  have hChange := outside.weight_change
    (old := .fork (remove.plug (.fork (.leaf i) (.leaf (i+1)))) (descend.plug target))
    (new := .fork (remove.plug (.leaf i)) (descend.plug (.fork (.leaf (i+1)) target))) hTop
  simp only [Tree.weight,hTop] at hChange
  omega

end ConvexLean.EmptyTriangleClockwiseWeight
