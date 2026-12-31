import ConvexLean.AreaBucketUpperInput

/-! Balanced recursion with a charged linear merge on consecutive blocks of sorted sites. -/
namespace ConvexLean.AreaBuckets

open Cost (Counted)

structure OrderedSiteList (ws : List Write) : Prop where
  geometry : UpperBucketSites ws
  sorted : ws.Pairwise fun u v => u.lift.1.1 < v.lift.1.1

theorem OrderedSiteList.sublist {small large : List Write} (ordered : OrderedSiteList large)
    (hs : small.Sublist large) : OrderedSiteList small := by
  have hSet : liftedSites small ⊆ liftedSites large := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w, hs.subset hw, rfl⟩
  exact ⟨⟨ordered.geometry.distinctX.mono hSet, fun u hu a ha b hb =>
      ordered.geometry.noncollinear u (hSet hu) a (hSet ha) b (hSet hb)⟩, ordered.sorted.sublist hs⟩

structure OrderedSiteMerge (State : List Write → Type) where
  empty : Counted (State [])
  one (w : Write) : Counted (State [w])
  join (left right : List Write) : left ≠ [] → right ≠ [] → OrderedSiteList (left ++ right) →
    State left → State right → Counted (State (left ++ right))
  factor : ℕ
  empty_steps : empty.steps ≤ factor
  one_steps w : (one w).steps ≤ factor
  join_steps left right hl hr good a b : (join left right hl hr good a b).steps ≤ factor * (left.length + right.length)

private theorem balancedSiteBlocks {ws : List Write} {dep : ℕ} (hLarge : 2 ≤ ws.length)
    (hDepth : ws.length ≤ 2 ^ (dep + 1)) :
    let parts := (Cost.balancedSplit ws).out
    parts.1 ++ parts.2 = ws ∧ 0 < parts.1.length ∧ 0 < parts.2.length ∧
      parts.1.length ≤ 2 ^ dep ∧ parts.2.length ≤ 2 ^ dep := by
  rw [Cost.balancedSplit_out]
  simp only [List.take_append_drop, List.length_take, List.length_drop, true_and]
  rw [Nat.two_pow_succ] at hDepth
  omega

def runOrderedSiteMerge {State : List Write → Type} (merge : OrderedSiteMerge State) :
    (depth : ℕ) → (ws : List Write) → ws.length ≤ 2 ^ depth → OrderedSiteList ws → Counted (State ws)
  | _, [], _, _ => merge.empty
  | _, [w], _, _ => merge.one w
  | 0, u :: v :: rest, hSize, _ => False.elim (by simp at hSize)
  | depth + 1, u :: v :: rest, hSize, good => by
    let ws := u :: v :: rest
    let split := Cost.balancedSplit ws
    let left := split.out.1
    let right := split.out.2
    have hLarge : 2 ≤ ws.length := by simp [ws]
    have bounds := balancedSiteBlocks hLarge hSize
    have hJoin : left ++ right = ws := bounds.1
    have hGood : OrderedSiteList (left ++ right) := hJoin.symm ▸ good
    have hLeft : OrderedSiteList left := hGood.sublist (List.sublist_append_left _ _)
    have hRight : OrderedSiteList right := hGood.sublist (List.sublist_append_right _ _)
    let L := runOrderedSiteMerge merge depth left bounds.2.2.2.1 hLeft
    let R := runOrderedSiteMerge merge depth right bounds.2.2.2.2 hRight
    let combined := merge.join left right (List.length_pos_iff.mp bounds.2.1)
      (List.length_pos_iff.mp bounds.2.2.1) hGood L.out R.out
    change Counted (State ws)
    exact ⟨hJoin ▸ combined.out, split.steps + L.steps + R.steps + combined.steps + 16⟩

theorem runOrderedSiteMerge_steps {State : List Write → Type} (merge : OrderedSiteMerge State)
    (depth : ℕ) (ws : List Write) (hSize : ws.length ≤ 2 ^ depth) (good : OrderedSiteList ws) :
    (runOrderedSiteMerge merge depth ws hSize good).steps ≤ (merge.factor + 42) * (depth + 1) * max 1 ws.length := by
  induction depth generalizing ws with
  | zero =>
    cases ws with
    | nil => simp [runOrderedSiteMerge]; have h := merge.empty_steps; omega
    | cons u rest =>
      cases rest with
      | nil => simp [runOrderedSiteMerge]; have h := merge.one_steps u; omega
      | cons v rest => simp at hSize
  | succ depth ih =>
    have hBase : merge.factor ≤ (merge.factor + 42) * (depth + 2) :=
      (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (by omega))
    cases ws with
    | nil => simpa [runOrderedSiteMerge, Nat.succ_eq_add_one, Nat.add_assoc] using merge.empty_steps.trans hBase
    | cons u rest =>
      cases rest with
      | nil => simpa [runOrderedSiteMerge, Nat.succ_eq_add_one, Nat.add_assoc] using (merge.one_steps u).trans hBase
      | cons v rest =>
        let ws := u :: v :: rest
        let split := Cost.balancedSplit ws
        let left := split.out.1
        let right := split.out.2
        have hLarge : 2 ≤ ws.length := by simp [ws]
        have bounds := balancedSiteBlocks hLarge hSize
        have hJoin : left ++ right = ws := bounds.1
        have hGood : OrderedSiteList (left ++ right) := hJoin.symm ▸ good
        have hLeft : OrderedSiteList left := hGood.sublist (List.sublist_append_left _ _)
        have hRight : OrderedSiteList right := hGood.sublist (List.sublist_append_right _ _)
        let L := runOrderedSiteMerge merge depth left bounds.2.2.2.1 hLeft
        let R := runOrderedSiteMerge merge depth right bounds.2.2.2.2 hRight
        let combined := merge.join left right (List.length_pos_iff.mp bounds.2.1)
          (List.length_pos_iff.mp bounds.2.2.1) hGood L.out R.out
        have hCount : left.length + right.length = ws.length := by rw [← List.length_append, hJoin]
        have hL := ih left bounds.2.2.2.1 hLeft
        have hR := ih right bounds.2.2.2.2 hRight
        rw [max_eq_right bounds.2.1] at hL
        rw [max_eq_right bounds.2.2.1] at hR
        have hRec : L.steps + R.steps ≤ (merge.factor + 42) * (depth + 1) * ws.length := by
          rw [← hCount, Nat.mul_add]
          exact Nat.add_le_add hL hR
        have hMerge := merge.join_steps left right (List.length_pos_iff.mp bounds.2.1)
          (List.length_pos_iff.mp bounds.2.2.1) hGood L.out R.out
        rw [hCount] at hMerge
        change combined.steps ≤ merge.factor * ws.length at hMerge
        have hSplit := Cost.balancedSplit_steps ws
        change split.steps ≤ 20 * ws.length + 28 at hSplit
        have hOver : split.steps + combined.steps + 16 ≤ (merge.factor + 42) * ws.length := by
          rw [Nat.add_mul]
          omega
        rw [runOrderedSiteMerge]
        change split.steps + L.steps + R.steps + combined.steps + 16 ≤
          (merge.factor + 42) * ((depth + 1) + 1) * max 1 ws.length
        rw [max_eq_right (by omega : 1 ≤ ws.length), Nat.mul_add, Nat.mul_one, Nat.add_mul]
        omega

def buildOrderedSiteTree {State : List Write → Type} (merge : OrderedSiteMerge State)
    (ws : List Write) (good : OrderedSiteList ws) : Counted (State ws) :=
  runOrderedSiteMerge merge (ws.length.log2 + 1) ws Nat.lt_log2_self.le good

theorem buildOrderedSiteTree_steps {State : List Write → Type} (merge : OrderedSiteMerge State)
    (ws : List Write) (good : OrderedSiteList ws) :
    (buildOrderedSiteTree merge ws good).steps ≤ (merge.factor + 42) * (ws.length.log2 + 2) * max 1 ws.length :=
  runOrderedSiteMerge_steps merge _ _ _ good

end ConvexLean.AreaBuckets
