import ConvexLean.PolygonFunnelRayChildEdits

/-! The moving source stores its invisible targets in persistent angular
child trees. Gaining or losing visibility changes exactly one tree. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open BalancedStatus (Balanced size)
open Cost (Counted)
open MeetingTree (Tree)

noncomputable section

variable {n : ℕ} {P : Input n}

structure MovingChildren (n : ℕ) where
  parent : Vector (Option (Fin n)) n
  children : Vector (Tree n) n

structure MovingChildren.Valid (P : Input n) (state : MovingChildren n) : Prop where
  noSelf : ∀ u, state.parent.get u ≠ some u
  balanced : ∀ a, Balanced P (state.children.get a)
  ordered : ∀ a, RayChildrenOrdered P a (state.children.get a)
  membership : ∀ a u, u ∈ (state.children.get a).lines ↔ state.parent.get u = some a

private theorem set_vector_get {α : Type} (rows : Vector α n) (own query : Fin n) (value : α) :
    (rows.set own.val value own.isLt).get query = if query = own then value else rows.get query := by
  by_cases h : query = own
  · subst query
    rw [ite_eq_left rfl]
    change (rows.set own.val value own.isLt)[own.val] = value
    rw [Vector.getElem_set_self]
  · rw [ite_eq_right h]
    change (rows.set own.val value own.isLt)[query.val] = rows[query.val]
    exact Vector.getElem_set_ne own.isLt query.isLt (fun he => h (Fin.ext he.symm))

theorem MovingChildren.Valid.childSize_le {state : MovingChildren n} (h : state.Valid P) (a : Fin n) :
    size (state.children.get a) ≤ n := by
  classical
  have hOrder := h.ordered a
  have hNodup : (state.children.get a).lines.Nodup :=
    List.nodup_iff_pairwise_ne.mpr (hOrder.imp fun h => fun he => (lt_irrefl _) (he ▸ h))
  have hCard := Finset.card_le_univ (s := (state.children.get a).lines.toFinset)
  rw [List.toFinset_card_of_nodup hNodup,Fintype.card_fin] at hCard
  rw [(h.balanced a).size_eq]
  exact hCard

private theorem log2_monotone {a b : ℕ} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases ha : a = 0
  · simp [ha]
  · exact (Nat.le_log2 ((Nat.pos_of_ne_zero ha).trans_le h).ne').mpr ((Nat.log2_self_le ha).trans h)

def gainMovingVisibility (P : Input n) (state : MovingChildren n) (v a : Fin n) : Counted (MovingChildren n) :=
  let edited := eraseRayChild P a v (state.children.get a)
  ⟨⟨state.parent.set v.val none v.isLt,state.children.set a.val edited.out a.isLt⟩,edited.steps+24⟩

def loseMovingVisibility (P : Input n) (state : MovingChildren n) (v a : Fin n) : Counted (MovingChildren n) :=
  let edited := insertRayChild P a v (state.children.get a)
  ⟨⟨state.parent.set v.val (some a) v.isLt,state.children.set a.val edited.out a.isLt⟩,edited.steps+24⟩

theorem gainMovingVisibility_verified {state : MovingChildren n} (h : state.Valid P) {v a : Fin n}
    (hParent : state.parent.get v = some a) :
    let result := gainMovingVisibility P state v a
    result.out.Valid P ∧ (∀ u, result.out.parent.get u = if u = v then none else state.parent.get u) ∧
      result.steps ≤ 640*n.log2+428 := by
  let result := gainMovingVisibility P state v a
  let edit := eraseRayChild P a v (state.children.get a)
  obtain ⟨hBalanced,hOrdered,hMem,hSteps⟩ := eraseRayChild_verified (h.balanced a) (h.ordered a)
    ((h.membership a v).mpr hParent)
  have hRead (u : Fin n) : result.out.parent.get u = if u = v then none else state.parent.get u :=
    set_vector_get state.parent v u none
  have hChild (b : Fin n) : result.out.children.get b = if b = a then edit.out else state.children.get b :=
    set_vector_get state.children a b edit.out
  refine ⟨⟨?_,?_,?_,?_⟩,hRead,?_⟩
  · intro u
    rw [hRead]
    by_cases hu : u = v
    · simp [hu]
    · simpa [hu] using h.noSelf u
  · intro b
    rw [hChild]
    by_cases hb : b = a
    · simpa [hb] using hBalanced
    · simpa [hb] using h.balanced b
  · intro b
    rw [hChild]
    by_cases hb : b = a
    · simpa [hb] using hOrdered
    · simpa [hb] using h.ordered b
  · intro b u
    rw [hChild,hRead]
    by_cases hb : b = a
    · subst b
      rw [ite_eq_left rfl,hMem,h.membership]
      by_cases hu : u = v <;> simp [hu]
    · rw [ite_eq_right hb,h.membership]
      by_cases hu : u = v
      · subst u
        simp [hParent,Ne.symm hb]
      · simp [hu]
  · have hBound := Nat.mul_le_mul_left 640 (log2_monotone (h.childSize_le a))
    change edit.steps+24 ≤ _
    change edit.steps ≤ _ at hSteps
    omega

theorem loseMovingVisibility_verified {state : MovingChildren n} (h : state.Valid P)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1) {v a : Fin n}
    (hVA : v ≠ a) (hParent : state.parent.get v = none) :
    let result := loseMovingVisibility P state v a
    result.out.Valid P ∧ (∀ u, result.out.parent.get u = if u = v then some a else state.parent.get u) ∧
      result.steps ≤ 640*n.log2+428 := by
  let result := loseMovingVisibility P state v a
  let edit := insertRayChild P a v (state.children.get a)
  have hFresh : v ∉ (state.children.get a).lines := fun hv => by
    have hRead := (h.membership a v).mp hv
    simp [hParent] at hRead
  have hNoSelf : a ∉ (state.children.get a).lines := fun ha => h.noSelf a ((h.membership a a).mp ha)
  obtain ⟨hBalanced,hOrdered,hMem,hSteps⟩ := insertRayChild_verified (h.balanced a) (h.ordered a) hGP hX hFresh hVA hNoSelf
  have hRead (u : Fin n) : result.out.parent.get u = if u = v then some a else state.parent.get u :=
    set_vector_get state.parent v u (some a)
  have hChild (b : Fin n) : result.out.children.get b = if b = a then edit.out else state.children.get b :=
    set_vector_get state.children a b edit.out
  refine ⟨⟨?_,?_,?_,?_⟩,hRead,?_⟩
  · intro u
    rw [hRead]
    by_cases hu : u = v
    · subst u
      simp [Ne.symm hVA]
    · simpa [hu] using h.noSelf u
  · intro b
    rw [hChild]
    by_cases hb : b = a
    · simpa [hb] using hBalanced
    · simpa [hb] using h.balanced b
  · intro b
    rw [hChild]
    by_cases hb : b = a
    · simpa [hb] using hOrdered
    · simpa [hb] using h.ordered b
  · intro b u
    rw [hChild,hRead]
    by_cases hb : b = a
    · subst b
      rw [ite_eq_left rfl,hMem,h.membership]
      by_cases hu : u = v <;> simp [hu]
    · rw [ite_eq_right hb,h.membership]
      by_cases hu : u = v
      · subst u
        simp [hParent,Ne.symm hb]
      · simp [hu]
  · have hBound := Nat.mul_le_mul_left 640 (log2_monotone (h.childSize_le a))
    change edit.steps+24 ≤ _
    change edit.steps ≤ _ at hSteps
    omega

end

end ConvexLean.PolygonVisibility.ParentJournal
