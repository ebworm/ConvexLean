import ConvexLean.EmptyTriangleClockwiseTiming

namespace ConvexLean.EmptyTriangleClockwiseIndex

open EmptyTriangleDualBayGeometry (crossing)

variable {n : Nat} {P : Input n}

def Shape.graftUpper (a : Fin n) : Nat → Shape n → Shape n
  | 0,target => .fork a (.leaf a) target
  | fuel+1,.fork i upper lower => .fork i (upper.graftUpper a fuel) lower
  | _+1,target => target

theorem HitWindow.address {a : Fin n} {hit : Hit n} {shape : Shape n} {edge : Edge n}
    {line : Option (Fin n)} {right : Option ℝ} (h : HitWindow P a hit shape edge line right) :
    hit.edge = edge ∨ ∃ j ∈ shape.joints, hit.edge.joint = some j := by
  induction h with
  | here hEdge => exact Or.inl hEdge
  | down h ih =>
    rename_i edge line right i upper lower
    rcases ih with hRoot | ⟨j,hj,hLoc⟩
    · exact Or.inr ⟨i,by simp [Shape.joints],by rw [hRoot]; rfl⟩
    · exact Or.inr ⟨j,by simp [Shape.joints,hj],hLoc⟩

theorem HitWindow.install_path {t : Index n} {a : Fin n} {hit : Hit n} {shape : Shape n} {edge : Edge n}
    {line : Option (Fin n)} {right : Option ℝ} (h : HitWindow P a hit shape edge line right)
    (hAt : At t edge line shape) (hTimed : shape.Timed P line right)
    (hDistinct : shape.joints.Nodup) (hFresh : a ∉ shape.joints)
    (hSlotFresh : edge.joint ≠ some a) (hOutside : ∀ j ∈ shape.joints, edge.joint ≠ some j) :
    ∃ (depth : Nat) (target : Shape n), At (t.insert hit.edge a hit.stop) edge line (shape.graftUpper a depth) ∧
      (shape.graftUpper a depth).Timed P line right ∧ (shape.graftUpper a depth).leaves = some a::shape.leaves ∧
      depth ≤ shape.upperDepth ∧ UpperCut shape target depth ∧ At t hit.edge hit.stop target := by
  induction h with
  | here hEdge hStop hRight hLeft =>
    rw [hEdge,hStop]
    exact ⟨0,_,hAt.insert_here a hSlotFresh hFresh hOutside,Shape.split_time a hRight hLeft,rfl,Nat.zero_le _,.here,hAt⟩
  | down h ih =>
    rename_i edge line right i upper lower
    cases hAt with
    | fork hChild hStop hUpper hLower =>
      have hNd : (i::upper.joints++lower.joints).Nodup := hDistinct
      obtain ⟨hNoI,hRest⟩ := List.nodup_cons.mp hNd
      obtain ⟨hNdU,hNdL,hSep⟩ := List.nodup_append.mp hRest
      have hi : i ≠ a := fun he => hFresh (by simp [Shape.joints,he])
      have hi' : some i ≠ some a := fun he => hi (Option.some.inj he)
      have hFreshU : a ∉ upper.joints := fun he => hFresh (by simp [Shape.joints,he])
      have hFreshL : a ∉ lower.joints := fun he => hFresh (by simp [Shape.joints,he])
      have hOutsideU : ∀ j ∈ upper.joints, (Edge.upper i).joint ≠ some j := by
        intro j hj he
        exact hNoI (List.mem_append_left _ ((Option.some.inj he).symm ▸ hj))
      obtain ⟨depth,target,hNewU,hTimeU,hLeaves,hDepth,hCut,hAtTarget⟩ := ih hUpper hTimed.2.1 hNdU hFreshU hi' hOutsideU
      have hAddress := h.address
      have hOther : edge ≠ hit.edge := by
        intro he
        rcases hAddress with hRoot | ⟨j,hj,hLoc⟩
        · exact hOutside i (by simp [Shape.joints]) (by rw [he,hRoot]; rfl)
        · exact hOutside j (by simp [Shape.joints,hj]) (he ▸ hLoc)
      have hLowerOther : Edge.lower i ≠ hit.edge := by
        intro he
        rcases hAddress with hRoot | ⟨j,hj,hLoc⟩
        · have hBad := he.trans hRoot
          cases hBad
        · have hEq : i = j := Option.some.inj (by simpa [← he,Edge.joint] using hLoc)
          exact hNoI (List.mem_append_left _ (hEq.symm ▸ hj))
      have hLowerSep : ∀ j ∈ lower.joints, hit.edge.joint ≠ some j := by
        intro j hj he
        rcases hAddress with hRoot | ⟨k,hk,hLoc⟩
        · have hEq : i = j := Option.some.inj (by simpa [hRoot,Edge.joint] using he)
          exact hNoI (List.mem_append_right _ (hEq.symm ▸ hj))
        · exact hSep k hk j hj (Option.some.inj (hLoc.symm.trans he))
      have hNewL := hLower.insert_disjoint (stop := hit.stop) hLowerOther hi' hLowerSep hFreshL
      have hAwayU : edge ≠ .upper a := fun he => hSlotFresh (congrArg Edge.joint he)
      have hAwayL : edge ≠ .lower a := fun he => hSlotFresh (congrArg Edge.joint he)
      refine ⟨depth+1,target,.fork (by simp [hAwayU,hAwayL,hOther,hChild]) (by simp [hi,hStop]) hNewU hNewL,
        ⟨hTimed.1,hTimeU,hTimed.2.2⟩,?_,by simpa [Shape.upperDepth] using Nat.succ_le_succ hDepth,.higher hCut,hAtTarget⟩
      simp [Shape.graftUpper,Shape.leaves,hLeaves]

theorem HitWindow.install {t : Index n} {a : Fin n} {hit : Hit n} {shape : Shape n} {edge : Edge n}
    {line : Option (Fin n)} {right : Option ℝ} (h : HitWindow P a hit shape edge line right)
    (hAt : At t edge line shape) (hTimed : shape.Timed P line right)
    (hDistinct : shape.joints.Nodup) (hFresh : a ∉ shape.joints)
    (hSlotFresh : edge.joint ≠ some a) (hOutside : ∀ j ∈ shape.joints, edge.joint ≠ some j) :
    ∃ depth, At (t.insert hit.edge a hit.stop) edge line (shape.graftUpper a depth) ∧
      (shape.graftUpper a depth).Timed P line right ∧ (shape.graftUpper a depth).leaves = some a::shape.leaves ∧
      depth ≤ shape.upperDepth := by
  obtain ⟨depth,_,hIndexed,hDates,hLeaves,hDepth,_,_⟩ := h.install_path hAt hTimed hDistinct hFresh hSlotFresh hOutside
  exact ⟨depth,hIndexed,hDates,hLeaves,hDepth⟩

end ConvexLean.EmptyTriangleClockwiseIndex
