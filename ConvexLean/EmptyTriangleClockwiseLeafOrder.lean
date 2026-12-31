import ConvexLean.EmptyTriangleClockwiseReady

namespace ConvexLean.EmptyTriangleClockwiseIndex

variable {n : Nat}

private theorem view_lookup {V : Type} (xs : List V) (i : Nat) :
    ((xs.map some++[none])[i]?).getD none = xs[i]? := by
  induction xs generalizing i with
  | nil => cases i <;> simp
  | cons x xs ih => cases i <;> simp [ih]

private theorem lower_lookup {V : Type} (xs : List V) (pre lower post : List (Option V))
    (hLeaves : xs.map some++[none] = pre++lower++post) (i : Nat) (v : Option V)
    (hRead : lower[i]? = some v) : xs[pre.length+i]? = v := by
  rw [← view_lookup, hLeaves,List.append_assoc,List.getElem?_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]
  have hi : i < lower.length := List.getElem?_eq_some_iff.mp hRead |>.1
  rw [List.getElem?_append_left hi,hRead]
  rfl

theorem cut_after_ready {V : Type} (xs : List V) (pre lower post : List (Option V))
    (a b : V) (hLeaves : xs.map some++[none] = pre++[some a,some b]++lower++post) :
    xs[pre.length]? = some a ∧ xs[pre.length+1]? = some b := by
  have ha := lower_lookup xs pre ([some a,some b]++lower) post (by simpa [List.append_assoc] using hLeaves) 0 (some a) rfl
  have hb := lower_lookup xs pre ([some a,some b]++lower) post (by simpa [List.append_assoc] using hLeaves) 1 (some b) rfl
  exact ⟨by simpa using ha,hb⟩

theorem after_ready_first (xs : List (Fin n)) (pre post : List (Option (Fin n))) (lower : Shape n)
    (a b : Fin n) (hLeaves : xs.map some++[none] = pre++[some a,some b]++lower.leaves++post) :
    lower.first = xs[pre.length+2]? := by
  have h := lower_lookup xs (pre++[some a,some b]) lower.leaves post hLeaves 0 lower.first
    (by simpa only [List.head?_eq_getElem?] using lower.head_leaves)
  simpa using h.symm

theorem after_ready_member (xs : List (Fin n)) (pre post : List (Option (Fin n))) (lower : Shape n)
    (a b j : Fin n) (hLeaves : xs.map some++[none] = pre++[some a,some b]++lower.leaves++post)
    (hj : some j ∈ lower.leaves) : ∃ k, pre.length+2 ≤ k ∧ xs[k]? = some j := by
  have hi := List.idxOf_lt_length_of_mem hj
  have hRead : lower.leaves[lower.leaves.idxOf (some j)]? = some (some j) :=
    List.getElem?_eq_some_iff.mpr ⟨hi,by simp⟩
  have h := lower_lookup xs (pre++[some a,some b]) lower.leaves post hLeaves _ _ hRead
  exact ⟨pre.length+2+lower.leaves.idxOf (some j),by omega,by simpa using h⟩

theorem Shape.upperDepth_le_joints (shape : Shape n) : shape.upperDepth ≤ shape.joints.length := by
  induction shape with
  | dummy | leaf => rfl
  | fork i upper lower hu _ =>
    simp only [Shape.upperDepth,Shape.joints,List.length_cons,List.length_append]
    omega

theorem Shape.upperDepth_lt_fuel (shape : Shape n) (h : shape.joints.Nodup) : shape.upperDepth < n+1 := by
  have hCount : shape.joints.length ≤ n := by
    rw [← List.toFinset_card_of_nodup h]
    simpa using Finset.card_le_univ shape.joints.toFinset
  have hDepth := shape.upperDepth_le_joints
  omega

end ConvexLean.EmptyTriangleClockwiseIndex
