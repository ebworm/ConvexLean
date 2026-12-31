import ConvexLean.EmptyTriangleClockwiseEdits

namespace ConvexLean.EmptyTriangleClockwiseIndex

variable {n : Nat}

def Shape.leaves : Shape n → List (Option (Fin n))
  | .dummy => [none]
  | .leaf i => [some i]
  | .fork _ upper lower => upper.leaves++lower.leaves

def Shape.first : Shape n → Option (Fin n)
  | .dummy => none
  | .leaf i => some i
  | .fork _ upper _ => upper.first

def Shape.last : Shape n → Option (Fin n)
  | .dummy => none
  | .leaf i => some i
  | .fork _ _ lower => lower.last

theorem Shape.leaves_nonempty (shape : Shape n) : shape.leaves ≠ [] := by
  cases shape with
  | dummy | leaf => simp [Shape.leaves]
  | fork i u l => simp [Shape.leaves,Shape.leaves_nonempty u]

theorem Shape.last_mem (shape : Shape n) : shape.last ∈ shape.leaves := by
  induction shape with
  | dummy | leaf => simp [Shape.last,Shape.leaves]
  | fork i u l _ hl => exact List.mem_append_right _ hl

@[simp] theorem Shape.head_leaves (shape : Shape n) : shape.leaves.head? = some shape.first := by
  induction shape with
  | dummy | leaf => rfl
  | fork i u l hu _ => simp [Shape.leaves,Shape.first,List.head?_append,hu]

theorem Shape.first_mem (shape : Shape n) : shape.first ∈ shape.leaves := by
  induction shape with
  | dummy | leaf => simp [Shape.first,Shape.leaves]
  | fork i u l hu _ => exact List.mem_append_left _ hu

@[simp] theorem Shape.top_weightTree (shape : Shape n) (position : Fin n → Nat) :
    (shape.weightTree position).top = shape.first.elim n position := by
  induction shape with
  | dummy | leaf => rfl
  | fork i u l hu _ => exact hu

theorem At.last_eq_line {t : Index n} {edge : Edge n} {line : Option (Fin n)} {shape : Shape n}
    (h : At t edge line shape) : shape.last = line := by
  induction h with
  | dummy | leaf => rfl
  | fork hChild hStop hUpper hLower ihU ihL => exact ihL

theorem At.joints_leaf {t : Index n} {edge : Edge n} {line : Option (Fin n)} {shape : Shape n}
    (h : At t edge line shape) {j : Fin n} (hj : j ∈ shape.joints) : some j ∈ shape.leaves := by
  induction h with
  | dummy | leaf => simp [Shape.joints] at hj
  | fork hChild hStop hUpper hLower ihU ihL =>
    rename_i edge i line u l
    change j ∈ i::u.joints++l.joints at hj
    rcases List.mem_cons.mp hj with rfl | hChildren
    · have hLast := u.last_mem
      rw [hUpper.last_eq_line] at hLast
      exact List.mem_append_left _ hLast
    · rcases List.mem_append.mp hChildren with hu | hl
      · exact List.mem_append_left _ (ihU hu)
      · exact List.mem_append_right _ (ihL hl)

/-- Successive upper-child edges give the parent chain in reverse. Each
    fork on this boundary retains the actual stored stop of its line. -/
inductive Boundary (parents : EmptyTriangleDualSweep.Parents n) : Option (Fin n) → Option (Fin n) → List (Fin n) → Prop where
  | end {line} : Boundary parents line line []
  | step {line first i tail} : parents.get i = line → Boundary parents (some i) first tail →
      Boundary parents line first (i::tail)

def Shape.upperLines : Shape n → List (Fin n)
  | .dummy | .leaf _ => []
  | .fork i upper _ => i::upper.upperLines

theorem At.upper_boundary {t : Index n} {edge : Edge n} {line : Option (Fin n)} {shape : Shape n}
    (h : At t edge line shape) (parents : EmptyTriangleDualSweep.Parents n)
    (hStops : ∀ i ∈ shape.joints, parents.get i = (t.joints.get i).stop) :
    Boundary parents line shape.first shape.upperLines := by
  induction h with
  | dummy | leaf => exact .end
  | fork hChild hStop hUpper hLower ihU ihL =>
    rename_i edge i line u l
    refine .step ((hStops i (by simp [Shape.joints])).trans hStop) (ihU ?_)
    intro j hj
    exact hStops j (by simp [Shape.joints,hj])

end ConvexLean.EmptyTriangleClockwiseIndex
